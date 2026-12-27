import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s25334 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878300893853155356) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 16443482323) (lf 74771019038728) (lf 16443482323) (lf 16443482323)) (node (lf 16712114409) (lf 9002893888271801679880) (lf 16712114409) (lf 16712114409))) (node (node (lf 2885787659) (lf 136353133650040) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740181) (lf 1135009369000722472) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766861) (lf 1004418175557320724) (lf 139103053766861) (lf 139103053766861)) (node (lf 1827007) (lf 8117396136133673811988) (lf 1827007) (lf 1827007))) (node (node (lf 10268876947) (lf 9150395787665754980368) (lf 10268876947) (lf 10268876947)) (node (lf 35738222026805) (lf 8265069185507607035956) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040927463) (lf 105015709368376) (lf 16040927463) (lf 16040927463)) (node (lf 3162419) (lf 1044932977333436466) (lf 3162419) (lf 3162419))) (node (node (lf 51129237020685) (lf 1116976278524985368) (lf 51129237020685) (lf 51129237020685)) (node (lf 860169) (lf 8855446067257749012544) (lf 860169) (lf 860169)) (node (lf 7986896947) (lf 127550597431391) (lf 7986896947) (lf 7986896947)) (lf 3309933))) (node (node (node (lf 1597579) (lf 117660831105064) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 9297996768450533867548) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248573974) (lf 1044957718224109576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 1098959680723648524) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239495) (lf 1080987068958376032) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925142) (lf 1117005965339246632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 105014501015590) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 882786898073387028) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838921751) (lf 8855301925681393827856) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 134155384815676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 8560181064089500958776) (lf 3375425) (lf 3375425))) (node (node (lf 221207) (lf 9297978751853001097240) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 1008926176989413466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 666607514460258312) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3473785))) (node (node (node (lf 1543577607) (lf 878301994975412276) (lf 1543577607) (lf 1543577607)) (node (lf 1974465) (lf 8855364982673246896156) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 12818284556) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 115454224334860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956873) (lf 9150269686876188377104) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 7084387489496965791790) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 14965768234) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 882806686598234154) (lf 3195149) (lf 3195149))) (node (node (lf 10330428900450345582600) (lf 8043744265628499492880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 1098986069003329604) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293521) (lf 1044943972181000252) (lf 3293521) (lf 3293521))) (node (node (lf 1826967) (lf 1080976070956417048) (lf 1826967) (lf 1826967)) (node (lf 131405532717199) (lf 9150593980134220103758) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 74770817564680) (lf 16980549861) (lf 16980549861)) (lf 123158389325859))) (node (node (node (lf 1122313) (lf 1135014320695902262) (lf 1122313) (lf 1122313)) (node (lf 1089973376620331187) (lf 864790088797028392) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956382669815962) (lf 134155384815628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 828743699055067156) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 927820693310341136) (lf 12013756563) (lf 12013756563)) (node (lf 864792845495992472) (lf 9150422829054728552500) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7315693637) (lf 1004423675128807474) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 882803388063383602) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 6715317487938654404632) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 927853686309896256) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 1099000918181838922) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 9003056050843736145988) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 9298239960631389061144) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890732048) (lf 9298240000213807661152) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16577781975) (lf 7748461248061741924360) (lf 16577781975) (lf 16577781975)) (lf 878287699444989976)))) (node (node (node (node (lf 155659) (lf 927848736091652124) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 8855247889082935050268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810581) (lf 882780300131205128) (lf 1810581) (lf 1810581)) (node (lf 141303956185273) (lf 9002956938666584981512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13624369291) (lf 1080977173353726030) (lf 13624369291) (lf 13624369291)) (node (lf 12416622741) (lf 1008911876090232872) (lf 12416622741) (lf 12416622741)) (node (lf 15101304989) (lf 1044940126843371540) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 882786895388966932) (lf 8658067569) (lf 8658067569))) (node (node (lf 99516071190661) (lf 8855256889685120040976) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860085) (lf 8855446060660679245876) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 107758515421244) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 891813885987225656) (lf 3326259) (lf 3326259))) (node (node (lf 85837127663781805736280084) (lf 8855220865286147522584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 1099005867393450088) (lf 16846332147) (lf 16846332147)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 136352529055784) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 8855301932278463594524) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1098953083654496264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 882803388063301644) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 1135039060579942512) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 1080983764853276712) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843297) (lf 1004410480183771174) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 8560181044298291658772) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159239) (lf 963882480107700240) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 8265069186607118663734) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 1004413780731969604) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522881) (lf 8560280143281303289912) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 9150422813661565763608) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758972100) (lf 1117015866581385312) (lf 13758972100) (lf 13758972100)) (node (lf 13724936101522781798452) (lf 7231790284410349322248) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 963877534721294388) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 8265123215508996046876) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 122608700391436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 891820483057057804) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1543675923) (lf 7084252365015470014480) (lf 1543675923) (lf 1543675923)) (node (lf 35737953443865) (lf 1080976072432812078) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 122609103093802) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 891820483057057834) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 9298122862643030704144) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 1080976073238118458) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868452) (lf 1004418178912763974) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3277139) (lf 990907372917112892) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 8265069170114444247064) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 9298276019115222040654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298276040563618513076) (lf 74774038790152) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878297594512916496))) (node (node (node (lf 2751602697) (lf 981891933633462330) (lf 2751602697) (lf 2751602697)) (node (lf 1482805) (lf 1135006070465789992) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 1004400583371014164) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 81371108556820) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 1116971880478474256) (lf 1220629) (lf 1220629)) (node (lf 1116998273120764056) (lf 7896071253637961613364) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1908965) (lf 1099000916571226162) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 1098976173398392882) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 8043483061248158040088) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 1080976073640771648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 1044957723190165586) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761))) (node (node (lf 12953329817) (lf 837755296490520604) (lf 12953329817) (lf 12953329817)) (node (lf 12470512451469747699730) (lf 107764958093380) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440393833) (lf 9002839845076273135624) (lf 66528440393833) (lf 66528440393833)) (lf 878300893584719896)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 126455515504774) (lf 7084369465202851627036) (lf 126455515504774) (lf 126455515504774)) (node (lf 16443482309) (lf 1004413776705437704) (lf 16443482309) (lf 16443482309)) (node (lf 2056315) (lf 9003056017858387312648) (lf 2056315) (lf 2056315))) (node (node (lf 1206973497100812292) (lf 1008923977362178134) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 113263388508200) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 122605479493652) (lf 16980353229) (lf 16980353229)) (node (lf 8658034785) (lf 990873288056471572) (lf 8658034785) (lf 8658034785))) (node (node (lf 12147990677) (lf 7896044212248988041232) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311901) (lf 9298239976024551850036) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 122609640030268) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 1098979471933276216) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 8855247886883911794712) (lf 87971467575444) (lf 87971467575444)) (node (lf 113813212455051) (lf 1080977173957705806) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 828737101985054728) (lf 16577880243) (lf 16577880243)) (lf 3228021))) (node (node (node (lf 4630683653) (lf 112163273687086) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 963882480913006620) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 122605478772748) (lf 16711950551) (lf 16711950551)) (node (lf 70926889558125) (lf 101159096745996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745222791) (lf 6641512492847125954576) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 1117015860944044072) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 1004423674323501094) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 1117004867438575632) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 8855401025763917086774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 990899676537126980) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9003056044246666379320) (lf 3260741) (lf 3260741))) (node (node (lf 1564833) (lf 8265006119719660945432) (lf 1564833) (lf 1564833)) (node (lf 5302214727) (lf 8043744299713359953998) (lf 5302214727) (lf 5302214727)) (node (lf 16980549875) (lf 666607518889443336) (lf 16980549875) (lf 16980549875)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 1135014320561684532) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 9150593952646429409308) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733373595) (lf 127556167467020) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000128732) (lf 1044943972181000204) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3422740499) (lf 8264843985735028801552) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719541) (lf 8855446057362144362542) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925315) (lf 127558314950698) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1044943972181000234) (lf 3277077) (lf 3277077))) (node (node (lf 12416393353) (lf 8855446040869469945872) (lf 12416393353) (lf 12416393353)) (node (lf 1613893) (lf 9298086856935755857978) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 1044957722384859206) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1099005860212703292) (lf 3359067) (lf 3359067))) (node (node (lf 6509830173) (lf 8043744270026546003992) (lf 6509830173) (lf 6509830173)) (node (lf 647185) (lf 9298140915524447191126) (lf 647185) (lf 647185)) (node (lf 7986798647) (lf 7748434226463977652232) (lf 7986798647) (lf 7986798647)) (lf 112163273441296))) (node (node (node (lf 84122371432581) (lf 112163273834560) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538661834773) (lf 1008906378532012072) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567320846489067548) (lf 105013293056020) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056431) (lf 7231925398996240449556) (lf 2056431) (lf 2056431))) (node (node (lf 29138736029701) (lf 8855220860888101011472) (lf 29138736029701) (lf 29138736029701)) (node (lf 67623924949035) (lf 9150449850652492824628) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892455) (lf 882806688410271800) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 882803390747803698) (lf 3424553) (lf 3424553))) (node (node (lf 14698373275) (lf 9297861658262689251352) (lf 14698373275) (lf 14698373275)) (node (lf 7047012421) (lf 8265069192104676802624) (lf 7047012421) (lf 7047012421)) (node (lf 13577380161132323242088) (lf 1099000918718709842) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162467) (lf 1099005860212736104) (lf 3162467) (lf 3162467))) (node (node (lf 15101075617) (lf 1008892084880736284) (lf 15101075617) (lf 15101075617)) (node (lf 14698569875) (lf 1004384089891045384) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710259515448) (lf 990866690986704904) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 963877532842246168)))) (node (node (node (node (lf 1138823) (lf 107214061027368) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 918836589034422300) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 990866691188293640) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 828743699054886924) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 1008926176385433690) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 136353133035560) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 7305793440084505690132) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677910023) (lf 918839886764048400) (lf 1677910023) (lf 1677910023)) (node (lf 532543) (lf 918839889314185270) (lf 532543) (lf 532543)) (node (lf 66528037642281) (lf 127558314950716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 8560172056890246201400) (lf 3522875) (lf 3522875))) (node (node (lf 120956816408724) (lf 918834389742698520) (lf 120956816408724) (lf 120956816408724)) (node (lf 8634058124478226456770) (lf 1008923977966157910) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224480056519836713138) (lf 990866690986311688) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481))) (node (node (node (lf 1220741) (lf 1008913530592428078) (lf 1220741) (lf 1220741)) (node (lf 1974447) (lf 1117004868243882012) (lf 1974447) (lf 1974447)) (node (lf 1843353) (lf 14965620748) (lf 1843353) (lf 1843353)) (node (lf 68726792364093) (lf 990893079265738764) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973581) (lf 7895891089861657165840) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136297) (lf 1135043453861691432) (lf 66524279136297) (lf 66524279136297)) (node (lf 942181) (lf 1098983323579875366) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1044926379994873894) (lf 3293443) (lf 3293443))) (node (node (lf 10330320810210796666888) (lf 8265069165716397735952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12953526433) (lf 8855446061760190873654) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 107764958199876) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 1044942872669356092) (lf 3244363) (lf 3244363))) (node (node (lf 1564827) (lf 927853683625541656) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 9298122896727891165262) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028021) (lf 7305658325498614562824) (lf 139104933028021) (lf 139104933028021)) (lf 107212852977692))) (node (node (node (lf 11208417415) (lf 981891933365026870) (lf 11208417415) (lf 11208417415)) (node (lf 100617462112403) (lf 9298275991627431346204) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675210) (lf 7248535564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 127550597431308) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 810727101253877776) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 918834391621746740) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 882810542271004722) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 828760191998033970) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 9298239956233342550032) (lf 6107144219) (lf 6107144219)) (node (lf 1026932878448541828) (lf 9298167921729048674362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194343) (lf 1004418179181199434) (lf 16175194343) (lf 16175194343)) (node (lf 3195229) (lf 891820485607211076) (lf 3195229) (lf 3195229))) (node (node (lf 4362346513) (lf 8855446045267516456984) (lf 4362346513) (lf 4362346513)) (node (lf 925793) (lf 9298167939321234718810) (lf 925793) (lf 925793)) (node (lf 16712130775) (lf 828737102253850632) (lf 16712130775) (lf 16712130775)) (lf 1008913528579162128))) (node (node (node (lf 83572078723204) (lf 117661435977814) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325524332597) (lf 864793387331960872) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 9002812830075578630164) (lf 2023647) (lf 2023647))) (node (node (lf 10182836929063844724740) (lf 7600869285471334072336) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466155454618) (lf 1008918478797406260) (lf 104466155454618) (lf 104466155454618)) (node (lf 7449927751) (lf 1004418177973239864) (lf 7449927751) (lf 7449927751)) (node (lf 3309867) (lf 8117513246216660074546) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025429) (lf 112160386908184) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047012361) (lf 8043744292016778559552) (lf 7047012361) (lf 7047012361)) (node (lf 1990771) (lf 122610311331932) (lf 1990771) (lf 1990771)) (lf 3309929)) (node (node (lf 417827) (lf 6862972507520915324956) (lf 417827) (lf 417827)) (node (lf 1728709) (lf 122604673646600) (lf 1728709) (lf 1728709)) (node (lf 16712130793) (lf 7305793433487435923464) (lf 16712130793) (lf 16712130793)) (lf 1116999920173121560))))) (node (node (node (node (node (lf 155653) (lf 878301993364799516) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 918833290499489820) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443400389) (lf 105012487749640) (lf 16443400389) (lf 16443400389)) (node (lf 136905641238713) (lf 8117459179931387346952) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5033271307) (lf 138552156905596) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 112163071459368) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733389981) (lf 990873288056496148) (lf 121510733389981) (lf 121510733389981)) (node (lf 9445859000902036996286) (lf 8560117993903508357140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312403) (lf 9297969740255699828752) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 9150512901047276126260) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 122607895412792) (lf 16577798375) (lf 16577798375)) (node (lf 3227955) (lf 9003056040948131495986) (lf 3227955) (lf 3227955))) (node (node (lf 51131384569877) (lf 1134990677302902808) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 127558314983528) (lf 8255332403) (lf 8255332403)) (lf 3342701))) (node (node (node (lf 1597587) (lf 119859854393384) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 918839887569354780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134471) (lf 105012488142856) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 101158828195852) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723143) (lf 1117015865977405536) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 1080981565829988392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 122606687060006) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 9002893894868871446548) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282175639) (lf 9150449830861283524624) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 1008918478931623990) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 891820484734795844) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 891813888537444408) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 7084387477402337886232) (lf 221199) (lf 221199)) (node (lf 121509793849541) (lf 1080983771027472474) (lf 121509793849541) (lf 121509793849541)) (node (lf 112434676557187077582389300) (lf 6567707497755597504520) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 878304193998700596) (lf 2617319431) (lf 2617319431)) (node (lf 1974417) (lf 9298086840443081441308) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 14965768204) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 127550328635404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805715081) (lf 9297843639466133225488) (lf 10805715081) (lf 10805715081)) (node (lf 31339638497305) (lf 8264979110216524578862) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 107764957872170) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 990893079265738794) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 8265105194513416765456) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 1639371844329750628) (lf 1099000917779185732) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162451) (lf 108858899480636) (lf 3162451) (lf 3162451))) (node (node (lf 1564815) (lf 1117004867975446552) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 9298167932724164952142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664461493) (lf 882780298319052808) (lf 139104664461493) (lf 139104664461493)) (lf 878285499884830736))) (node (node (node (lf 1677795335) (lf 112163273785402) (lf 1677795335) (lf 1677795335)) (node (lf 1089971177462849682) (lf 112162266054696) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1810525) (lf 860278798225293332) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 81367887331348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 963849490866176016) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 9297996781644673400884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 945853783786094642) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 6862891440528599253016) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 963882483328925760) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 1098986069003436100) (lf 3375457) (lf 3375457))) (node (node (lf 12953329821) (lf 9298275989428408090648) (lf 12953329821) (lf 12953329821)) (node (lf 63228026216531) (lf 9298276029010826690656) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 8117396129536604045320) (lf 16577781943) (lf 16577781943)) (lf 83567380332568)))) (node (node (node (node (lf 548875) (lf 963877533110681628) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9150395794262824747036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2007237) (lf 1004410478170505224) (lf 2007237) (lf 2007237)) (node (lf 17249018041) (lf 8560280116893024223240) (lf 17249018041) (lf 17249018041))) (node (node (lf 111061010333835) (lf 1117005970372755534) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443187381) (lf 1080969471201902632) (lf 16443187381) (lf 16443187381)) (node (lf 139103322218701) (lf 1044916484390510612) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067553) (lf 891794094777925652) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876933) (lf 9150404794865009737744) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860061) (lf 9150593965840568942644) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 122608700391484) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 990893079265771576) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736280076) (lf 6715425574329711493144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 9298276011418640646208) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 134155384815724) (lf 16443662547) (lf 16443662547)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 878300895061114926) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 9150449837458353291292) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843415) (lf 1099000913752653832) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 990889780730806284) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 1135043458626453624) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 1117012562409111592) (lf 31339772813353) (lf 31339772813353)) (node (lf 8657838173) (lf 1004411579695415334) (lf 8657838173) (lf 8657838173)) (node (lf 17248952513) (lf 9002902902068126203924) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642887) (lf 981896878617214992) (lf 14429642887) (lf 14429642887)) (node (lf 35738222010401) (lf 8855364996966898057270) (lf 35738222010401) (lf 35738222010401)) (node (lf 136355080093924) (lf 945863686705791044) (lf 136355080093924) (lf 136355080093924)) (node (lf 3547567) (lf 990893080339775544) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 9297996766251510611992) (lf 1319067) (lf 1319067)) (node (lf 14765629642) (lf 1135030265090900064) (lf 14765629642) (lf 14765629642)) (node (lf 13724936103172250566708) (lf 7305577260705321746440) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 981891933230809140) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 8855419025868775440412) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 122608834625548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946164) (lf 1044942872669356044) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1812111379) (lf 918820095554453520) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023593) (lf 8265069182209072152622) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 122609640030250) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1044942872669356074) (lf 3457297) (lf 3457297))) (node (node (lf 12416393365) (lf 8265123208911926280208) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 1117004870257147962) (lf 1630403) (lf 1630403)) (node (lf 7584211051) (lf 990900776048754758) (lf 7584211051) (lf 7584211051)) (node (lf 3359063) (lf 1044950569250865212) (lf 3359063) (lf 3359063))) (node (node (lf 2214830105) (lf 8855364980474223640600) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 8265123247394833252438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1098953083654062088) (lf 2023543) (lf 2023543)) (lf 878300893047848976))) (node (node (node (lf 2751668233) (lf 1008913531397734458) (lf 2751668233) (lf 2751668233)) (node (lf 33538930286643) (lf 864791188308672552) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057693) (lf 828743699524943892) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567))) (node (node (lf 15944596496403) (lf 1134986279256391696) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 8043645206227906461748) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 105015708975160) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 7305793456577180106802) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 8264843990133075312664) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 1117004870659801152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 115455969452114) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 1098987168515063878) (lf 3490145) (lf 3490145))) (node (node (lf 15100813465) (lf 864776894657396764) (lf 15100813465) (lf 15100813465)) (node (lf 12470512453668770955282) (lf 115461539487826) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 882780298319200264) (lf 66528306077753) (lf 66528306077753)) (lf 878304192119652376)))) (node (node (node (node (lf 1138821) (lf 1080971123422527516) (lf 1138821) (lf 1138821)) (node (lf 126456052375686) (lf 918834390011133980) (lf 126456052375686) (lf 126456052375686)) (node (lf 14832672917) (lf 945860934235734024) (lf 14832672917) (lf 14832672917)) (node (lf 8389615731) (lf 1098953083654602760) (lf 8389615731) (lf 8389615731))) (node (node (lf 1206980094371930122) (lf 1080981571400237142) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796967) (lf 117661435084840) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 1098959680724262932) (lf 14832738461) (lf 14832738461)) (node (lf 8658034753) (lf 1044916484390223892) (lf 8658034753) (lf 8658034753))) (node (node (lf 6641530511650192507012) (lf 8264979093723850162192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570810909) (lf 9298276004821570879540) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 120959097602108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440955) (lf 7305793459875714990136) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084564) (lf 9150395792063801491480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314784459) (lf 1117005970976735310) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315731) (lf 74770817318920) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 927848737299611694) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 981896879422521372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255833) (lf 105014500835340) (lf 15101255833) (lf 15101255833)) (node (lf 68727329366109) (lf 882806686598234124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706439) (lf 7084234350616960499728) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 1135030259721961512) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 1044940128051331110) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 990873289130475540) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 1135019265948090384) (lf 13745439023113) (lf 13745439023113)) (node (lf 96718788228421268288241696) (lf 9298122883533751631926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1004423676336767044) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 1098979471933669432) (lf 3293509) (lf 3293509))) (node (node (lf 1826977) (lf 8855301930079440338968) (lf 1826977) (lf 1826977)) (node (lf 7449731143) (lf 8265105228598277226574) (lf 7449731143) (lf 7449731143)) (node (lf 139104664576181) (lf 9002677715489687502856) (lf 139104664576181) (lf 139104664576181)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 878304194132918326) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 9298167905236374257692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407855819) (lf 127550328922124) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468896988) (lf 1044950569250865164) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 3422773267) (lf 8855139796094808195088) (lf 3422773267) (lf 3422773267)) (node (lf 101717107974297) (lf 9298167915131978907694) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990851) (lf 14966161450) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 127550597431338) (lf 3293461) (lf 3293461))) (node (node (lf 6789122479188201341064) (lf 9150593946049359642640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 8043744288718243676218) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960495) (lf 122608834936902) (lf 7449960495) (lf 7449960495)) (node (lf 3440987) (lf 7748524331441874059332) (lf 3440987) (lf 3440987))) (node (node (lf 2214797329) (lf 9298122867041077215256) (lf 2214797329) (lf 2214797329)) (node (lf 7584096335) (lf 8855446079352376918102) (lf 7584096335) (lf 7584096335)) (node (lf 7986667575) (lf 8560090965708674318344) (lf 7986667575) (lf 7986667575)) (lf 927848735286345744))) (node (node (node (lf 684626317392527492) (lf 927848738507571264) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64325524299827) (lf 1080963973643681832) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101305051) (lf 122605479100436) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 7748434233061047418900) (lf 2056415) (lf 2056415))) (node (node (lf 29139004465157) (lf 9150368766067990708240) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 1004410481391730744) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 9002893911361545863218) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 810731499300388888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294601) (lf 8855365002464456196160) (lf 4765294601) (lf 4765294601)) (node (lf 16175194345) (lf 1044956072647655516) (lf 16175194345) (lf 16175194345)) (lf 3260771)) (node (node (lf 8265006124671490523280) (lf 1080949679992406044) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872496543863466164280) (lf 1044909887320457224) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981891931351760920)))) (node (node (node (node (lf 1204359) (lf 107214597963816) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 8264979100320919928860) (lf 57728185999369) (lf 57728185999369)) (node (lf 65426781003847) (lf 1004423672310235144) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 81367887151116) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 1080983770423492698) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418983) (lf 963883575726948392) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 7748515297854340235284) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691192343) (lf 7600923328666862616592) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 8265006136212335362102) (lf 516155) (lf 516155)) (node (lf 7584161833) (lf 12818677820) (lf 7584161833) (lf 7584161833)) (node (lf 3178813) (lf 882806689282687032) (lf 3178813) (lf 3178813))) (node (node (lf 120957017759892) (lf 8264961083723387158552) (lf 120957017759892) (lf 120957017759892)) (node (lf 8043708269824413548682) (lf 1080981572004216918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 1044909887320064008) (lf 2007157) (lf 2007157)) (lf 3408249))) (node (node (node (lf 1613957) (lf 1080971124630487086) (lf 1613957) (lf 1613957)) (node (lf 12953444497) (lf 1135019266753396764) (lf 12953444497) (lf 12953444497)) (node (lf 2039961) (lf 105015306240012) (lf 2039961) (lf 2039961)) (node (lf 114852675792889672658419804) (lf 1044936275599491084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140957193) (lf 8043465042451602014224) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136281) (lf 6863008546213539004462) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 8560280133385698639910) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598996) (lf 8855364976076177129488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559289) (lf 9150593966940080570422) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 107759388057668) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 107759387836476) (lf 3260747) (lf 3260747))) (node (node (lf 1826971) (lf 963882480644571160) (lf 1826971) (lf 1826971)) (node (lf 61028197523471) (lf 8265123242996786741326) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114405) (lf 8117315064743311228936) (lf 16712114405) (lf 16712114405)) (lf 107214597963811))) (node (node (node (lf 13355901063) (lf 1008913531129298998) (lf 13355901063) (lf 13355901063)) (node (lf 133602945179827) (lf 837765192095219752) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191345281055680184474) (lf 14966161420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1099005860212703244) (lf 1007711) (lf 1007711))) (node (node (lf 12013707411) (lf 819734300642836496) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 9297978767246163886132) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7231952437086679138354) (lf 3490073) (lf 3490073))) (node (node (lf 3959644171) (lf 9298275985030361579536) (lf 3959644171) (lf 3959644171)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 1044946171204460618) (lf 16175194319) (lf 16175194319)) (node (lf 3244381) (lf 9002902928456405270596) (lf 3244381) (lf 3244381))) (node (node (lf 6509830161) (lf 9150593950447406153752) (lf 6509830161) (lf 6509830161)) (node (lf 794641) (lf 9298239996915272777818) (lf 794641) (lf 794641)) (node (lf 16712130743) (lf 7231952413996934955016) (lf 16712130743) (lf 16712130743)) (lf 1080971122617221136))) (node (node (node (lf 83572548509830) (lf 119860459233370) (lf 83572548509830) (lf 83572548509830)) (node (lf 64325255864341) (lf 112162668757032) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853197) (lf 1004411578487455764) (lf 14832853197) (lf 14832853197)) (node (lf 2023615) (lf 828743699323617300) (lf 2023615) (lf 2023615))) (node (node (lf 10182836931262867980292) (lf 7896017190651223769104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705688242) (lf 1080976072835465268) (lf 137451705688242) (lf 137451705688242)) (node (lf 7449927719) (lf 990893079467360312) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 8560235103986494619698) (lf 3359023) (lf 3359023))) (node (node (lf 51129237069845) (lf 927825091356852248) (lf 51129237069845) (lf 51129237069845)) (node (lf 860229) (lf 8855401031261475225664) (lf 860229) (lf 860229)) (node (lf 7852679251) (lf 1098999263142862940) (lf 7852679251) (lf 7852679251)) (lf 3178861)) (node (node (lf 1482885) (lf 918829991964557340) (lf 1482885) (lf 1482885)) (node (lf 2007251) (lf 1004400582565707784) (lf 2007251) (lf 2007251)) (node (lf 136905775456441) (lf 8117450172732132589576) (lf 136905775456441) (lf 136905775456441)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 286725) (lf 878304192388087836) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 8043591149838238384156) (lf 56628003282983) (lf 56628003282983)) (node (lf 1810629) (lf 74773166522376) (lf 1810629) (lf 1810629)) (node (lf 16712114361) (lf 8560181037701221892104) (lf 16712114361) (lf 16712114361))) (node (node (lf 2885804043) (lf 981897981551394894) (lf 2885804043) (lf 2885804043)) (node (lf 12148170901) (lf 927847081589604392) (lf 12148170901) (lf 12148170901)) (node (lf 15101305037) (lf 990873288258060308) (lf 15101305037) (lf 15101305037)) (node (lf 2105473) (lf 828743702544842772) (lf 2105473) (lf 2105473))) (node (node (lf 99516339658901) (lf 7084369458605781860368) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311931) (lf 8265123228703135580212) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 1099000916973879352) (lf 15638257863) (lf 15638257863)) (node (lf 3277107) (lf 1098976173398786098) (lf 3277107) (lf 3277107))) (node (node (lf 51131384569869) (lf 918829991696121880) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 9298167925027583557696) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 1099005865245966440) (lf 7718199347) (lf 7718199347)) (lf 3285391))) (node (node (node (lf 873778601320824964) (lf 123158389325864) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10994736881380117200906) (lf 8043645193033766928412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16577650887) (lf 122604674187272) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 107756703268876) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 1135030264486920288) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1117010363385823272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 882810541465698342) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 7748524305053594992660) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159251) (lf 9298023783451228373008) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1080976072969682998) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440961) (lf 9002902921859335503928) (lf 3440961) (lf 3440961))) (node (node (lf 188431) (lf 918836588765986840) (lf 188431) (lf 188431)) (node (lf 120960038027460) (lf 1135026966556016730) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936103172250681396) (lf 6789068426640514777096) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 112163273736244) (lf 4764803079) (lf 4764803079)) (node (lf 16174817425) (lf 8043744272225569259548) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278171) (lf 107764957872140) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245789) (lf 7248248844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87970662170760) (lf 6641530507245635469328) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279119913) (lf 9297996778346138517550) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 122608700391466) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 1044936275599491114) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 8855401004873196158992) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 9298023806540972556346) (lf 614467) (lf 614467)) (node (lf 1639378441600868458) (lf 1004413780866187334) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195219) (lf 1098987168514752572) (lf 3195219) (lf 3195219))) (node (node (lf 1826959) (lf 1135019266484961304) (lf 1826959) (lf 1826959)) (node (lf 999912930287337614) (lf 9150666037728258162766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 891787497708011528) (lf 16980549813) (lf 16980549813)) (lf 878287698908119056))) (node (node (node (lf 22541666230281) (lf 927848738104918074) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089973376486105234) (lf 1080962874132037672) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 882786895388819476) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 1008885487810969616) (lf 14161436819) (lf 14161436819)) (node (lf 1116994424628740248) (lf 918839889179967540) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16443580645) (lf 1044957721042681906) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 990889780730888242) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 7084252369413516525592) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 981896881838440512) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 8560280150977884684358) (lf 3408225) (lf 3408225))) (node (node (lf 15100813469) (lf 810733698323644444) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972421186) (lf 9298276037806919712880) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871)) (lf 107212584583192)))) (node (node (node (node (lf 548883) (lf 981870486713819164) (lf 548883) (lf 548883)) (node (lf 100067236438150) (lf 9297969746852769595420) (lf 100067236438150) (lf 100067236438150)) (node (lf 1613973) (lf 891817738707189768) (lf 1613973) (lf 1613973)) (node (lf 16712016057) (lf 990866692060708872) (lf 16712016057) (lf 16712016057))) (node (node (lf 9887580933094851559428) (lf 1135020368882270286) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443154581) (lf 1116998268757737512) (lf 16443154581) (lf 16443154581)) (node (lf 123709890863261) (lf 1044957719029415956) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658067521) (lf 909808493555843092) (lf 8658067521) (lf 8658067521))) (node (node (lf 12147957909) (lf 7084387473004291375120) (lf 12147957909) (lf 12147957909)) (node (lf 35738221977629) (lf 9298167918430513791028) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 122608834625596) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 1044936275599523896) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230805) (lf 7084360455804573614104) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416455883) (lf 963883583645859918) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 666607512983797768) (lf 16443662515) (lf 16443662515)) (lf 3539313))) (node (node (node (lf 1409392645) (lf 878301994572759086) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 9298023790048298139676) (lf 61026049777679) (lf 61026049777679)) (node (lf 2040023) (lf 105013292728332) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 1044932977064558604) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 5756068777307456864272) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813337) (lf 1135026961187029032) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321697) (lf 1004413778718703654) (lf 6510321697) (lf 6510321697)) (node (lf 17248821441) (lf 8117477200926966628372) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429905047) (lf 1008918476381487120) (lf 14429905047) (lf 14429905047)) (node (lf 70922862567481) (lf 8043744286519220420662) (lf 70922862567481) (lf 70922862567481)) (node (lf 136355549880550) (lf 945863680263340100) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178821) (lf 9003002001051137835064) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 918839887300919320) (lf 1319063) (lf 1319063)) (node (lf 120960038027460) (lf 1117024662674407536) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712114419) (lf 8117233999950018412552) (lf 16712114419) (lf 16712114419)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1008913530995081268) (lf 9597689991) (lf 9597689991)) (node (lf 63225878454323) (lf 9150566931048665137180) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439179) (lf 115461539381260) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 107759387836428) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3422724115) (lf 7600761199080276983824) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 8265105211006091182126) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 122610311200810) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 107759387836458) (lf 3178773) (lf 3178773))) (node (node (lf 10805780617) (lf 8855419019271705673744) (lf 10805780617) (lf 10805780617)) (node (lf 1663171) (lf 1135019268766662714) (lf 1663171) (lf 1663171)) (node (lf 7584211047) (lf 1004423676470984774) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 1044956066809086012) (lf 3424599) (lf 3424599))) (node (node (lf 2214830097) (lf 9150512885654113337368) (lf 2214830097) (lf 2214830097)) (node (lf 794703) (lf 8855419057754612645974) (lf 794703) (lf 794703)) (node (lf 8121147479) (lf 801715504489578504) (lf 8121147479) (lf 8121147479)) (lf 878301992559493136))) (node (node (node (lf 79790579942186610048679940) (lf 1116999922454822970) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 112162400288808) (lf 31339638579221) (lf 31339638579221)) (node (lf 1567320846489067610) (lf 1004403881905946644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496389) (lf 918829991159250960) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 8265006135112823734324) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 122607895019576) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 7748515314347014651954) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 8855139800492854706200) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 1135019269169315904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 122609640243282) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 1044956067077619804) (lf 3514795) (lf 3514795))) (node (node (lf 12953329809) (lf 112160655343644) (lf 12953329809) (lf 12953329809)) (node (lf 14698602707) (lf 127558314950719) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515496) (lf 891787497708158984) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 112163273506840)))) (node (node (node (node (lf 1204357) (lf 1116999920441557020) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 9297978754052024352796) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443285653) (lf 945830694914506760) (lf 16443285653) (lf 16443285653)) (node (lf 8389615707) (lf 81366679191564) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094170578948) (lf 1117010368419266646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 93696104730989123407855638) (lf 123158993305640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 81371108704276) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 8855274904083629555728) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227950108) (lf 7084387493895012302902) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1908841) (lf 127550328660028) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 7748515317645549535288) (lf 3473723) (lf 3473723))) (node (node (lf 990879889489084564) (lf 9297969744653746339864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314800843) (lf 1135020369486250062) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 882780298318807048) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 1122437) (lf 963877534318641198) (lf 1122437) (lf 1122437)) (node (lf 1581231) (lf 1008918477186793500) (lf 1581231) (lf 1581231)) (node (lf 16711868569) (lf 122606686879756) (lf 16711868569) (lf 16711868569)) (node (lf 68727329366077) (lf 891813885987192844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892968591) (lf 918817896531165200) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1117024657037197352) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 105014501408806) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 9003056024455457079316) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 7896134284241535614992) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705601568) (lf 8265123229802647207990) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 1044942872669577284) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 891820483057057852) (lf 3342661) (lf 3342661))) (node (node (lf 1269911) (lf 9150449835259330035736) (lf 1269911) (lf 1269911)) (node (lf 5302181903) (lf 8855401038958056620110) (lf 5302181903) (lf 5302181903)) (node (lf 16443662517) (lf 747672308961034248) (lf 16443662517) (lf 16443662517)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 112163273752630) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 9150666010240467468316) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410684874907) (lf 127558314950668) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 1044956066809085964) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 9297861653864642740240) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297269) (lf 6863008549512073887796) (lf 136901614297269) (lf 136901614297269)) (node (lf 1089999768121016514) (lf 134155384815658) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326229) (lf 1099005860212703274) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 9298167898639304491024) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 8265123232001670463546) (lf 15369609413) (lf 15369609413)) (node (lf 7449731119) (lf 1098987168514957382) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 8117459212916736180292) (lf 3490139) (lf 3490139))) (node (node (lf 4362346521) (lf 8265123213309972791320) (lf 4362346521) (lf 4362346521)) (node (lf 6510206993) (lf 8855446081551400173658) (lf 6510206993) (lf 6510206993)) (node (lf 16712130803) (lf 801715507710803976) (lf 16712130803) (lf 16712130803)) (lf 963877532305375248))) (node (node (node (lf 684626317392527492) (lf 1080971125838446656) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987412501) (lf 1116992771199516712) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890977997) (lf 882810540257738772) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056383) (lf 8117369114535909539860) (lf 2056383) (lf 2056383))) (node (node (lf 10182728842672787832836) (lf 7084360451406527102992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 963882482523619380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 1004411580903374904) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 891810590002561074) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 819738698689347608) (lf 1286173) (lf 1286173)) (node (lf 860231) (lf 9150512907644345892928) (lf 860231) (lf 860231)) (node (lf 17248952553) (lf 1044957723861254236) (lf 17248952553) (lf 17248952553)) (lf 3309923)) (node (node (lf 319523) (lf 1116978477548240924) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 1004393985495842824) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 74774038937608) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1008913529116033048)))) (node (node (node (node (lf 1597575) (lf 107214866432040) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 8855274910680699322396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 47834326425623) (lf 1044940126038065160) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1044916484389896204) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1117012567442522202) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1008919572671741992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 860288695038050342) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 8117450179329202356244) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838675991) (lf 7896071233846752313360) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 8855301946572114755638) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 14966161468) (lf 8121032745) (lf 8121032745)) (node (lf 3277117) (lf 9002893914660080746552) (lf 3277117) (lf 3277117))) (node (node (lf 270359) (lf 8855256894083166552088) (lf 270359) (lf 270359)) (node (lf 8634004080183119200394) (lf 1117010369023246422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867123) (lf 74774038544392) (lf 68727597867123) (lf 68727597867123)) (lf 3424633))) (node (node (node (lf 1105927) (lf 1116999921649516590) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 8043708243428550230044) (lf 16174669969) (lf 16174669969)) (node (lf 16711950489) (lf 122607492284428) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658419772) (lf 101162317971468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214731789) (lf 8264825971336519286800) (lf 2214731789) (lf 2214731789)) (node (lf 35737953542185) (lf 8264961095818015064110) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 122607492284458) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 1098976173398310954) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 9150512881256066826256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 918839889582620730) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 137454927306954) (lf 122608700719172) (lf 137454927306954) (lf 137454927306954)) (node (lf 3211601) (lf 1098986069003108412) (lf 3211601) (lf 3211601))) (node (node (lf 1237135) (lf 981896879154085912) (lf 1237135) (lf 1237135)) (node (lf 131405532717255) (lf 9150566958536455831630) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641205941) (lf 8560036922513145774088) (lf 136905641205941) (lf 136905641205941)) (lf 13691805731))) (node (node (node (lf 13356032135) (lf 1080971125167358006) (lf 13356032135) (lf 13356032135)) (node (lf 133603213615283) (lf 1008901980485435432) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675162) (lf 134153237331980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 134148204101644) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 864770297587630096) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703129) (lf 7084387492795500675124) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258181) (lf 1004411580500721714) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 7748461271151486107698) (lf 3375389) (lf 3375389))) (node (node (lf 6107127819) (lf 702645107438092312) (lf 6107127819) (lf 6107127819)) (node (lf 5839118407) (lf 9298239979323086733370) (lf 5839118407) (lf 5839118407)) (node (lf 16175194287) (lf 1044957722653294666) (lf 16175194287) (lf 16175194287)) (node (lf 3277149) (lf 8560280149878373056580) (lf 3277149) (lf 3277149))) (node (node (lf 6510092321) (lf 9298167903037351002136) (lf 6510092321) (lf 6510092321)) (node (lf 925713) (lf 9298276025712291807322) (lf 925713) (lf 925713)) (node (lf 16577880279) (lf 7305739390291907379208) (lf 16577880279) (lf 16577880279)) (lf 1116999919636250640))) (node (node (node (lf 83572548509828) (lf 123158994116704) (lf 83572548509828) (lf 83572548509828)) (node (lf 64325524299797) (lf 1080966172666970152) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980353243) (lf 1004413777510744084) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931263069331460) (lf 8264952072126085890064) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1126004372998078618) (lf 1117004869854494772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798663) (lf 1044940129259290680) (lf 7986798663) (lf 7986798663)) (node (lf 3440943) (lf 9002956961756329164850) (lf 3440943) (lf 3440943))) (node (node (lf 18143888187405) (lf 1008889885857480728) (lf 18143888187405) (lf 18143888187405)) (node (lf 565257) (lf 8265123235300205346880) (lf 565257) (lf 565257)) (node (lf 7852679219) (lf 1099000919389798492) (lf 7852679219) (lf 7852679219)) (lf 3244397)) (node (node (lf 1876149) (lf 8264925057125391384604) (lf 1876149) (lf 1876149)) (node (lf 1728661) (lf 860288693024784392) (lf 1728661) (lf 1728661)) (node (lf 16712130745) (lf 8560172030501967134728) (lf 16712130745) (lf 16712130745)) (lf 107212853018652))))) (node (node (node (node (node (lf 155655) (lf 112163273539612) (lf 155655) (lf 155655)) (node (lf 56628540137479) (lf 8264952078723155656732) (lf 56628540137479) (lf 56628540137479)) (node (lf 2007261) (lf 122604673794056) (lf 2007261) (lf 2007261)) (node (lf 17249018089) (lf 891787500258377736) (lf 17249018089) (lf 17249018089))) (node (node (lf 13624270987) (lf 1008919579315667022) (lf 13624270987) (lf 13624270987)) (node (lf 16443154611) (lf 981890277923356712) (lf 16443154611) (lf 16443154611)) (node (lf 16980386013) (lf 1004423673115541524) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 9002839851673342902292) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537345173) (lf 8264961079325340647440) (lf 10537345173) (lf 10537345173)) (node (lf 33539064504349) (lf 9150566944242804670516) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 107764957872188) (lf 15638257831) (lf 15638257831)) (node (lf 3309875) (lf 882806686598266936) (lf 3309875) (lf 3309875))) (node (node (lf 85837127537679366701088780) (lf 8264925054926368129048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175256455500754599946) (lf 9150666030031676768320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 1099005860212703327) (lf 16577896691) (lf 16577896691)) (lf 3441009))) (node (node (node (lf 872488965) (lf 131954482479144) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 1098983321566609416) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 127550328487948) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 1117024662070427760) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 1008926169741606952) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 8117459186528457113620) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642899) (lf 927853683088670736) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 1117004869988712502) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 909834883244310596) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 8560235107285029503032) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 8855274908481676066840) (lf 778263) (lf 778263)) (node (lf 120960038027460) (lf 1080987069562355808) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724918087124272316468) (lf 666607515668217864) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 927848737702264884) (lf 2617368583) (lf 2617368583)) (node (lf 131954281660560) (lf 9298122869240100470812) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694811) (lf 107758515421196) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719069) (lf 134148203708428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1204243) (lf 6862891436130552741904) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 1008918478394753070) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876163) (lf 122608834625578) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 127550328635434) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 9150548910053085855760) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 1008918479200059450) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 945864779774967878) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 990902974870536252) (lf 3227987) (lf 3227987))) (node (node (lf 8191210140627507527822) (lf 7896134288639582126104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 9298239990318203011150) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 1044909887320309768) (lf 16443547829) (lf 16443547829)) (lf 107212047712272))) (node (node (node (lf 1677860873) (lf 963877535123947578) (lf 1677860873) (lf 1677860873)) (node (lf 1089973376620322962) (lf 1116991671687872552) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 122605478952980) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 990873288056324116) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 1080943082922639376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780440) (lf 7600923348458071916596) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638241477) (lf 122607492759602) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 1044932977064640562) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 918820096091324440) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 1008918479602712640) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040714415) (lf 1044950569250971730) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 1044943972449714246) (lf 3440993) (lf 3440993))) (node (node (lf 10805780625) (lf 819740897712603164) (lf 10805780625) (lf 10805780625)) (node (lf 12470404365078690807826) (lf 105013293342740) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 828737105475076104) (lf 2039929) (lf 2039929)) (lf 878297595049787416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891931620196380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 6863008536317934354460) (lf 126456052433063) (lf 126456052433063)) (node (lf 2007189) (lf 1004411577682149384) (lf 2007189) (lf 2007189)) (node (lf 9445854497302812360888) (lf 1044909887589253128) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9887580933094851559428) (lf 981902379597906006) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1098979476296319124) (lf 1135012667535654952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 81371108990996) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 945837291111677972) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312389) (lf 918836588229115920) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311925) (lf 9150666023434607001652) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 115461539381308) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 101162318004280) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682645) (lf 918833290231054360) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509478091) (lf 1008919579919646798) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 801715503818178568) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 4630618117) (lf 878304193596047406) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 927853683893977116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761433) (lf 81370235961356) (lf 1761433) (lf 1761433)) (node (lf 68727732019261) (lf 1098976173398310924) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892706443) (lf 684626310882066448) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 1080987063388209192) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 1004418176765280294) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482761497348356702400) (lf 909808495837659156) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 7896026202252887867526) (lf 1080976070419546128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 8265105215404137693238) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136355549880548) (lf 1004418178778546244) (lf 136355549880548) (lf 136355549880548)) (node (lf 3227973) (lf 1044936275868319800) (lf 3227973) (lf 3227973))) (node (node (lf 1319055) (lf 7600923333064909127704) (lf 1319055) (lf 1319055)) (node (lf 14765629636) (lf 1135039061183922288) (lf 14765629636) (lf 14765629636)) (node (lf 136905641320629) (lf 8559955857719852957704) (lf 136905641320629) (lf 136905641320629)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1080971125033140276) (lf 10134560903) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 8855446047466539712540) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 138003542139083) (lf 122610311200780) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 1098986069003108364) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5570207763) (lf 8043483056850111528976) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 8265123225404600696878) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 127556167467050) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 1098986069003108394) (lf 3227925) (lf 3227925))) (node (node (lf 12416458905) (lf 9298140877041540218896) (lf 12416458905) (lf 12416458905)) (node (lf 1728707) (lf 7896134307331279798330) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 1044943972181205062) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 127550597431356) (lf 3490135) (lf 3490135))) (node (node (lf 4362346525) (lf 9298086838244058185752) (lf 4362346525) (lf 4362346525)) (node (lf 925775) (lf 9150566962934502342742) (lf 925775) (lf 925775)) (node (lf 8121147447) (lf 7231925392399170682888) (lf 8121147447) (lf 8121147447)) (lf 878307490117713936))) (node (node (node (lf 84122371432583) (lf 1135014320964337722) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325255864371) (lf 927841584031383592) (lf 64325255864371) (lf 64325255864371)) (node (lf 1567305453124927516) (lf 81368088805396) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056439) (lf 801722101559345172) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 8264925050528321617936) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 8855301945472603127860) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876165) (lf 882810542673657912) (lf 1876165) (lf 1876165)) (node (lf 3309863) (lf 8560172053591711318066) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 9150287705672744402968) (lf 14698111115) (lf 14698111115)) (node (lf 581701) (lf 7896134310629814681664) (lf 581701) (lf 581701)) (node (lf 7584194665) (lf 1098993765584724050) (lf 7584194665) (lf 7584194665)) (node (lf 3539297) (lf 9003056064037875679324) (lf 3539297) (lf 3539297))) (node (node (lf 15100813457) (lf 981870486713860124) (lf 15100813457) (lf 15100813457)) (node (lf 16309248211) (lf 860268901815189512) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 945830694041911304) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 927848735823216664)))) (node (node (node (node (lf 1597573) (lf 1135014318951071772) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 7084387479601361141788) (lf 57728185999399) (lf 57728185999399)) (node (lf 1098999269451923604) (lf 1004418174752014344) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615675) (lf 801722100888010764) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094371930116) (lf 1135024766928781398) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93696104730989123407757334) (lf 131955086458920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 105014500868134) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 1098959680723976212) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677910035) (lf 9297996761853464100880) (lf 1677910035) (lf 1677910035)) (node (lf 1564735) (lf 9297996782744185028662) (lf 1564735) (lf 1564735)) (node (lf 8121098345) (lf 127556167467068) (lf 8121098345) (lf 8121098345)) (node (lf 3506491) (lf 8117450199120411656248) (lf 3506491) (lf 3506491))) (node (node (lf 120957017759898) (lf 7084369463003828371480) (lf 120957017759898) (lf 120957017759898)) (node (lf 120410416439435) (lf 981902380201885782) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 891787497707765768) (lf 16309182643) (lf 16309182643)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 981891932828155950) (lf 13221568645) (lf 13221568645)) (node (lf 1433745) (lf 1080976071224852508) (lf 1433745) (lf 1433745)) (node (lf 2040033) (lf 12818137100) (lf 2040033) (lf 2040033)) (node (lf 68727329235005) (lf 909828284765110284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 1135039055815114792) (lf 31339772715033) (lf 31339772715033)) (node (lf 876645) (lf 122606687453222) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1098959680724369428) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 8043708236831480463376) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 9298140897932261146678) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 1044957722250641476) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 990899676335603772) (lf 3162443) (lf 3162443))) (node (node (lf 1269903) (lf 9298023787849274884120) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 9150548944137946316878) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980582645) (lf 7231871349203642138632) (lf 16980582645) (lf 16980582645)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 927848737836482614) (lf 13355835527) (lf 13355835527)) (node (lf 102816619602099) (lf 9298239962830412316700) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407790235) (lf 12818677772) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 1098999263142838284) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 783705503087001616) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 7084369478396991160372) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 122607492366386) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 134148204101674) (lf 3375385) (lf 3375385))) (node (node (lf 3959660571) (lf 9150666003643397701648) (lf 3959660571) (lf 3959660571)) (node (lf 13758931077) (lf 9298140900131284402234) (lf 13758931077) (lf 13758931077)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 8560181070686570725444) (lf 3539291) (lf 3539291))) (node (node (lf 6509830169) (lf 9298140881439586730008) (lf 6509830169) (lf 6509830169)) (node (lf 7583948817) (lf 9150593986731289870426) (lf 7583948817) (lf 7583948817)) (node (lf 16712130791) (lf 9002812823478508863496) (lf 16712130791) (lf 16712130791)) (lf 981891930814890000))) (node (node (node (lf 79174032212100) (lf 113263389466702) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286613) (lf 1135007169977434152) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103322218715) (lf 882786897200971796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 801722104780570644) (lf 2023663) (lf 2023663))) (node (node (lf 10182836931263069331474) (lf 918833289694183440) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 138001260109979) (lf 981896881033134132) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 945857083193573432) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 9002902918560800620594) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 864774695634141208) (lf 15944730714125) (lf 15944730714125)) (node (lf 581641) (lf 9298086860234290741312) (lf 581641) (lf 581641)) (node (lf 140753663541480) (lf 120953527591004) (lf 140753663541480) (lf 140753663541480)) (lf 3342691)) (node (node (lf 352291) (lf 1134992876326158364) (lf 352291) (lf 352291)) (node (lf 1810643) (lf 105012487602184) (lf 1810643) (lf 1810643)) (node (lf 13872528070710125199416) (lf 1098953083654209544) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971123154092056)))) (node (node (node (node (lf 1204363) (lf 113262784528424) (lf 1204363) (lf 1204363)) (node (lf 1333122668064743432) (lf 9150422815860589019164) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12618104422856248672278) (lf 1044909887320743944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 81371108376588) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723147) (lf 1135026965952036954) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 1080977167783411752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1004403883113906214) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 8560172037099036901396) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838659603) (lf 8265006115321614434320) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 9150449851752004452406) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 134153237332028) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 8117459206319666413624) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 9150404799263056248856) (lf 778273) (lf 778273)) (node (lf 8634058123378647646346) (lf 1135024767532761174) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867061) (lf 1098953083653816328) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 1135014320159031342) (lf 1006706695) (lf 1006706695)) (node (lf 1581201) (lf 8265069172313467502620) (lf 1581201) (lf 1581201)) (node (lf 136354475983000) (lf 122607894986764) (lf 136354475983000) (lf 136354475983000)) (node (lf 114852675792889672658288700) (lf 107756703416332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035172900632860393480) (lf 8855121781696298680336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953542169) (lf 8855256906177794457646) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 122607894986794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 101159096746026) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345598984) (lf 9298086833846011674640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 8265006138411358617658) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 990900775847247932) (lf 3244369) (lf 3244369))) (node (node (lf 1564823) (lf 1008918476918358040) (lf 1564823) (lf 1564823)) (node (lf 113813078204559) (lf 8855446074954330406990) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114357) (lf 828737101985300488) (lf 16712114357) (lf 16712114357)) (lf 119859854393379))) (node (node (node (lf 7305658333200028598407) (lf 1116999922186387510) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 837769598330101906) (lf 819754091852234792) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029609626) (lf 134148203995148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 9002758786880050085908) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 112159850037264) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 918836590645035060) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852630117) (lf 1004418177570586674) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 9002839868166017318962) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 6641530511643681980440) (lf 6107389979) (lf 6107389979)) (node (lf 56630687883271) (lf 9298276008120105762874) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943823) (lf 111057922941002) (lf 16040943823) (lf 16040943823)) (node (lf 3293533) (lf 1044942872938086468) (lf 3293533) (lf 3293533))) (node (node (lf 10805813401) (lf 9150666008041444212760) (lf 10805813401) (lf 10805813401)) (node (lf 7584096273) (lf 9150666047623862812768) (lf 7584096273) (lf 7584096273)) (node (lf 16577880247) (lf 7453313342881852227592) (lf 16577880247) (lf 16577880247)) (lf 1135014318145765392))) (node (node (node (lf 1138699) (lf 131955087138928) (lf 1138699) (lf 1138699)) (node (lf 12416622771) (lf 1116994970222805032) (lf 12416622771) (lf 12416622771)) (node (lf 14832853149) (lf 945837291984273428) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 7305739396888977145876) (lf 1958079) (lf 1958079))) (node (node (lf 99516071190675) (lf 8855247882485865283600) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705688218) (lf 1135019268364009524) (lf 137451705688218) (lf 137451705688218)) (node (lf 6912794663) (lf 1044957721445335096) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 9003001997752602951730) (lf 3457327) (lf 3457327))) (node (node (lf 33537050976269) (lf 1080947480969150488) (lf 33537050976269) (lf 33537050976269)) (node (lf 7046995977) (lf 9298140903429819285568) (lf 7046995977) (lf 7046995977)) (node (lf 7986896979) (lf 127556167499880) (lf 7986896979) (lf 7986896979)) (lf 3260781)) (node (node (lf 15302295684) (lf 6862999529118679597084) (lf 15302295684) (lf 15302295684)) (node (lf 14832787653) (lf 1004403881100640264) (lf 14832787653) (lf 14832787653)) (node (lf 17249018101) (lf 882780301003620360) (lf 17249018101) (lf 17249018101)) (lf 878297595318222876))))))
set_option maxRecDepth 524288 in
private def p25334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9e1a383e68897126c22546e78e561b9a394c72b0e511c6639587188e1f1cac38741a98eda06a2371c76d0dc51c7e3b687548db71db436d400f8e3e003a364c71f0d911c2638f87088d731d8435c475f8ec21d7a3a0c7610e811b1e3b086c68f131e2c3c446ff8f161bfa3a6c79f0e991e4e3d687aa8ee71ec43b946bb8f621aea3a8c7b10ea11d2e3d8874a8e231ec4388470b8f621c2a3c2c7850f251d763c2875c8e3b1e1438e475b8f2e1d6a39fc7970e7d1ce63cb87388d871e5c361473d8f521cf23b8c7a70ee11ac63d386b08e871e9c3a146638f6e198a3bbc7b50cc51dd63d986628ee71ebc33144bf8ee612fa3b8c771097d1bae3bb84be8dd31dd425f41a98dd206a2373c6eb03511b9637381a88d771b940d4400f8d76003a35cc6b9001d1ad635a800e8d631ac40075051875e0e7a179c31b05e50bd618d82f48893126c224441f893a107a210c49d08410e1e1a2838687170d141c54385868a0e121f5c34707d512be24c84aea07b128c81e503983ba40e203ec4a300f90cf6190833ca0330c8c80c500f85ba403a7e3c6991f8d3f662cb8fd89f3f0d047cf4fc586363f12119c32704650f2e25383ca86b30d241ac4459894611621d0c34d07410e6e1a6839a87330d341cc43c5894e0f121e1c4a707850f2625383c8853f0c9414f42a3864a0a8a152c32505490bee19182fa85f30c8c17c43f5869e0fd21b5c34b06d510a62528428853b0c9414e42a1864a0a821b6c34b06d90da61a5836886cb0d2c1b2436786960d9a1cec34d07390e7e1a6839ea09f156c7c044618946118222ec4a308b9116e251845a88bf128c22f44b3894212ca30dc34b0c353f9e2768fe69f430c947d0501f8066407c089504d8276412e3b386d98f3e1b62824c4cb0b911bc63cf86f08e9f1db43a7470d8f3e1c32823c16503214116106820f0022410e26081fea0831ccc3ca503f8da61e52287c50f0a0e183a81ec16f00f9186e02e851106d902c6310861b04cd02b605880ad004940ee266801d042140e624c8699095d258616482b112c140de0e78303206b055c0c4503382de029c0e3502583ba4092818c1e702a540be283852aa05b15642ab84d49b5b0c94091829c8f3b1e7c3ce4d999b3236b44bb82b512e936b616682bb14d5366616782b90596265a6c6cdf31b3605fc6d74a7594ea36640c181851b1936666d6817f1b3140ae283852694eb369c6c981811be1267e53a899ea0531a74325502790521fe403287dca04b126434c84af1f920cd217ec32305f92c7e0d581b502a529d658f82c9056629d258fca8d056e2c7a811c1b30382054a4cfc99f13020ac44da5021802e0074039501f803601ca80ec0510425406e287850b0d05094e0fc8252a033188417e4b4b96d628e41818b4a867b1a8419e5017903e1fbc1648872a02b00cc0a48078a0270a8c091812900f14046283820ea01f0c840f4833ca01b026c11742ff86460bfa805c3230c420bfa804c165032d401e343859f0c7d4006800900583ee020411250038a6a07dc0408fb5044a40067c586be9fff00e40894ffd97462ebc2328ba69ff700bc1a9c4e106a51ace2708535068207dc040802f0d651cce3b087329ff313bc01d81fe9fef13b42e446d38ec21b4a7fac5750ae61a0a7f9c7350dab1c7c36a4ff18992132c3164f838a223e0a1e3c4a101560f1a7f7c3210d5a07c419e4fed8d5a12ca7f5c6a10c9d3fa634683329fcf0a347ee4fb581023ed27d9c4df1f653f9638086cc9fc7187434d86829fc30d2c25384a506d918262fd86090d051c063d387009fbf0a247eec03903fd3f6e05580c49fb303941fa4295863a0a527e3c3191f8d3f5e1ef83d3124d3f5639086fb8f621bea7e9c1b1038603127e8c7650dbf1eb436f41a58b9e069230ec61d0c3613527e7c3210679180e27286030a4d3f360ac844a9f971544101822e8ca7129c05a86529f931c9c3b5c76d0ed53f1e0ee8336834b0c741018551045e069414b4fc58c32057c1794fc389460c8c3158682833716dc3264199833206ac0cd4faf897e3ebc2a34fc184ea033407d4fbf85920adc58c46bd8f521af27dec69d0c913eee2b784b69f731d2c3d886d69f6f18cc2a34fb5804e02ec0484fb38c6a151a7d8c4bf1f5f1dec3d387709f5b18cc2d44fab8a66150a7d4c34106a53e9e29a85429f4b04c407c4fa38e5e1df63cb877c8de718d42d446b78d6e1e4c2d446b3844a1bcc359872d06a53e862f2812d05411cde39b87a70e593e7e271803106a53e762ca862b04c93e6e06780fa9f3307440d484af0dca1ec43b146d18f0a1b427cbc181012d3e5608e85cd1f2704fc7c8c5f50a931b6c3b687a280fb187c22e407b80fa004403d45458bf2181c34144b78a9212dc2a240d98a66151a06bc0d901ae071a7c7c7010f4e1e3a329c567078d194632886650ca53e3625383c69f131e9c39b4005800a000c1398f889f171e9c37947498d6e1d227c4c2ed0afa0952382c6b70e093e1e39b87a70ef51bb63d386ec8deb1c0c365c7970de904ae3c586ca824f049c09580249f0b04a409280249f0701741094f8189460e341e3433586320cd27bfcf7f05820aa415e8a749eff3dfc58f82ab15193dfe15782c514d53df626d85eb0b413dee336866502ca0bf27bccf0d0ade3c3a7bbc3d9079e2e3a7bac2bf05821fe27b9c1dd0665) (q (ReplayFast.packedGroup 6 0x3e42d38131059a0b8464e5113a20a09d464c4cb399720c8c1928321219200e46598c9903fe09bc2748c9d2217442c17151119ff232942708cb4a21f15f42d3425f86460c9406380cd04be3262886d10d05620adc4c6510d92e60acc5304bf3a21e44340df81b10642444c7f384ed18c607fc01a8bf30c0a444464e5113a21e0c941909113222b10ec1705113a21a32cc631910f037e19b40d8867b0642327430784e903fe00d45f9911182a604dc4b982b11319443e886832506420f1c1718c9d056a0ae45304cb399720c94190803903fe13a4659910b078e0b8c2f58c9ca21719b4192867b0642442c307510da20a32641928321221232e413a826f18c63274885c14b05c144268828c99064a0c847f38c6304da327430282e2a20f00d427681fea20b0c8c192826104be1314881c01503fd4406192832721ff014410650fd861e1db287dc31b0c2e1dca331c7290cc516462ca8590a1f31aa482d50f78b9a17b287ac087075143ce0b8862b08b93f063458fc0a1e3029c0548024a1df01c40378024a1db055c30b82f2a1d7122c875478b83e21e2a875c69f0c9d43a62f182a4a1cf174c0908296a1cb04742e6841e8e271c3438950e387f610a25e2c3d9178929061ec83cd14813f460e8815908ce3f4425750e18576046c2e7829685eb1e640ab830b0c2e0bd286fc517157143760968428a1b711944b850d983ae04fa071c5cd0be1037e07180df038d435e0ea830f0d1a0afc19950d5864605940e350b782ca0bfa859c067216d426e249909b216600925e2c3cd1789434e2b380b50791434682085a0a0c3048483042f58e220bd249ec52f12a60f445e0452f87b60f3449e452d8a5a1304297410b8202042c01250cf80ce04fa320c6150c81433610082490549432e1258fc48e1f048438750c981b6097a7e0c4af1f8218fa387c49d0636174c12582950e1e198a863c3f5082d43161f6866f08b9430e1a7834d08b542960b28194a0c3174c14a5033871a2c4a80ac16b038d2c4e3328669161f117c583c1b71f192c0e36c86e4941706dc22f49018d921cd21e3c90120660f1c505890116062c1a585c46520712c0e0f2909e92032c3c1ee8901079e2c0c05583c703c2282c1ec8b0b096619a41e48fdb03322bf6029901495e31a34570d093066d282e57e8493078d267e0198f990049264e7cc80728ec33f0425743c795fa282c8618af10ec22c2c4cf899303de12cc34f8b1306221aa45878669078d1d8657e90c51626430c578899f14161d841818ae10c42193c34e83d9161d1d868628b13133e282c8618af1039e4184393871f07b22c3c34e864f07564294308861f0ec1267e4cf8afca09f1b64533c725066d267e2488afd1416430c5788b130622118c24290251615264e861899f209e24045788a0b07ba2c3c34e864f0c420f6c5708b0b060610e403d8a6705d2264c03482c91bb1413e4cf890115fa122c583c3db1615267e5898afd1202431c8628b0b1416430c57881cf20fe1c9c38f83dd161e1aa425981af160e267c8644b0788d22c1c82790c987a22c0a863d0c51616121457e50c59416430c5789067839e41fc393876b20cd430e11f89012186090458750c387be2c2c57e90c183e21ab483550bf83de416634f9058a17b026435d4feb89223faa83ec1e50d5241f285dc1e5091a427a85cc491075d123e34f848e823313a429541178232045c12987050d6942860ab90a082c305840b18024a1430c2c85050b7823604fa85ac167032d42ce0b08103032942c62a390af8d921e0a856c6210c9d42ae21c807aa153177434145918b221a0a853c1e3201141fe188907ea14b118c233864f0c3e2c1a851c1572143185c17a509f8d5212ca84ec7930e4541ce0b39072a137043c0c950998d3e122c82d5097837a054a84ac3332127415409f50919f0a0a8a847c62b08c1423609182a0a117048c151508980a20842843c55d0aed42162838210a107054403d5081823a04fa83fc68d0669123e0f2848f096541f624484b2a0f7059c22f50798a220daa83bc1b701890f1e1e383dd12010f1e5058af120ca1c9c38f83cf16060f1c1c1838d160e41d60ac8469089718542255073871a117a838c1df020e064a837c38d0ca541b60f7906b890a12ca834c1710c56117a833c46b207141960e790638d2e0cd2830c6990669417e01a81fe9fa33f440c5505d89ca14aa3c6c7290f19416e0f784b2a0b3121c2595057806a3eb282ac6db0e4d414e7cc8076a067090c4805013847e01ea806c555045d3fb6283901c9fd318542244fcd81f6002404a4761960e0e0c3b04fc18f261d924cfc55b209e267c7c646e98e661ba27dbc0391f5b13a40ff4f99809a013c0e346b98d721ba27cbc1a90eed3dce2ad83c89b33156c2bb499f960e0e0c3dbc6150ec11ed6072859704c91ece31f84df0c811ec624c8f988f5f0c9480941a5857206923d6c02d1f2d1eae26f8fac8f53137c7db47a7894640ca3cfc31f20191e5e6cc899e8f1712847f6476d86323fa21a9c34106a51d8624d8fcc8eab00c47e0419b8d36066a127c1f9049d0cde18c8336844b07dc112422383ee088a14bc31d052d082e0fa820a841307d4104422f863e08ba1c4c345071109560fc825484a307e4128472b86323dca199c31906650cc618c8330865f0c6419743e9868e0fa21f2c34707c9) (ReplayFast.packedGroup 6 0x10c35843b7894a129c8b240a381463152126c6b70e61028e1db80a307f635a2051c4070816103c6ba824d1aba110c05181bb20e234dc0178083068a45b425284a3094e32340c080cf101a28f407a86cd06ba1ac46a8803d06cd0ede1f18d75081232346c483b7005a09346ae8083012a1b1436889d687c736241268d5d010610741f18c8d0302025436286d11a310f8e20e824d1aba3624041840d1a6e138c1f18fa8883b00b4017841d19193fce0e084a50cf2129c30d83650546132c1314d19805a06044ebc0fd077309f468c424d877235a44eb824d141b0ff464649d7894a128c253839b0732007c26783f4849b360c62a802d19a2020425284a3069a0ee46b48fd919ca03341268d37074635d40c080950d8a1b4407a424d98aa00b425284a3069a0ee46b48fd919ca03342538341049a0e8400f83f50b1636247fd827506bf450c39a424d89c20d04668853518aa00b404084a509460d341dc8d691fb2339406681f722da132426783f500363fec3598fe10e5a1cd46a886b10daa0d7c07c824d0ee10ee662a80a3077232346c189d71aea3fcc66886730cd612840d981bb094604340838d1905fe18e40c28b57141a0bb41808ce5145a432416b8fce9fe745dc4ebc3b90812323220ec40d1a6d106e2c6826487c71cd43648095030a34621dccd83005a033c07483b7077234dc20580f50d9e1d6c2028d890cfa19ac0d981bb094e35d40c9863308e215dc52043b9805a033c1a38ff31ff50ede0bf8d1881e7107420d83b9076e3e5a051d183081232342038d8907ee35a406784051a6e00c47cf87350daa03e405180f306263462079c409080a0fdc2038c8d1a6e35a46c480311f3e033c7f940a3814619f433584a10aee03cc4df83d3138103ce25389b88147460c20380f2813f027c05186b081e712848c1849113ba124c4b881d10946275c8c38c8d1b0645b46c484df2312179c20283f7230a34dc6b480f306a60f8c8685189894227748c1846322da278c2e68691095e46143b3827b0f3a17d28c3c4092305461620283f71a6e35a401884e3019e15ec8bc51839aea45dc25084a312d206cc0dd8196a30312942519168a2ff129425184a706ca0d9c2648019074145f6339866b22f71714326517981f240fe81f85a8a2ef19cc335864ea2eb18dc68c496992d245d44ea846b13ad45d6233846913b945ce0888194a2e312942518b9708ca2e7a7f9cff301e945b68b6916f8cfa19ac2bb516da2da129c2528bb509420f345e9516d87b2128425284a722d72ecc1e78bd286631a5c1984fff81b63ffa8b4c34f1fb1459e11f82e8986b312c30d8c34a2cb014c1b346438d16190a8b1c5cd023a1a4c16683370e4a1b643a6879d027e458621083790be918ae315817105fd268e188830b1345457e299912989c244a286dc5830c2e095283cc05d20f125a64b490db12d53f967f28254a0ef06ac83b515d8d4a416a8adc60d0a55440604191008deb095437a8ca4a2b314141b4515781f6455636886c487d30f5423740bd8f5218cc0c084df0af6033c3bd87810efe1d0c36986c70ebe1e141f48f9b01ea1eb423885a104f602f42558f94a2a719dc2bb51518c3e11628a7c0bb012d45360418090829f053c0a281c6a29715bc2a1514984fa44840bf87950da63e6a8a3c29904254516310864aa2871b5407c45c38b86192a8a0c5e521b944fe199913da26217c289dc0d50b0a0faa89cccb90eed00260048254a2631ca43d24b5796ae2d642338a208e131e143bf46eb84aa1c24375408583aa0cda023c693066d003e0fa8085008e003a897c14900f544ae36887311f51441635886cc989b44ac3c08546985b44148978c57226644c42cb8c45185a09a46268c41224244de8958794a25b0c8c192912ca26b09fc882513386460c9414290c8a26344bc2718c44a25f0c8c1928c5d225b16341438260a2571ccc7cf51299f523e8c2a15127898a132c295512586162c52891c37d17f944862bd86f2a23f090c294511d8bd6169a06cc77d01b1446e29a87a8a203110c1c540d98716025423480d887130ec41c44c9d8a6a333a12fc25f193a440433f866d064e0c847e98577048d1be665986f90d8e401288cc2ed1985445e2a4813aa22719b433d85bf0c1d44368868a5e811b1afc046510b864a0c84885511181020242884c5350ee1327664e825e9973127c05281a8996b10142594ca18cea06e41fc840508b932761928327202132662118c9780a60daa631c14b05cd165e191832501cb03942cb8266986700dc1ac4a0f81f240fc2d3425fa212318c619825f0cea0c8c33681b1037232d46508191192e05fc8888a0f193a0a2c13f8cb90c96326431a82ed144144466508cb504be19d4191866d0642285c1768c99050e32e432586351459283e650825f0cea0c8c3368a0f056227a41768305193244444fb4a0f9942097c33a83230cda0c9450782ed060a326450a9111850e192a884c25f0cea0c8c336832506420a3414482851972327464c8ca1196a192c64b863505da2c5c54082b116892b8e1818ae2a00b020404a4cb385da329629a900497e728044ff830514192b56205860e8e0f1e142d3425f97e60c8c19291051932097c8848ad519420bb464b425fa20a32647fc8ca522222fcc1928321197232cc631825f0062444c56b857d04a61c1c38086d30f1e))) (q (q (ReplayFast.packedGroup 6 0xa1c82f4c5b896a12ec88e4c5582922fb261ac4f709ea1454374802d1479308627b84f509e2070433c82a11842040461a8cab18aa00a480e8c0e98ab13dc27a8c351956070433c82a109e24074610810109ea13dc5de8c3519ba03345fa8c39826e13d427b84b509760dfc07c83450da6102c3ca911d120130d62788c10984313dc27a8bed02920e045fa4c11894a129c1b24bf5894a129c607861b17e92fb620785150cd61284252867917b7183c21f4bbd894a129c67a861b193d28f625284a71869283620780d88dd31ba40478409186123360fb84d922111ba6339866b0c9e023c3748c4f18b618e462147379b1635f431c8d208dd3036404780390ce612840d981bb0946313c17f8c39032e310c5ab82ed187a036e06d828504ca13140ff4579857e110e09d83e9a0aa0cca08fc3e914ad035606a85850dd5023e007844309b2023c0808c6703ee14d408f83f7080e10146408c9518f20d1c51e411f811e319c221800f190e040426c8579192a102c08f8c788af314d40fb87190c6631e41fc8c81068e2332047c443011e1024206800f09b21cdc2bc8ccd198a0d041fe8ccb1ff61cc43c286e90af61682374cfe719a9168631985a08af3103400783fd141a15e42078d428af3003c20683fd141a2ef426c86e90af2103c6b885850d6633a417580db050a09925dec00f09ee13d420789008dd30d0429a81f70dd1283629a81f709b228341a087190ea6359451ec57b0dd31ba47fd4a0d8a6a07dc26c8d2f068a28346994737881a003c26c83fd081e1cdc6628d2f068a34cc6a181f70a6a28361a38633119b15ec7d747378bce1284252837106fe45fc21f8149181d1c661a0911b1f463fea35bc2ed16ad110e007808f088632422f4c2ed0c6e2d5a25fc01f0225110e8bf8d5306e2103469e411f823e0dc463d43e997b6119c5f042819aa6186c65b408f811e1024140438983ba1a6419b8fc920710a06047800f050210141b88c788503023c0078c7b076e2fc4202837f18f1023e04780d8823f0edc1bf8bf08203129425384f709ea319430d8c7a81b3003c1ba8c7b076e0e045f8408f881a233406c800f07fa04041a084dd005e023c08f8d591ac215ec7d4872d05021dc40fb8cc88503129425384f709ea32b430d8d44823f00bc00784dd01060a041bf811e850300bc88087371f51047e00784dd07fa305c1db8fa91a921cb47c48388811f0ff40478d590a6635b2047c8cd01b20404007808f023e0dfc608411f81b2023c4668101001e0edc1b88d44811f233406c8101005e003c26e8fa90e5a1d0c25e866b094212940d981bb0cf2110c38c83eb018e023c674837f185600cc0a4843f0502183a047c4bd01b22334080802f001e13747d4872d0e86110c1f583e5023e031c7c48083070e1cc43ae87850e6a1b2404783e90b4218dc1bf8c0687d317ac25f814b06fe2ffa047c083094601840198149011e17a42f583a7137a04f41d886d70e961082047c5a704d2044c0ba83e9011d12fe25084a50d6d040600784a1094a34a46a181010bce17ac3ab8cf2868b129425384f709ea0486654861b1a4904066a183fd1a5e110c2bd800f09b60d1433586790202183c0908d2506f213d46058a0d195207d451e8cdb0e321d2425f85331a7928f6019814b036606ec06d82808243052c1fe8d2f010612940d981bb094e186c1b38ca9002200f400d805303ea302c013812119b60a061408197022504861a2871901aa0482080c4a1094a128c2538bbd179e10fc1ae810d0202052c69283c719e63fcc1378cda941b00cc0a389d780a201e2480c4a5094e32ec30d8d56919b003c206837b1a651d5e0a5843e8ea7129425384f709ea32c430d8d4c81b3103c6438c7d01b2324238cc44322750366041800f09b214cc38c8c81080631e40178fa90e5a1cd43978f890d92036238cc533068a44047c4872d1ff6102c63c41c5830a0252051d00512020d4a007c1c51a6e003c0518131094212942078c8d087e181467f813718421d4c02987188ea712940e28d37094e0d9c38cc36f1aa11ad62f683b98f3a1dd20e2c40b001d02f62bd903f1f35003e0078d371b12071462a840d191a0fe46b484051aea01840168cd11b0614d405e41c5801e34dc61084051aea31540e284a1036606ec253840d191a064c0c080c5017623341e688d082431d2435a400f801e00bc62a400f9b12138c7d487310f0a003c2bd81210e320ee42d3412182421c662f380a30dcb04c4368c4a102f7129421f4121991a3624007857b09c63ea439887850b4245d44eb400f824236242718fa90e621e1439687010e6a028c5f684a5092e128c6b4834f1fb23394506857d0daa138c1a082750eaa03342d485a70396056486d825504a611a4224830b02361d4c3ab870d0e321b9c870800f214504866c484e31f521cc43c287350daa1cb4380834101462fb425284a30da235a41a78fd919ca07e42be83f71aea0ff464682750eaa03342d381cb02f6094c090846b0b51048625084a5092e128c2538bcb17760484872809f0e9a1b92368cd8909c63ea439687430af60fac0678c8d0da2275e2048d74901b04740eb868b209a12ba368c6d11b111ce61678f948da3138c7d4857b01461cc48ba878509c604c425084a50b421ade2f3843e871714cc3a387490e721cc41c5800106a510760298fe087c7) (ReplayFast.packedGroup 6 0x124c0cc517f862645fa86ed0dd027545fe235859f22fe12ba8c6c5010a492fd62b18bf4a317123482d5189857e110a2fbc5f72285110e0ea84428127145c049444381de0c342214093856a024a8c3c25b211917de2e6874b0f3217d22f9c5f70caa17ca8c2c2b90125460e0e888c8a2ff1d9c3b2879d0f2617c432c900699cb046c672517589260eba7adc3f9085132b66568f6106ea3d6a88bd1170be1354609682a48ec312a46a8464383961a1c23587610c8545b616c860ea2b3014c1e2514f835611727dccfb9027d452e2358311012d152608d82bb0a92024a8a1c11d2285452612b9018a28f046c14a514386ba44ee2e6842081af035c0974b71879e2dc2890c5cf057617d2581cb0302750fa60ea80ef061a0fa409e511d81c2071a2a4c549027d3cb631c86351e59442e1f6843ea21304fc2a485f0a20b04b41514f679c1e3d7c1b98f66a203073c876c3110ed943ae24990708b87183429641418ce219a42e1413d8282067409e50dd8342062286dc43f07ee10a2868c6932129432616789b294e725fc54582b314e542560ea9094a167013c2144f9180ba08425b9cb73079a2e027abc5cf1f223d5a851c1d520ff0ccc839d1310be92cc608e811b16614146343859f0be14136009801900f140762e7811b1f2d4056028804f054907ce0f981c68ba7174c7e4c35d08411cae1bc837f1eb1025e81c8fc90e55024e2e785f48003025c0008092a01f014c8ac43b9877217d23c3c79d0f0d3fee88280fa9fe7014c1b44fe18afa033412a4fd9805e457a7eac0cd04a503561a380d49f9714e48284fa589b6447265bc1d9196d071604081c48b43137c2d04fa384fa44827c4c4df22913dce013914e9ed313648a54f5783a642ca610c1d1184132e618f8cb89c0b0c7c7e54c9b8512326a61ac5e5186937e618590ec9b1318848754d83839e41fa6bac48320e535a61a08ffa8e571a643954d6181d21ba26aec0ab1ee53566350900e9aa32a441ea8a948447020429a82229a8b0e4405783c49a6f140428186829a53139c6194d1988fe346214ac5cf052934661f68cff82ce117249bc93707b60f445dd493792960f3449b4ce580d60adc86c4cd1899a131c2924ccb80b60d9a49dc1b5035a064a49cc93b12720f441ee8bbe927324ec49c83cf12a1332629c83a092770f6c1ec83cd1275331e02b81c6924f249c49683d1171d249e1ed83cd124d24be66383db07b224ba663c92d07ba2e9a65dc3d116e132de1978fd50f3d32be0f080a9038d327e6518caf193e0dd46fe4caf995e328e1be8ca2995f327c6fc4cad86de0dec7b44cab89ee0822651c38106ee3d5a64fc37b06de381264dcfe71fbe13a48854c8d8b22099263ec4a70156071a62ac1d5027530d61fd90dc9843119c25747f18fe21352608c1cf03b2075445647478eb61d1a5fac55f09a92fb623a838d2066117e25981ab035e117c3388f8c977b0224228839e947b079c3d390ef09464052506c1e11fb524060f18fce919b07440c4461b8d22038a298c76f0e523f1a129c57d04a5107623289c485331294251858b07e90a062c685c880ff0dc403f412189da0a2c0ff408f86ea01fe03f84d9050101fe03f8bf50a2a1ba401484a5094e048414c8901080a0fe45f685310c3632c420e808e8a633534686841d84fa323214cc40b02430a640904281894a129c140429980fe0dfc5fa4121894a129c090408f894a129c610407f876e34341db807f0a2a28f4047802d02fe31945068d530df2331a03fc3b719560144480807f09821454374803520be09a414c8bbd04fe28342be80cd083a343469280310a621b3407c813100f114c6380825505da331a20ec75319550a6613485150dd203a448084db054e17ac147918117da0d1c2bd85a70f1e040466388cd1aa501fe33586790a2a10746558051182228348c0829917da2ef43748035203a42241138c651202183c13d85eb0af60f1c12c825b186a136c2d38d250f1e0d242778f8b004a135403f85310446331a61ac57b019e137401885a70f2a01e43698fa4982310746558051038219e41248c110542084a608c41d18a912d61459106868b0f3454f41018a2a13c427b84f5068a2fd420e81010dd10a6620e8c34820313dc27a834517ea040413484f120be441c262890104f609d45de8a0d19560a64131801b228d0d1625a837f0689283625284a7141912d628a8c7d09e2304427a84f7096a102c48044b5820213d413e8d0c820313d427b84f10a2a04041bd8345182232ac3a98bf5096a31f620680d88ea7054401b89d6896b00a427a84f706f60d141fc8bed09ee13d41bd834509e230446868c7d120212d464684050ea532360c18637017931f61bd840b0689316e1458ff898ab32ac0a88c39806a275a61accab00a2451a610cd0d0c36328a506ccdd0c36326a080c4f709ea2ef4610918102022fd4506802917da033c61c4bed894a129c657861b1a9128365f6851514192fb627b84f5177a19ac33c85151202183c2f583c7186a03640868bec986b19ac33c85150c1e040425084a501d2408c21f41018cd6128425286790a2a316c5ed8c2118aa04042058345230213d41db8d49186a033c27b84f5080e1d4c63e80fb030228f263ec4b52255316e610918109ea0edc6a48c55020230d406784f7177a04c407c86d30f2a316c4808c6589da)) (q (ReplayFast.packedGroup 6 0x14c64b84231ade0f9c3a487311f52135c01a852b086a01e262fcc5f15fa324c24d8499080a0fe46bd8d6f03020f9c237c74708dd0f9e24d849d019e0f9a92dc6a91b312bf692d925d18520dbc57e8d54a4bb0df492dc40d1a81150631a84df0a81496682f84c121111ce619285db0d0514460e980650e71017602e8510a4af148c29084d49d971aa42ad84b3035e0f22764cec91d960de46e15255830202f246cc8d900ce25ca288c51106d1494e03580691161494626484c30a55164e1ae8a428b1f164c2c786828e7f1cfc39745878b12161c341491192920c14488500d814a40322eac5d70baa1352927d04f02750b6e16d908aa49b06f41e4524b8e4a3f1a89dc11d2275433e0e990ce8cab195419b4cb9859a3f1a20fc555063e126c39287270e421d3465c8773088e107a924c4b7215e0002387c2a90e1d0fa615f83e8a35f0d948d792478a1a1a0a8eacd370a493c968ea8f24a48b048c0a952438aa21dca3adc5170be911c63ad8470a48301dc02680530791015e1b580571f1948fe0298076a0e741cc19b523d8a760e6291dc2dd120148e62db860ea46f125432852358b8a194281bc0e9206d48ce29185210c3903f609182e881ef023c007400381fa000c07b522f8a0a14a24f4c30513d147ce16482b1133529e64f58a8f061629e259fc30514ad286e50d8b3e8d2b1a543458b88a3cb289c5c2846916f92ace559846913e147368f28f1906de3c827d1c4df1f453e260168f88a36f1a448e64a2583a628927fbc2871fed458634791b69fff0a147ff51478576451a882c5df22c142ce2f291049f2314447c840f3893e03ca375c1f90dd5045e08d8116964f014c8594b19a3e62c9c58c8b6a964f0ac41658b2696330ae458c4b5f96be0b2c5b851a38ce219a48d15211a42248cc9178b6aa4670b2c16789aca4631a44257522f8592270a916c015003601e27bbc21d0de21c9253dca7b13d92d265b48b49060628da53dca7b06062a0a5c8d22d1eee0f345c8522d9eee2e9a915c36f06f63d0282ac13f20aa0cba914c509077a3fca913c051241d1d6e3ad872ea44b0b2c4ed522383de3f6a90cd21916770ac41658b3aa4430c0c5a3450b8a16083a3c6c78d23ed2c6e58d82b713612c7658e82b71365487e0bf86f8a40f481c545521d8a02486e274852894db25e454182b314d947ce54c8a83056a29b23c6c78d23e548665c182b91635485e5448a71056a2ac26cdc06b027d365e6cb83711b35485628e851b13bd458e0ea91628d7307b419e404b80961ae2909c60d0a4d48464bc8a99059a2a0a907c50b042137462bd857d1ba148361518796a4171e14904c57b0b51481e53e830313e5481628e851b1759480e74f837d1b5d1e1e3c38dc306f6371a3c3c3810f0d48068fe91ff9be60dec6f551fd870246561be8f38a16314d404090b101212d662e2919496232d6458851fb96d20f645b351f9821a2c7a7adcf5b087d47961bd83751e252c468d98b1096e71a4c8f28336919b056423388cc96e32dcc1ec8b70a3ef1a5c19b51f596720acc4ec4e5186e639423c3c37d1d9515c63c38570a3e71a5c2b851f1835a06f406251ef8a2e15c25acd1b303aa073c4b54a1b96b20c141888a1a96b32d641818a52a23b13141324bc5a23a099a5afcbc517be0f3c5e04a1f96be0c141888a1e96bf29641818b5ea3db231c49251eb88fa19228f4c59f23ca435a47cc3cd11f1479e24583aea3cb44c42f951e3924a0c4c47a51e18096082a8efc067027947760888198a3b704448c751d9893a17347cb490d81d204ea463c8c711920c2c4864a2d860e0c2451651cd8d264732565c09d01362b2a463c3050622231a8ebc59f0d0e076416090fd2262038a8bdc6710cd2121c8bd4a2583aa072c46445b388ca28920a0c6710b66050481651d59bd20dcc78e51a7a34e475449182c71165475615f82c11181469e1e388f5059a22c2481c257234e0bf2462c903061e0c44462490391aa0c3448151d38ce219a4325493f879a24fa65dccbb123d47460cb84090321473e43e83cd10ed47363438b84a3970f641e789c8a23b19fc33e80dd2239472608a82a2a38f1a4c1994b3f944e2cfc1858b84a387470c51d91c5860a28628e1d14b06062d325a8c30316a14706284836ca37f03bc50851bd8ce219a432584070c9d46ee2c68262a37302ac1e251b78d221a4c5c0507f8d2641fa851c693214546d65d7846b146d46ce0ee81d103ae25928d8cb89062628a28d7c50906c915a626085689dbf09c476f4b41971228a41858b409db33c4473d82751db146b64c68965062626da5bfca2d08ce2dfa2d9c5b320512886180830d061e2882588c9b10396289a221c11d088515a6261856894132c441888a08a3570c341878a56a35314e41ce4f658a2e382c7aecf6506e63d727fbc58d1fed1d863b088de91c323941e688e0a34f06d415051a5891243e23b6c2cd0ed92bde2328af6a347171432551a188c6105a8cfc20321cd46762808528a337080c6de5187839e0c34199516185a6461a86ec4cb099e15a284ac0ef061a43723b6c11d0b9a075434983110eda4254392874d0f3a458286ec1cb06661c9439386d90dc643728ccc2bf078d465e150829f025208428cac4910c9144f616690d70b3e44f28bfc68703a245fa825d04b095d464e0779116a323059412b82fca31f) (ReplayFast.packedGroup 6 0x7cc24f8bb309362f2c1f286271f1a0f0c05580b312860dac1ee850517322f4c23d8b130aed189e24e8499093e2ecc24d8bcb112219c45fa83ef08b2117e23d8b98870f10dc215838708e6126c24e8485172d0e1e215849b093a117c1c38b9688bf07cc3138b1308bd189e0f990690f1610ac06f865f093e067c24e8bb7169e2dbc5c68439138e0b3483f853f060a019c5dc90991269188e1e18f8d08460d840db8461084f188c31384d48727156c7c641f383e610ac0f984270932037c217842d137e2ea41c98a9483e7126424e81f3084e2e620f9c0df084e07cc3c587418cbe067c32b849d16c610dc21c8b9d0e8226ea226c49f093a2e32213c49f093a1d1c226838d01be07cc3a48427176e12645d9878b16de0f9c32f819f0e862ee421c89c7059a41fc31a8d76884f127424c849f176610f48ae89c7126a019c2134749893a126424f844d071a1d1c5d981f301be0f9c21b849d093e12645d9878b16de197c0cf8bb708721d0c4e38bb9059a18dc83f474788561d1c226838d093e12642168bc08e8f113421580df09320e3424f842f13921d161c98a9c8e871a7c30f8648889b07cc1c3842b08991d0616690728e7f353c1b78d34889b126c24c844d03e60e1c06f842f0e7b275424c849b17ae2a9c1c9c06b072512c605583c8889b07cc2168386884f01ec60c438781be126c24e849917961e2c5bc8387179a43e43548941096607ac4e88427086e2f3a213c2cd00ce14fa1c3c49d093612645e5878b16f2127c5d880df0cbe067c1c38bcf08720f744e88941059a426483f853f17a201841888a0d14890e1e24d8499093a2f2c8ae83dd128107ce24d849d093207cc1c38427090a2f2a213c49f093a126423a838d17650e4e167853e870f07cc24d849d09322e642398b9683e7037c1f2849b092e12641c381f3089a1cfc1c98399073e004c04383591a6a2fa439e83c9084e12c45d0473d8936125c24c86690ce2156c8ea843117410e4e1d1844d01be34d40f983e5093e126c24c839308562eec5ea83dd1296181e055873c872711341d181f3070e0d3421580df1a6a0f9424f849b09322eec2ee855b0c0e1414290842f0725181e26a8be90936125c24c8aa70a5610d4303860d13aa16446788fa1056e2cd239fc44d03e60e1c06f83e5036e02241cf83a1074634d439e855b07920d84216852a8e7b48bc8ce83c88a7f197c0cf81a70cae3e4a236c677077a10a2226c3f708121132213c427077e071a226c3e709c607cc236844d18521d243988f9f1f5200bc617444d870e07cc22683e50a3e0d342ee8485085e10b439f855b06fa0e4c6848c148a3f127c24d84990a3d113606f83e71ace1d6464541f3885607ca1f0c37d183d07ce29f83e707ca0e1c3a08451089e0d3424f849709321024217842d08fe113461487450e921cf439887470ad61d0c3ae8be707c217740f9475d8e820f9c226875998521d243988f9e8e870f9c2268c290e921cc420480df0e861d023a3c0df07ca0f9c39f87439f3e322a39fc525231a17743a3444d88fe10b421784090a7e0f9c3a084e308a2113c22680df07ca359c63f80310e861cfc292918d0e8f14141c9473f8e862fac24b873f03e702dc0f94743884a0dbc6a341f38ab60e4c0f986828e7f15ac24f84991f521cfc1f0453f88f614fa0f9c6ab084e0efc0f9474187ce11342028d2d18521d0c3c7840918ee1d0469d45dd8a06177426a474198be0f9a39dc5050a550e4e92690da870f0e1c1c983950a7f127c24c842b171d147e2158bba88db126c24c842b17410e1e24f849b093210ac5dd838f1741037e06f837b188e037c39d83e7070e0dec2b784db093e12641c08c0900a6498c6a08cf10bd611b428f87790e82314c1f0446d806a085c91f8ca7070b08dc7c840df880a037c1c3856f07ce127c24c8385081a0fe46428d630af630a43a287430e7a1e3c1f08fa5070202dc67d908318310e161c083e709b60e1c2b786330e8e1cec24f849908da1d643ae875f0e7a1dfc3ca83e10a7e02dc25e8f7d24be00dc029807507f2054467b40df8e760f9c1c3837b0ade136c28a849d09322fa469887470c6634b41c284231a4e0e04604922901be2e7c5cc8b9b0d3e15da39dc73b07ce0e1c1bd83751a46352c3a392608e770dec1ba84051a450e1e1c3837b1a7511be1c08c0881bf014c24d8497093a12642118c9922ca132c1c683bf17960fd406f8439002a2bf21c3d26507ce126c24c8c590e760e1c6af83a31aee10341fc8c8f1ad606042378c288e770f9c39d87491add49961f2837b1f0e34ea6a0c03500a613c46a0526382a2324a7d2c27b1f493e1e01d835887cb13bc1f24d419a82325a1c2c533070a3e1c29f526187f2351a92fc3f91829497635185769b0f156c9204d7b80a601e26b7cc2907f235aa6aac037247d3506217807898a702dc05d8c0909af00d491f43e587ca0f9a1c3c49f09360e1a1f2c4d70982126c24e84e91a820df41bd836f183e353c64b84231ace15ec1f287490e623ea40178c529a8313a469a83751a460e0460484c1192e10bc684c053192700d403c4c5f9f463422614c57b093612741f24747893612742bd846d0e8e0f92236c49b093211b257ec1ef00e911b6319846c870b127c24d853307090e1e041838687cf2bf46498c5f1a8200c41be837b06de30a46c38d550a0a)))) (q (q (ReplayFast.packedGroup 6 0x13ae300905c884b07540ec88bc884714d42a343e782fe14d40168f6907c342bc802404b87ce34cc1f0800f08da35342068c870686313c6668d79005a020429a804a87c30dd427543bf83ee0204358404b884a11b46a684df07c2149465884ff00960efc211452589be13bc283902f1ff214a42f382690ad6169c38485428a3f455407c404b83ea012a275cd4d076e0e0460d446f86ea003a236c4a5094e0f02226c5070a5110962058d7c8847103464343e7894e0dec1b7837d001e35348078c1a877f033c06683be87c315f42bd83bf99c246046b241f392fe27cc0778a64834f11ac0e88fc0833f16ec2d684d482df07840cb40df893a126c24f81f301be147c5d840df877e05bc23a878b077e07cc06f859b0cbe127c0cf81a70cae12742158439081610dc5db8b6f138e0b34884806108de0f841e0c50506c905be1df842b03e611320b5c16f02d50efe1f383bf093a126424f81f31766037c2cd865f033e069c32b805d0782108c2128407085e10b44e48bc108da0f840309109054e0aec8598b2888db127c24d84991776221c24b8505084e149422e81b91fe90f9e24c81f3093e12745d9842f093207cc24f849d1766037c2cd865f033e069c32b89c907ce2f042058c3508de1d1459443e7893207cc24f849d085a2eca1e0c40b01bd0efe06f84e509d613040f9873d1fe60f821deca4f07ba23420f9c3e703e6037c1de840720650ef606f81f30bfe11b41f383c10cd21994333865f033e069c32b849d09322e6443e859b07f610bc68c83bd055e0efc1ca83610b8e1352236c3e717da07cc35686a90d4a12742158741173a145c5cd43e783e60f9c236853f0d5a10ac21c8a0a8a7f126424d83e708da12745e5842f13aa0b3c553446d8a7e0f9c0f9849b0932162c2c48bd90d421a745be846d17a916261f3863d0f4a1ca43cc870b0a7e07cc332849b033e069c24c865b16fa16248e3465b83e6126c24c86ab17aa0f7411f894a8b170f9c31e87a10f1214fc0f980df0b36198432d849b033e069c32b84990b1647bc5ea458b8d3a1aac5ec858b16f918f606f859b0cbe195c2f8458b8cca1e643cd87a50e161e4c394863d0b1343f41888305160a29245aa8f7b2322092414a8b348a7f0f9c0f986610936067c24e86a90d5a10ac5bc8bcd08da145c3c6446d81be166c32f819f0cae15bc3ac43e783e60f9c24d849d09322f2c3528bce87cf10ac0f980df093612642ff8bd6878307cc06f859b0b1a0f041f386a50d3e1ab421586670cbe126c0cf8657093a2f445bc8bcf08da44fc24e849b16f20a9c50582b5211a2cb2236c49b093a0c441828a451ef62d4a22fc63f213a471a1f3c4990782126c0f980df093a2f2c32f86570bfe117c20583e688bf17fc5eb869d0d562f645be842f13aa44f42da8b0487cf126c24c849d1796037c26284cb0cbe067c0d386570a4a0f84030842f17ae166c4ea91090b6a0b1c58243c181be162c0f986690cca0ef41c6891119fe037c24e85b507821ab42158439126a28c21e0c49d09322e6406f85ad0b6a166c32f819f034e195c24c842f077f28d44df8af917520b1c8c943bd87860efc7c642af87ce0f220f9c91101be117c157836107821d0c24c849b03e6195c24b865f077a11b444c859b033e069c205842f085a27545eb8ba1071e135427285c707c22c1403082c7221111b62da85b10b5a10bc2c38b0517b22f5c4ea8321227a2df2157c49b09321d0c0f9845f01be166c32f819f034e195c61a8b3508da16d42d6842f160a2f5c4ea82af081611bc884446d8e86117c0f9849b093211b41e0889901be2fd41e481bd17420e3c26a85e121c511b606f84eb09ca1cf21e0c7430932126c0f980df1742102c1d241f388be0f041f681f28783117c3a1838d08da06dc1e090c50e9111b61c6839508be1d0c06f873f08da19c42c4834d01be126426a84eb09ca1d745d385c70b760f8457c8ba9085e018428b89bf058e14fa236c45f092e0fb422e81b5037211b434184250791117e22f8743093a126424d8bcb01be2e641c683fb03e5117e3a1849d0932126c22f8bca8e871d0c488c40701bd1d0e21584b303d61e2c82d80df0b36197c24d819f034e195c24e874312822de44e8843700ce24445e74743896607ac0d5878b20b6037c2cd865f033e069c32b849d17da1d0c5b189bb00ce10dc5ce8911859a44223a1c78b01be166c32f819f034e195c24e891d117210dc1fd894700fa43cc16689110e85282e24d849d16f20b344e84935834e195c24e8af516c646244dd477985a23fba3afc505192d1d76272857688df0df41bb8d2287c311bc1f08d348eb30cdc89885ee8e9302ac0e181bd092e1a0c3a4834b06c2037c21384e50aee24ba3a4c42908a60f0a3a3c2a71f9d11be1bd846e8e8b0aec8844743a2120e04851473f8ac60d841e4473d8e7e0dec1ba8d2282d705ac01244618ab646721dfc1b7077e1182313c2bb1ead188e1e183c50cee0f9e0de842887cb187c230438787860f143388a0a83e7116422d8671160d05c60b8908e81bf0e1c06f849b0932189c0f9842f085a1cf20f9c3870c4e037c24f849903e610bc21689c90e8a2f020f9c3e503e6189c1f383c30696188a1f3c3e503e6189c06f83e70936125c33486710cfe156c21683ed23aa11646ad8d67080a30a469a838b1b01189e24e8499070e) (q (ReplayFast.packedGroup 6 0x166c1c5812b0d1605e411f9021026604d43e3881901360c7c3d84135a04204cc0eb84af0ece1b6409a883d0f920b3c032813e826b0c7c0eb84af0ece1e742cd902102661ec404c809b014a1f743e982cf0be627fc28c87da826704d4099828b1bc502fe2cd84a90c220fac8618a4501e602fc3f0831110e204ae11f87c307aa0f7c3f78afd0fed02fe2cd861101e61994337868b03ae12bc3b387690f3a04ac299831102fe21c42b6883d047e409c3ee809b017d15b6345859b03ae12bc3b287930c761d9c3ce86130be215b4167831f1031184e2e68613051638e2309c34b069e0a9c1678fcf035a10a4410456d83ae12bc3b3879d0ec612642f887730bda0b3c2b68241104d14ce40a84fd0be20b3c3fe44fd86960d3c2e685cf14910fae33886110cde1a2c24c834b069a0d3c0aa81b5036e10a41e584fd08d61f8440a87ff101620240eb831f023a17341f544fd869619bc1a781b5085206ac33286110b3603cc27e887120720c443b387e1102a202c3ce82cd0c3513f61458fce87d7155489c438b86920d341a780f30c2218543098459113a203c3f9864301d63cdc7a38f4907160faa27cc0d5080e069a0b2c1651391069e074819881ab101c8ee80d4830f223c8a0885881ab103c06a40f3834e3f040eb87e081ab1a2c254834b069a0d3c06a8e8d1d1631bc7478e9108d6283c3f090c308b2075c0aa81b5036e19bc308867108520f2c40580f310110356345859b095212641a4834b069a0d3c3a38a451d623a747568ea7030e0bac27c87e1101e075c30a84af0ec61d943c980d50c7513e61a58ea7069a3ab41a48e9d069e3ac4345859b0932074425787670ec61d943ce879301aa18ec32c8615113a17c441182cf0fe5035664182690c5e14cc27082871cea07e406a84f909fa1dca0c3c3490952291474e868b0b362f4c3f5880510d2075c0ac8c210eca1b7c3c98e67030e1acc5e54bd38952291473382ed1fee39d23a3c68b06960d341a78171218611640d581b50cde1994214874706160c143f08815101621c408e81d70b9a3f3c15391168e8f1a2c43687eb100a219c2e6811d03ae0c4488b874710e12f46155919e979f1f7c50b888c979b08fc4384bcb8c762f0630b861510d12eee18c831f0f9e20e25dbc89902e221aa5d9c54f0aa22ec64438a0b10712d1604e809b16892e7e2448808973b12442c54b97891220525becb7d092612544414b7d900e124440b4b79839e05640c4463f8c2a1a3431f4b5d86320c7c3e7882a908321048a0884896ab482c3bf4b538596263e1208870928f263c4a345c790420d7440f429f84ae0a7c14e866f0b8d2b860ea869315c12d3e2a8854f168b20c450588769683282c41e43e587ca226259fc4ff23c12cd6337864a90c321848a08896965b0c7418f882c942f0d2c1a691b888fb11f450b4b1586920d34589c49107490f961a6834f07c92c1e1a4834d09260e9a438c349069a0ea44384afd86960d344ef4a45941e291440b447788ee285a3e7c2370f9d275623f89d495c70d2c1a7811b023a2b0642d8abba28222423eac7cd22821f52535c1ab1f9d296e0f1833c8f9f08d43e74a45948a2292524c8032282202a522c467113d28861a5834f2282202c16b82d90fc2205450ec68f0a32144250bc34d069e4542507ca0f08d211ac44c4a0f9022119440747cf84721f3a43ac111082d21ce1a4834d074911e623c89d48f9f282c439887507ae1f3a505c56706960d3405a83ca93ff0d2c1a6855b079527e6074924e93bf156c1e149d582ce430a4e8c3791ea9093e12b824e8a1f176c14f850f232d27260f18194931f0c4432f49478cbe2884571494184ae0ba249ac50d0bca325a488c69b2471114e2298416855b0afc1568a6a8fdb046c15d90d88f430b1c530479b96821e6c50e831116b91e6e1818b3e8f1b0c4c5a247898d42451212ac57d04a91d6e46e82b511b50026176800904491d6608e8fb922751d262ad91c08e8b02ac1c9474385722b5a3a0c5e51aa11c4e0f4924484970c2412590cb0e26418239ec4e91fbd1c1600c801300ed1bde29d844f073d0b6e2ed82da8deb17343ad46e782ae0c2c0c546618ab60d8c1e4465f97e628845168a16840f1c040fa857d019a1dc4358820704a5196e25290a88caf1644133463d8af6033c50745ff863a046c37345c7836a0bf22ddc5df05460a9412d82e88b5b13242678265232d162e3f680248b07160c8cc89c28b070b04166898e8b0304f42a1c1d5209d14961e3884722862122196cf3906ea3cd206bc0d7038d0cae27084dd09c63dc218bc2cb219109464ef82c9170d093e2ed82a08457139c39d422982c20642069c03b09de0d62068c54319b214945f4825f06460c5c19283210b1633bc1498c450b5a341c69c8cc3162a09ac659832b065a08ac11486f70e0a093c12880d301a2160c2c08f968b17150c66c8c9b18ea03342c58269051634fc2be854319b216b469c8cc30dea31122c5cc9b18ea150c66c8323036206e42d68d0703223114138817f13fd14962c58525226a3362292c58b1a0e326c63a8323036206e419385ad0a4a31122c5c58b0a8633642d6d1191a0d150e6168d390a86341a2c5ccef06460c94193832115762b041588a5a8b1300b40bf80948a870c8c19280e5225a44cc6958d3f1f1231d229fc30b167914960c8817f13f1) (ReplayFast.packedGroup 6 0x88430a81590f6e23347e886410f663fa4041802d019e03e436786c30efa02441ef8faa867f04341a7834d02e208b626980230f9e21c481d81e905ba3f3c14786672116099a110c7670f3a223c2e6851d0bea2d4c1ec889a841311ac34581d1095e1d9c3ce834d069e166c2038fc10c22185422c888f113a208c28e90f683130b2c8a54187808610bc44888a3013f131c266852b013e2284076c3dd0fb2285c1e78886813f0d241a58c9f104a147400e801706960d340a880770e8a221c1ae8f21059609144384043808603b443e804301da027c5838810826b0d2c1a785cd0b9e2b02076c09f01da04d4110842b030e06242428806831321cc403418783de08241a4834f08f204442448417031221cc852859b178208b40c3888110f22d3c28b85cd0d6908b6439887e8443007400b8075013e04d466880f284131a2434388a683471f74445809b1681062618c831b063e1f3c4388165105d061e24e849b111d057628b8626826b04d40ae87c521761f420aec6a9234a41b4403413595fa0f445cf887310ed03b604f8349069e1fec45588170222122420b859b0856225c07688a92176220a076c5cd06960d3434785170bda1e8c3a79143111a0f74075d1b90fbd027e021809f114a220c2428872813f010c09a87f5114621f40c487d9013e20e450b8887014a15540ae409f83121f6434381cb15c61f0419f834b069a0d3c50587cf110e0c441668187093e1c9439387210db21b8c38f8c5501d603b411e88a1176605740d1809f0d7e082444c817108f6116443590c30cde43ec0da84290b9a2242104c4690f6e45340c5418995c6056c0ae8bb311422bf4443855510721f3c18882cd00ce43420c3c2cd2201057634381cb15c62eec1a5834d069e057444c847b218611640aa81b50cde184421491d91121057634381cb15c62eec1a5834f093618540ac81a9203a1ddc42d85cd1575056e04e809b176104d61a4834d085604d424283a6826b008c00e8021002e22042c588790eda21c411f82410fa20f7443f411780ea03ce1a4834b193d02fe19487cf105e0b44429881d04064382021c15b026a010c235868b03a212bc3b286df0ec61c440ba80bf093209a419f834d069e057410487cf10e2061c3de883110f60c7c0b888630616185c3738df92142055c11680f3005a15f411081170d762d1411f87d0830f11ac34581d1095e1d8c3888175093209a419f8189113a1efc41b831f030e03a407683b3178221a41858df92142055c079857d0442045c35d823f01361f5a1d9c46b0d16074425787670f3a1c3436c838710b243843f691210432208a1c3c2d104ae0a3a0c3c46b0d16074425787670db20d2c1a782550276203408d818684ab0b3c411422d861640d20c4c46b0d16074425787650dbe0d241a5834d069e05c423d8417218611640748155035606d43378665031210a418588671f9e0a9c406420988d61a2c0e884af0eca1b7c1a4834d069e452c1668881113a05c423d886d206e105a0aec46b0d160744257876f0e5205746c1887082bb05641ed83290f9e057411f87c882bb11ac34581d1095e1dbc24c831f02ba1ec42ff811d047e0d2c1a787d482bb029404c834b069a08fc1e287d282b7007400b80230042162c1a4834d0751010e05f8023003a00841a48017069e010c3f08111082e124c2c54043817e0d241a78043102a044420b84931101010e0eb81350d1602fc254849906920d2c1a6834f00861b5c36c874b0ece12bc2318417022213f45078171218611641c38805036a19bc40490fb08520ecc89d880a808704d405f834b069e010c8a080cb895210fa021c043059e0aec40d404383ae1a2c1a4834f0196105c23184af0ece1e7402187ed02ba200a065c0e9022204ec08d88028087075c345849904d20cfc1a4834f0e1a032c0ad82090236173c8a3912121c204ec2f881f9019a136c10c84f7008603a40148f9b082e1b3423186ed0e021dc42578cab045a1d8c2a990fa84130d241a788030222105c0aec49310a9056e2bf859d0be1032e38681d704d20d241a5834f019604ec08d880302223a6c1b98ea48197075c3458499067e0d241a780e90052105c23184af0ec61dbc10480cb01f61b34380815b07d6057c0ae822d0f76018c358422d8b9e451c12a85f082b70cfc1a6834f02e211fc40287b91006056c1f190e084131d442318029069a0d3c7f483eb02e211fc40284fd100643ec2fa91470bfe438411684f3019a00fc10c820901f61b4c37743eb86920d2c1a7885922420de41bf8f52826b04d45be834d069e0fac0ac8157113e05c443743eb8ff6075c4558691026a118c257876f0e521d8c3fd81791156075c24c838b107e32e43e7438b863e1aec04d80a5179d05e61a5834f023a046c430413586920d3409a40bf86920d3405f8407026b0e9c441412b8d220d2c1a785f10c3603562e78860817f166c1a4834d09f2101c05f87cf01aa04ac1d3880682570d341a78311229611ac07982cd0c22185422c87f281ab0d341a78815062211ac07986110c2a116444e40bf81aa13e4203868b0b3612a41a6834f017e1164522812b10e246cc81c87670eca1dbc3ce87930e5204d440a889d062218fa09ac1350fc213f416685f0826b0c44876863f059a1fca099c34b069e20b48a088348257166c345812b03ae12bc3b3879d0a66))) (q (q (ReplayFast.packedGroup 6 0x105c7f7849110f902fe43886a106421f3c04185c5023a127420c847d004600740108349069e1c2c05f80eb90222eec3ec815902b61aea06bc085008603ac5e6811d15c1021609580750136010c09986d70db21c9406b80eb179a1a4c04240d78106035c34982cd066d035e041870b0b8a047424e841908fa008c00e802106920d3c3e7887106421a8409a80bf8942121c0f88fef082e19341688621165a05cc05f80d702be42f2099c12b008601d42e2811d01360d241a78133010605c44388135090e3fbc20b82a7121905c62e28349069e0b3462a80e9082e121c09ac0670fb104ce095804300ea171408e85cd06920d3c0758bcd0d26075462a80e9082e121c50b8887046e20e420f83368257106406540eb854e0b3435c887081c705540af8805203245241249147100501d603a80e30085026e03a80430136038e58a8844813712541a4834f0b8a21d2048c40f033101d603a8091004600740108349002e0d341d2858a812301d40218023003a008400b8b9c80eb047416385cd008601d4438869303aa110c048809b14cd035634e90ac81370b1c36c879d027609f42f8409183aa1a4c1638349069e0ccc2bc87250e4e03a43ce876b0be2166c20b8463092a121c81c881080eb010c03a84950332010c03a8495081e194203ac269008608fc03a80ef0f8a02444088fef04820b943fe8a211025024607783df07aa02444094075847e020c13480170046044c08e82c7093a0d241a7813b0dae1b6436d874b0ece1e8c872809b00ea48c430d84630b36105a03ac23f010601d45dd87d902b62c0c0aa815907c9026e0f8905880eb08fc04183290f9e00741a484cd002e0d2c1a787ff10221f1418f8477090e3fbc04d824100ea203c20b86031606204c2228f648107072c0e987c48087134c26380430b92020c45580eb025604cc06a88a5090a220a06ac04309a6131c2e48083115603ac095813308c621443fd80e3112e127406a83290f9e20fc18f82c702f21a440eb84af0ece1d8c36c874d071604ec87280ef102e275444f8241088e490c454413390a21fec071889706521f3c0118349002e0d3c20b811303c6090409940e38856038a099c8a90d1e275444f82c702661e6437a4133907e22a42a8868f0936035418f87730c32402443740d586960d3c2e680d48257020c0218851115603ac3fd82c702f2134c26385c906920d3c43886930442075440b812b13f2105a095c1d5058e05e42318489114a025c91887670db21e7409d827d025503ae041843901c703ac4524083808605c426984c70b92038c2cf83490696020a071c17101c604cc2178439026a0d2c1a683db079a1f748dc888a826b0c7c4518891026a1a1c24e81a303121e6482882c51049068e451834b1766155445088871aba1f648eb898e83130d341a7877321f618545db4133803a131c1a484cd002e0d2c2958079193d038e0b8818901c63dd43e787e7058e20f2071c18902e2134c26380430b92038c3fc883d0f9e1a340d140e3831205c426984c700861724343859f067e04cc505822d0b9a038c89e87a30f4a1fbc3a7872921fa06747e4422d89a6131c26884cd070e1fc4215822d0fe90e1e187859f0d0e0d241a5834d069e44f40ea85cb0cb2117c231841701d215e408a8429075a21e2099c6870fce44f42e685cf02650cfe3e787e70b3e1a1c1a5834d067e20e42158835023a038c3d1874f0db6450c867883323721f2219fc7cf10e209041ec883a831305c426984c7008617241a4834b087206242cf8083810632b2116c30f06920d3404b820988c60e948e74189907a228c505820882e3134c26380430b920f1c0c48439109a05c44158a0b079a211a0b8c42f1092127421c884d02e208b43438b5d070e200423581d1079a12bc42387630ee6154419f438786920d3c0838417092621120c4c0430fd20624438823f04821f2c1ee884e82e30d341a786170c2a210c0b8884a845b0d2c1a785cd0b9e21020c4c043078e0b340c4884d0a6208b20c4c043078e0b3434384d3098e172421588490eda20040c486d70db61d2c3d185250dea0cfe57e884e83130d241a78489082e10ac0748189109108b681c84652296212c4ea88008347435c39287270db21dac1108815034627544518b0b113908860118349002e0d3c0ba9095022646820d1c349069e2e5c20b842b01d222540c4c11d18a9061e16182cf078d020e26384cd0a55010e02184390106061c075c34b069a0f341ed80eb1119020e0c380830312068c1ed87c68347285c1e6881e83132754021810d03462274232818910e20f64453838903be007400b834b054e0ac442f924500ee3574104c3cd1115062691d86ab0311068e02184c7099a14ac0d182a705960ae43e78871207648ec33386ab21160f6442e41a386920d2c0d18151193d068e1a4834b2399020e0c3808307b2204c1e6809195fa2022041c1870d16010c0e8846b095e1d9c3ce808306221f3c438903b03d20b747e786670d56422c04881890a3a0f648c2885c83130f644534083830e11ac34581d1095e1d8c37d8043085e0434104808310520f344458a0b107a4094438822d070e090411f885f114e068c7024083808610bc0c3820908d6020c812809190e2090411f882707ba1f1a041c46b0d16074425787650f261b7c3b18751085e04c41348189067e) (ReplayFast.packedGroup 6 0x6a4591811d05b626fa2d7c4a1094e2e3c1ebc3d7174d160e23181b3037645f48b98584858f160c5b589ad058e2b922cec93308ca24aa2c5cb6508ca2db220ec41d1379161625084a30afe2eac5d08469146915fe2bf8a3b08ca28ca2bfc46708d62e9227ec4a1094613f457f45798af615f4697918119b515b615182a505a60992229c44f08a5154e16391e88347268c4b1830512c9025e182809682e30b440b88903054219940d145338b7a16bc1f545318afa137c31a85350b521e3c7c587010011149605780b30215142613d81370c7909362718633049a0d4a27ecaf715f113e65038469160903f607e82a489e704742bc405b80b6331a21ac435032513560b0819289a707840c944d183be2c7c0c844cd8402406c28380f6898f02cc012449f8922194224ec47f02ce41c224dc6770cd2183a0cfc509248d005e00b819e884f005c2134499802e17720b5c01702d508a600b822882c3005c0b0447d802e48ca23cc0170ba911de00b909088bf005c92b4141802e050222cc01717e9115600b8a3c888f005c8774445802e43c2085c0170215110e00b909a886b005c4cf4431802e40b2212c0171fc5107e00b861c8833005c7c24127802e049a012c01700490fae00b84d487cb124c80443e38c6612da1e5c7ad0c661b1436487850f0616a425e87a88777446c38485a0876b04741d643b388aa105a1d8c0cd0afa1baa1d6c1d520a90e9e194894687171a3c37a43878c3e47aa127c2d5049d0d3e0598660869b0b5c389434b83ba10921a4c6990d2902b600b80ac867f0c7480e40938d26024a19ec2bf21290b961808a2c852b0904173425583d612ca122c40b1bed08f6017900483c7078c85a422d892248d2110c69d0aed084e1d58405075108260ec91f683db11d41d041a3835a3f3a0c4c4071c2105e600b92331fe905c6337866714d60bf20aed079126a422a0abc5d70a25055601b807682730c3c51d4133802e1894314925681e737446eb85851c1103b61858af281d707440e781cd123d008e608832e804300846f583791e7100861b983711be5005e0118017004210dc076402387b2005a00ec3791e25005e0118171027204cc00e80f3002e05740ab834b1aba08f40aa80eb10b60f3442b40eb82f2080c075417990720f3441940eb81d605e441c40eb81d60d241a68209071105e6075802106960d3c443900d0dfa1b6438690e7112210d42ec84290fea04540ea813e82ab008400e8017087a01e40aa415d90e21f3c00e84cd042600841a48017069609143e680770f920574101860d1b7236f41b88db6804705c43ed81790042008c21e88a082f305c43ed80f310ba04cc07580210fee046c0bc887100460754450813f0862285c36b889311121d2c2e9417982e208fc3ed41718266005c00e80b702af01dc0aac0eb00420d241a58c9f0c1a056a09cc133104e04e43e383d115fa207a09cc34b1aba207c010801d0692005c09c8079193e18340ab41398696357440f8021087a0f344124133804210ec09981390486055209cc0210c1a0d241a58ca2826704cc0b887e4826701ac03387c681e704e401080170266007403c860d01e504e6099813902ab209c3fb80eb003a131c1a484cd002e0d2c03c852900d604d46ed41398266090c0108139013e40ec505902106960d3c8a0815502ba01ac0b8c0690f8504e6810834b069e450407584d3098e134426681bd13fe05540b887f10f861fbc034813882e301ac0aec0eb06920d2c0adcddb06de37720aad02101d60d2c3f287c70b8e05520abc0eb06960d346ee83b11bbd05560338ddc80470d2c1a6802282730d746ee41359bba0dc46f2411786e60dfc79040eb804210ec00e84c70692133400b834b00f203ac2948c9e81d7045c07587f515fa0f343f74023a372008a099c43b0041045e0758135022e0a9c099887105920f644124135822e0a9c0998871026a0b244124133865204ca09ac34b022e04c443882c9104e35741e6901682670084438812b8d4e07b47e74117825621c426384cd048214a400e80170262045a095c12b207604c4153802106520acc16482470f8e206c04f81bd13fe0f4480b412b8262282c3e783290592405c1e887c681d710dc01040e386fe3b4206bc6a7120102fe1889024813f176c151409b8d1612ba04cc1e905ae0cf2042c6212051020e347815c80eb07548fb40439bf6380c1b88e0a804300840218b1511010086041834b00420d341a7862300ea010a010c02100862c5443c40838042010c243842b10e621e2010c0210872027c041804307b62c543e840838086008421c834b069a46e403acb15239d008e1e683d9111100860218075004600740108349002e0d34589858a80eb026c021847d06920d3c08e80750b8a020c40781cb010a1b5c3b18099082e03a412a813a813311f4231848724622262042c04308fa026c041880f039601d408e849d0e161d2c0429143110a282c41b831f0d7605540ab88692292406442c824905760a52042d13b008611f4041809906960d341da83c51109020e02180750b8a047404d85cd093a0d2c1a6812b010a035c04180bf06321a4c16690d1027e1d6436b86d90e1603ac34f848722f6193430886210eea038c35d809907760f2c43283031011038e0ac80e2817f020c2e2811d06920d3c43880bf0dae04e409f80e9054e)) (q (ReplayFast.packedGroup 6 0xeec66d42998502102c03f8c48850311bc14c828118c20274374800f09b617ac13d85ab0c6e310a237c29905020edc04e8679011e19ac30786e91ac2003c23184a1036606ec2518181032611bc26d85eb04f6293452884650b550a661db808f053233d2140c3b7013a003c04784dd05020dd467a44dd876e11be6ab8299813a11ba140c7950da60274374827b000606040c18c4280ff027403f80310dd101fe04e800f00fe02743748d61001e13747d487350daa0d4404784630cd61284252867904020a043078417087e460481183b705320dc466e4299811e033407c826d04ea3412140c08f0cf20704151809d0dd2003c26e8fa90e6a1b5417e80c702ea060c07a8cd7019a03e41b8826d17fe09861db8cf481eb13b4047867903820a8c25081bb09460a1c2c6826120160a0421d8968818f03d400180c7019a033c13482992376337a1ddc293167d0bf604e82fd0dd10e961bf8d4286bb0274047866b0cf2103c30742fd83660704030808f01d2054c04e8463094206ec33c84a305fa24441d242fd83660704030808f02a61b4204ec09d05fa1034047854f06ba1614612435d86ba023c17e840b081a02742a7858b0af6128425281b30382054c21f85e70b421e5436383bb0b7a319c7da8c3087770d742bd84a105fa12940d981c1081a023c04e8153087e179c1dd8bf88b7b023c09b8cbf1f6a30fa2c5cd050b7a32522c2cc91026e340a2a7c2fd081619ac33984630c9206cc0e0840d011e02740a984a10376128c1d2c19312d10d760d981c105fa1034047809d02a60fe4205846d08c619cc33584a5094e35246408cf9182e04dc1d28649139e0d744e943a585fa0fe42058d710c6635b204ec09d05fa0d5423184a3094e0eac1d28243223e14b4264843b209a0e821d2c4a3094e01ec0aa843b0032153a17ec5c7074a0444207858b1a86023c67984630ce6070433584a1036606ec33c84a30b0a0a141518ca919b63f3c3268d0b05fa0a4c31b8a1b166e119c50a45c79f6e0e9227cc4f908d6119450245858a0e023c0e0867909d23edc14282a1202208e429443a58b0a0dbc1d245af9f3e1cb438080cd0b5d16f609b8c2a8b5f15f47ea84e31f3e05bc39882bb0e0d0e960e0808f0cf2118c1d2841723020a846798c791a86336c13d80cd0afa16bc2e38c0b026e03e436987950b79171e2be80cd011e33cc13d8fed19520a4c12987010f1e16f63d58d3c8b5f164c14790568b27164c018802b17e1164e63c802918150e962c58c791a16060c23181b30376065404786010b0a1284252843f2046415c2e283a50c7234f22c5c36f0b0b11b40478cf51a4a161420783fb0c0231ec6a48031019e1b942c587350daa03e413b8d0c8b1711b463d803106a6354a2c2c46d1a4a023c67a84631aae138c2c2841718f646047cf827b19ba1cb439880cd0afa1c043c2816f1faa0aec2d3458589c611b41fe8d490b0a162c7d487310f0a482431b8d0c8b1711b40178c4a8b0b023c67a82791a190db625284a70a0a0db21fac24300f5044e0198112874b12942538593148d0cbe39e8d6082771324844408f865e003c09d8201011d0cbe09d8585013a118c25284a3094e1834197902f224e4944273841707ea007c1d083a48b0b080434086730cd6133427580f68b07090c0aa457f883a303a2aacc0706e634322a7d251074113f61c08c0a89e711944f744978c1a318a20ec36f06ee302a1ebc15109421294306843e865f1284252860d0ead0c6e2d484bd1f65057e46a88cf08ca234209dc4630ce6070433586790276057c14583330c0a0a943278ff682bf04ec33c81c102be358419782a5066609a433981bb05fa19ac231864d03660654374800f0942129418d843f02a245bc1eb8381180d0f5e0c1879b06bf145c28d89f4863719cc0dd82fd0cd6118c32681b31ac20654374800f0cfa128425385e70aee0c6c50d818314810c6e6908d1d09b615bc1f1870906350cce88a82e2865f118c25284a322d209fc7fc8416863734848878cd682bf183433c81c102be09fc152867303760bf423181b30e7a06548be828b04d204ec25084a305ce04c4296856b065e0ccc319831b16ae31cc63482ed18cd0cce33981bb05fa12842518d1d19ce17a4669432f8ce606ec17e84630942128c6748d210e6e1adc66a431b89be18cc1f187810efe1b4c3c280030b52060c2be8cd682df3e7c018835e82bf02742318ff9075d04ee25084a7048208fc49c40a583aa13ca04ec46322ee02742c18463094206cc0dd84a3094e15fc8b884fd02de06540748107083a075c08e80a502761b643928fd71ffa09042c590d7172a0f5449940a5894602742bf8463036606ec0ca8107083a160c27e866b054e0afc480858a813b118c25081b3037602745a380a5032e1612052c1bb20150276250858315f2129c5c780a5125a057c25284a11732160c57c80a5125a02745d485cd09462e8430c831b094e2e3c24b85550b5e09045b3830103b20b0434986630665029625084a3174218642538b8f094a2e640e08679048608dc11f8ba7158e2d9c54a854f014a0c0434b82bd0e1e0cc459187210df61c4411790cd1f89027625084a7171e02740afcac704720f5a04ec4a1094e2e3c04e84a31742057c18d858315f212945cc84970aaa16bc1208b67152a0c040ec82bd065e32dc39382010406) (ReplayFast.packedGroup 6 0x184e859843e8c1310141d5460383be0642196d22b065917fe81f80fa8be33d9c3958dff06e2381a071cec90be2038c6e245f186e20dcc6e345cb8be2172c6f945f18b960ddc7a045cb86ea0e046f6447988f2183a010c0210b963cd22f6c5b90bd31a6c32545dd885a41e22ebc3cd123517560db8195835e06522e9c66f0cca183a097c12f0095172e7a0837f1bd9027623c809c8b9316ec17345c787b62bb22dec143029a012a2d7c04d22b1169e80091108b43109c2bc459382d611722c7c3d90b1d164601686d30d8e3f322c7c3cd1655128e06684a28b1b1c74362458b85a60b6a2c2c8f911f9115e20284568a8b033c0bf84a3805a455c00042dba1160b6c281852a88af128c00c8d290a8a030c22b80d90b0a49441d58ca1074116162a282430b0a128c2a280c308ae0364191832509ce006c29484cb04ce415c2e18587881a0a3a2c2c5bf20ad160e1e783cd17c115fe1e78a3e88af06e4273857f08ae19bc281832f077515fe2b9919c88af06e422b86650aea0cbc29644578372128c00c8d2900fe115c1d585798a760e8222bc1b900fe115c1d5454580f605442a2455584820b8a2a2c4a300a200dc273851f0a56140c3d791270036102c206855504ce15122aac4a309ce147c295850324a205b42b98575003234a47e183a10755153e086828e8a8b0a3c7fc451f887601ea27fcf77066d13f627c8bc307a2255227cc3db127d05b60b6807a89bb137c3198b5507c5129e30f817282670c8c099807e894b00b428f914c894700dc03c858302db10ec296416982da05a401244a189ce118401b840088df23841e883db153911b609280e6886b11140624425835e425a20ec3250246012a20dc0bb1bed1006258924087af0f5c1ec83cf11ca12c454e43d7955e239c1e684b1153d05c612b81708777139c29540ad815a08ca02cc05900aa012a1dbc2751fa90e962ed916c80b73dfc52f83c7056a2982007c00f00b50db60078992833f003c0cf435d801e10d20bcc00f02f10cbe0078544829f003c0a742fd801e195a15fc00f19190a66007858e8503003c2c34271801e46ba135c00f20a5098e007873884c3003c657423d801e34da0e3c00f1fe9070600785908377003c86a40d9801e3e62063c00f0c110276007842480ff003c341404b838e003e04e807f001e012c25380d9201e0dbc63d408f8ade3e9a007c07f0062012c06384a50946129c1b7837b22ca003c1eb808f19ea355c2718f9f0b5e1cd43988cdd0daa1e148b48d49019e15ec07c85a70bce1b9207acb9312620f545d4407f81ea01fa0d9c243124d03de1d48b9080ff331469e8535011e350c03f877b1f66342a03fccc51a7a14d40478d4309be07dc624804b076e349407b85791f161dc411184f109fe089c8448ca8809701fc02584050366003c1bd84fc836701fc025840508da06cc20e8d24836711b403f804b080a0df42bf41938596287a080c2410a5903de1a083431a4903d603f84050095031e063807f0096040407a8401230233a207ac10101ea031c13480f719d2337c66b84b509da2fec0c9800f06fe3fe466d419381ea0cbc0638c690052033c1a382691ff207fc66d801106da30f466e817f008a06cc65e40f7820203d419782690ce606ec0c982ff01ee415c2748ff903fe164c008801506da106c6ab8c951ae2318466a8c2b1a860d0c02280cf02fe06ce1df86bf047903de33981bb05fe064c080826903663fe4374802d02fe03dc07a8269096a3fe466a8d430146362a0d9c10101ea06cc25a8c60836719cc0dd82ff020209a47fc80f7801e03dc1d28c2a81ef09a427680f68327040469084ed04d219cc0dd82ff01ed04060c986e904fa310c25184a501ea0cbc0d9916903261ba413e8d110af60d1c00784db020209a466081f703821dc43968ff91a1635a468e41c18a6a34720d9c0c719ae09f4634419384d213a40ff801106da415c7fc819304fa1554685419384d213a407a81ff00220db482b832f1ff22fc463c837318f503d607a8269011e3414676827d18da3edc374417b82f607fa07bd1030835031e07a80c704e609c40478c9503263582063c0f704ea031a0c9c73d1a0903de07a8ced18e61cf437440f581ee3f9c07a826d04d631ca07ac26901ea13a40ff801501ee19cc0dd82ff08363f9c66b827718d103de13480f501ee09ec13c8fb718e505ee008821081ef03d41348fb7192a09dc69040f58dd209dc13d80c7811e348204ec07f0812012a047c07f080e012a03fc08f06ba1b9403f408f80fe04c4250809d0cf2023c33580c70c1e05ea063c07f018e03d404e80f70526102c047867903820804151800f01b204dc25284a70326302c5fd82870b1a098c00d837106ce303a0c9c07f02621284252843f09da00d42df81fe81eb023c33c81c1013a03dc10082a3018e036403f84630cd606cc0dd8fcf032a03d415f91be81eb118c0d981bb032a023c33c81c1013a03dc10082a300fe04c425084a5094610fc2df85b709f22b6a063c08f018e33cc04e800f06fe2ffc1b88260818f01fc098809d011e19ac25084a50cf203d203fc2fd013a023c0e0866b094212940d9867900fe35840638c0b02a603d62058bda818f027414080f7001e023c03f8d610dd20a640c08463037606cc0c9840b19e6085c33c81c104020a8c01680c70d9a1bb41db80f51a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x40542dd86670cee19ac37787d30d76416a0abc7eb16860c2c5c5412f9a1201ec0608243096a00d415380610c1a182c2fe812f09de3fe43a983f90a2609fc16a904d192630cc1ac8b2720da476c0ab867105f616643e983d3076904be2fe860d1a1201ec11b80c30182090c25a8035054e018409782e120be10b492c904d245a324c20c870701b21fa417b862b037615a48de85af1f96118c21b8b11065a32b43dd8349071212bc8d687670f421b6413e908115d104be684807b0186030412182891926036409783b3086e15e21d9d04d096a14ec1cf8bbd076515e61e28b90825f01ec0618c9301b248b4826823705aa43fc2fe8d090c1a07f413f80c1096a0ea429d81570da219c422c82fb025e1662227cb8d172626e48b18b6088870ebc1d4844f0af10dae5a68b6d060628ea0cfc19f06d50ed65b887df0afe0eb41da811b0886452c59942f78c160bdc31e458396e215fc1888583178e0f645e143d38f36286c1e9857f0fde2dc23f8c78d0f36146450f436d96ce063e5a38305175505060a08576831b00cc0c7818d06d91fbe1888b508e931d242bb413982722b94501831115fd04e609c8b6d0626288a09cc30d02711fb624283ae8fd7287c515419f9fe2067a3e3c1b50f8d1bbe33385e50ddd1fa62ed82a505aa447482f40e18982412206ec0dd01c10aa64ba82a912ed183e33d866d0c1d1f360b387e88cc31f3433047e988fe134a156c2c305591f9e57c83d915f51f969028a970a2e2a62320c539073d0aae16182bd0556265a29cc5390c811f8654b83d915291f7e8e589cb079a27623eec0ef027914ee29c853b0c791f6e29a85a6802f005c24d47a1827a075c82546a58dea12820c3c1870d4a1e8416691988f431e84546424b84962b0a3e7c48923b91f3628e87cd170d19863e68a8a8c470b2415889a08bc7198437e45a18bc6422218bc639030a4922128c25112fe1f3c5454251862e094223bc4c9098614a21f7d04d13ae11da097d1db085a0fbc0b9812e8a27468c289862282af18f40ab84b10b411f6631a90b083db07b41d747d792f629bc1598a848aff29042bf8a4e8f671ecc53647d5836206421afc35f14aa14744f947d388b20f223e8cc93087e179480a47cf859a2ad23e6c51b0a2e2a323e5ca370a3228e23e4c64308ed1f1e0d68190823f12a408f41338d4604ca047c4d9011d15b6091856c8f7f09cc29840a3805e028a06dc03901b519e634786788943128422b44cd8402133232cc9190cb22d9a3b0c76115291ef6167892283db07b41d4452f88de14bc2ebccbb07b6175a368c6d107510e861d483a108f711ec1d7452f96760b2c29747b39f7e1eca383d0150e0d1eee3dd87bd061e0c4450346b58d6a1efa340c6810a551f161cc839b09921f0e00c82108f830b2c16489cc8d6b1ad416482cf17051efe5448ab1059a25f23decaed0626289a3ddca53170a0c3458646918d222e2a3dcc64305451ede78b8f1f06e6378a070c0e100951dd63ba8a1a8f6726b415889988f631a8c30747ad94560ae45084775a3861dd23c6c7ad0f191bf637e89b68cc319844c147ad94f20c441818a808f1b27dc4f489ea81db03b456e42e585ca1e323d1c47d20511dd659e8a2306162db22f0c5e100fd1db623e80c68c9f1a74327476b8c3a18d4792476982362bc23b2c1cf066d1d6615e82cb078d1d5e338864e85ef0bdc15f474783c20312084c1091be6085475c41098436085c6da40ff821203fc012441d883a0224223470986461c223a2c43f0bca3d6a3a1c407075d1ce62ab85590a66126a266c25f09991cde2bb8d9919911cae33286710aed1c4e36f82e68e1f084400c85a08e1301e40b485bc82c3065c0cc803302c1022e0da808b08311c1e1928419004a012c07082a48dfb2a3c15b8b2088871bf4383426183c23f4c8f89077018a0984221470793360ed459746fd82360eb2375c97d15120acc538412f81b204ba0c3c1870dd60af416289b48dd71bac1e346f5806e35ea377d06d087d1bae16782cb131911b612c846c80b73dfc02d42b593ea279c15a89ea8dd319b433f85768dcb1b941c0837d1e311b9e33391528dcb376c1bd8de48dbf0a8c4a082a48db725ec55082cd15091b461d08451075d1826044816b07410d6630483588a1300a428446bb88a20e6a2f7c7990bdd1ae619283eb0c8607048cb46b795f20e2457246b5a44a26c2352c97312ee0b044c0405b80b60f1c16587428d4329dc54782b515711a7e0d189708543190c150469580ce23a214cc28105311a0e0d881bf02a51a0681790e88cfb1a3c2fa46798d221a1c5f046739baa3bd41b98ef08887029c221411f823e11ac2328a4a8c4b18946f3466b8cde19aa2d9c46b0b6519ae29e864281cb039420b43a58d4e0e9202cc0590419196e32d8d9706fe39421b3c00f06cd098e34d82628cc722bc15988da8cc30acc53b465b9c92392c1bc8d948bc3196c2f083ea8cb30f545b0465783ae22ca14cc299082d19360cf83688c93192474f8daf06e63aa2324c64906fe0dc46d546499b520de474c46438bc6177c1f546418a7601fa31fc6a5096518f62fe860b00fd16562ca862c8c7718ec6f6836f1bd518ee1bb837d1e6918a652183cd14a518961be8f1a8c47107c2f6461d9bb23c1c1b98f088c37364471983731c6918666ec837d1e0d185e6df837d1d81) (q (ReplayFast.packedGroup 6 0x1dc2156c785055916be2d78a5114b2119452644bf8c3606140c18e1882c7004c25f410f82c64742081c10f020600922d7c5af08d6119c5ee461d8cd23f3a30dce7b1e16060471845df8996177c8cb426f8cce09ba30cc1db230509b61368ed88c2f0b2c15c89048b4f47b446389170606235220dc41b1c8d055602881548a6f14dc2d343c58ca63e441e245838b060b8a304c1b707921822057c0af0791047e1ec811e8c27184c47f83db1611184e1ee83d911f90d9e63e83668c1703441b7837d181917f679e8f4506e637da1d3c3a706f60df470845ed8daa000a2d7c5af17c5178655c8ab108d627d22e3c01303fd160e32180fc878b0f141e180b3241d15c624a81988a5f06dc0d781908a4b10dc29643a79c020e047b042e5879224e2076c0ed0cbe0e9c17244cda3622bba076c3a701da197a263c3db07b2239a253c493090f041c0cc445f8aa21dda057c0af098d10665728a23060e2cf21eac0e7086903f607e82e287830c3c05243b58d1e15c433e43b382fe395217fc0b5048d02b6056824685f7437c55b42b582a20aae80980c285532b145408203162d09be33786770cf617820f6cb67244228d20cfc7c116ea0b3c1e04059841e1334310820104be083c1068059099a006400d84a68137085c10d8dba8117026c21d808a825315cc099409b8116026c083808b09a2026e094809b04821a743728c9f1b32050402e805a82af422c02d4135833e006400d83b2813704a4045809b08661aa40f6409b82ae026c12182aa813709041378157025204d404582430dce0ebc1d4908b08c60e0c90b8519056a1a8404d82fb0ec61dbc1c687510e5241d46c18a8682af04a4045826f0212090439586e72116016c154815685f7485c28c82b50d42026c3b7872907aa360c542426f82521b92136c26d04f609bc737426d9d2e09b477442db806200ac6d342a985fe0bec1428b1e8253022c21c812883270414268415782ae064c15c87ad224a2c82094c4e9048215cc04582430a560b6c2828129124e0f2429284248253141489392510aea15cc12183af217211ec20484250d060f2411e862d05d614bc154411788c61ada045c08b086e04a408b808b0d5209043cb90b303db1cac6cc86e904e2327a09ac6a90752366437386e90bda14e400c81ec822f04a4372401d803a045c09a4129825210dc04541c18b061062094c08b04820704094842b15322a0c4bc9163152507060e08241030e04a404592510ad641f42748fad1f6e14ac009850508be3b2c1ce83b50c4a18ec3db862300d20c5a22fc487027218ea0e0c08b20fa022c12086a9025213a429592110a0a449c92881c1047a117c91a86250c3618ec3db86390b5b061451d445f88e6121c31682eb0553189430d861720061acc6ed41298fda022a08ac5c711e9022e08a808b05521a8c04f812921661d2464f42a98b5a117c12082a88b5b022c372445f822a022c14cc6a30e7215da092cf2d1e6618dc79540978cc62372045c1150a46148435185730bf204cc11c8097064a027c35c81250b5a14e40de81fb0115025e12080970552070408a8241012e0aa42b985f90c02148c29086a30ad601fc2138fdd1f5a005422f83f70531117e31286170c32187429a860b0c25107e31483db0f75025e12081150c02148c290841f012e03440e0857906fa0db66018c270c6a308a0e0d12301a1025e08a85730482025c0e087b2812f04542b982430bf204cc29085230c02107c120845f23b6189430c836d07b6025a22fc1150ae617e409985210a46180420f824103821dd430c409b83b6026a14cc42d0532431a0e0c6a30bf20ebc1d485390812070422f43b59c660ed42fe4097923224cc4878639012d18a646291e31191188e6ed8d911fb2377a30ecd911c66388c01584988bfb38f48af8e36822b09042fe8114803b3c6400e8dda8c2739f478a8f891e39182e017912889f300bc24cc5352251045637282430ae6494489384e9087e12641f58505048208e421f8115124e0abc39f83c32216021c1cf41158c3a186c312843f01be0ebc23d90b90c16101c204849321b635143b58b11022a24dc31484f902b205fc4ee8955159631ac581460b875e0e841fb82ae8bfb184c3cb45ed8e56327c6cc864c82831a740a041c183820a041474387a0520e1c91e45e384e609f473645c187e233fa2d8c1cd117916be2348bd689e711ac27945ab84723e422d2c5b10b820faa2ccc4872469107e20f90288b07160c16487bc8b0722cc16588c087831f044d741a382ae0b3c0d142ab952a0f6c46f42a985560aa4886405780ae0f020d1c1a30d3e26dc18189aa82af287c0ab45798dfa188c2f142a38d52421a02ec05d054515a624386508acf07a43558fce8a331d6c4744513a1a624e2257c3c9016642121b2c23d07d50a8e85983651996143415140b58ace02d41194419915e23a416688dc87a7465c80843b5805600c46d243b382e6003a156c5ab09721692154c2ad05510aae15583b3131a0ac44c543b385920adc56b434988d2252a17bc0dd04c9030e061832505ce10dc68480c3038619fc19282e700f60f2412182e10cea17b40d88c9b03720644153842d064a01842c183b4825f1e343cd87f10a32055a06cd1f7066e45845ef40c380f604bc17481fd05d209fc1738d090186030401a904d1926275c3e8841901b2) (ReplayFast.packedGroup 6 0x16ce27185a882d705ac750408d810200b4066817f077e023229fc5351f623e9a1f3c5b323c9096e12d85de86d73fe4274905706e507b62c381ed060614fa180c3e706d6171418045b9809610e449741ed86020f9c1b585b903d9196634982cb20e507b62cc81ec8be3060c1c445b987b22d2412183db121d14fe18083e706d614fc2cc91fa8b0f161c465824316920f9c1b583d9217e28d22c3ca2303b20c041f3836b0b0e050428a8a7b0b722d2c34982cb066e1c943788069043d16e62dc87a28b0f0f745a4454f80d6075434b851b1eee17c220cc43714690c0620c854f14320c04501454f86060c3456f453f848624641f3836b14462cf41838ae50b320f6c0f643e787ce471451143e7862214fa07ac0f50cb20b2c3b042ad9f3e09ec156873080a3014401b807686e714b4817808a86e3115491f43178ae602ba039c0731c5d01e6028807680e701cc18b8dd71ff23bcc82b8f03006a01dc02983711ded01de03b804b00f10c5e03986b901760dfc78184e91e0a3af401391110d920dfc781878309c23e9c2b5831680e701cc6eb83e706fa161c779431786e614a42828ef680e71abc7748f051c5e01cc05b86bb1e0615bc18b84091dfd01ce35d8f03006a153c039805306ea3bda2a7c3e70a9d1aee35786b788aa44ba357c28f07cf0f9c6eb86b70d763c0c7fc8ef306e61aba35dc6b707ce375c1bf86b99ff23bca35bc3e71bae0a2435b8ef31cf23ba47178f0504d2034c24f918f02fe10141fc8eff1dfa18e42a2806913ed1ade1f38dd706fe0dcc78186af9dee1aae274850522b50f9e78286a51e06136477483e71de63af4717802f012a1cbc6b443e78d4a3c0c7748ff9051239e471783e71d7912866aa84a08d4b1154841409581021b2c361877d194a025418584228d431a84189831114c11a864f2830f13d51a7e33386ab01f912563be8fba8123125404892368bc7178c76f8e868d0719ec52d92370b6e061a33dc4952469191e3338b348c8b06e43ea43658c8e191414083648ae315c491b828d1f6d19ae121902f0cc701ec045465b80ce237a32bc4e7089900ae0158fa88c93401485784228bff115426b45f38afa03342ff45f185920cda2d0c11d1b350846821821088ab090c22a875f085a14b22cbc23f0f2d11de19083250f2d115612184550a5a00d490e8401086e2e4222ac24308ee012c82684550d4a0e82284c53504491356025823f0185115606083c904864872223c04b04861f7c5b882b30b1e012c12187df0566195c8fa44458cd21d5a13ac2751fc110d60a880c2883b005400d807687e30b7403d43d5886e10e417343cd95160e245574333a2c62a8a196c3d9145108a651b83d91469079e0f09077032106f61e68bb482d705fc726415d853a168484641498b2e2b5209dc6210bd104d629a80dc821705ac7f840f78a2e17ca04dc6010a5901c604d8e0b042a3aea037c4df0a11012e07b806f03ce012c0838071045103de02582430872283483b90eb1721039619580e51ec2137c7af40e589b2136c7b140dd89be3132054c5b7093d029e0538dd306f6373a053c38106fa3bba025c0dd009606f405380a90216030481840c58a8a3c9a025c0dd086a08fc12180c500e201bc3848143087210bc025823703fa03940ae910502761f4c20e80f681cb090c21d852d0286052421c842f01ba012c07284070b8a0ebc3f28b190eea3c32072c269048614b406e804b03ce04c414780e507e2118c1ea90b908f61abc199854d088a04d41ec879a826b345c09a832c888b04bc8128660866714b4199812f1d7e3de47878f0709f238c221ac0c500e201bc384843b085e037402581e7048608dc11f925920be13042628c97086a0c9417b8dac886b14b402d91cc818b079c06240e581ca0a3a1eac52d0fca2c64199cf191e623c9c74180cf02dd03760a8814b0096079c21c814501ba09fc0fd824320ee3f6c21a8b9101ce0fdc1d742fb9c4e038e72d87bf1c59037611f80dd05f6090c21d852d009602dc01080e305d603b217dc333064a079c0a2842f07a9037612181e708720bec06e43d5a0ee0d9a17dc04b2171038e32d8649005a038c32d87db0be10a8612180dd9fb62e42025c04b07aa079c06e806f00e2041c20284d481bb041c0a984051275012e06986630872102c1ea835520be0434038828f046e0304116823f0486165c03781e7080a10bc21d81430e120a841ac841d08aa012c06e844505f633f408f92188097090c2cb844700960e442228b5f097e15fa22ac2430f1a11541c8802501ba111417d8d16883b096420e4455848602dc8b283d721ba2f12150c1431942115209dcdad02760a82331c1e707aa47c40a9c40d02a50f560a583d48cbf2ce432bc3cf16510f567fc81e7028a05441fc9077007609fc1ea43cb89be0f2a2cbc4e70cbd11161918d13025e35ca025c0d300e2079c2228447009602241d543f18b2e0fc217dc5af0a3a0bec32b835e87e345a40f383f10f4e111a32fd22f094118a61a586288ca70d2c32981d3123d195e234846b154d16c60e585b0831b063480f4653869618a44d845b38b662dfa326cecd0102393231ec7bf1b8518a60ed86568c4b30444b2462388d624ca2cec59d125917068f98b1a810f021c3e9447f88fe1702103c275040d10760f3841c876309d41d8454da432485a2a5c54b0a9a))) (q (q (ReplayFast.packedGroup 6 0x9a41c08dd51bea37242be85f30b523e3c00240bd81ce017c1f8818504fe09a405e8f011e9e383c066802901f61b34380827505da3b4a05ec05f07e209fc05e8dd31be61efc6e340bd830a00a426f810b01ce017c13f828b04d202f42f986330c6a031c2028f38817b00a426f8eef1dce18d405e83f91df5042e073805f07e2061413f810b1f3e1cd436a8755028a0df46e9414584fe061408580e71f3e1cd436a875507e205141bf8dd4828b05140c2810b1f3e1cbc3be87310f0a09a418d414580be0d441f892008217017c145835107e20e9a073c10b01ce0a241f8805f06f60df46c6410b80be061408584050111042e10983a307e20a241c08a7481cf0a2c0738e4f00be0fc413f80a701ce38fc144816b01ce38fc134853081cf017c1f8818502fe4802063cf4d1ede18d47b640898112060c0c08e4281130ecc7a6405f8d56022401d84e907e20a2c24f80e7036a06dc063860d24a2449c817843100be101430483aa818f06e40db81b5007613a432b852d0a52487402f80c702d2042a073c4e904fe039c0a285c3086e1aa486084b307aa06b4340414581ce02241f8818504fe0a2c13485c30ad605140a78df106ee3cfa0a7c14f030216443c081fb07c637d41bb8f4283f701cc20d84a2829f391c72283f909ba39020a2c5c30486476c145849f028a0904383414584fe0be2073c405011313a41f8827f0112170c3069251224e14ac07391e70d520ebc3058475047a0be431640e789d209fc2e1860d205e039c21f87410529039e1d7814509d2170c144827f07e202243069127086249441fb80e70c16053c87a83a103f602ba298c5311c4908ce119824688a3137c2718f3a8113114404483a888a306dc27484510996133c36883c90ab6484a228c4e903720ebc1d48451036e1f4c6648443018e1b44264852a87e310d411f83f0897b060c0bf8e56863718d426f831a81bb186c25e80dc8a6f05fc01680cd0afa0bb47f280fa807b3b1c01e83be884715f437941c58f1a01a42d3418585120ad42118db11c3e009c74a827f1cee0a2c1b882690c3239a417685ad030a3acc1d18eaf017614da0c2c637030a07142c683148b5b387c74a8371080a3acc32881990c6e16b230cc289056a108c6d8837d1d41176690183810e1113d62748f8688470a2c144837104d213d431a86190846176430dc4df0b5241046b445d985121762211c28908461766145837109ea09fc70b87bf1c29108e2ec84050c320a2c144837109ea18d426f82690b521e543c886c70efa108c30d8001030a399a30dc0b70176420c30d45d985120a2c1b884f504fe09a42ec461b85120a2c1b884f504fe368c3df8da08c330a2c144837109ea18d426f827f097a15f42bd8e171ce6151c3c087331ad20fe473845d99ce214c4732458f9f161c042be800889eb0a242c7803509ea3a2403b80530a7f0dbc74544f58b1e00d4144828b06e209fc737857d03f2137c2508e930b623a2c1a184f50ade14fc73145b180a601da2c7c2891c36369c05d82890b1e3a2470d8e631b4e0a2c1b8802709be101485886331d21163e144837d1b4d12fe37d870b034908be2a8822e89170fe47294483819a15f48bc444784fe1ed21d2c2a70d050e7e32984a90c5107460e885b0870f115403d41dd83ba12a4588804b0c31098634e838680af141402b40c184c2030402e8f810ce235d20f1c48303c50aae2458650810f0e7c0438398839b072c0e681cf116506f60de8f2106ee37920dec375070237720a4c6a1151e29a418689f6824f12fc30d8e3902fe3a0206cc4050f1501760de804b0556017461c90b280bb090c11f8b7100961f7c02e82c903aa0aac0de845500c2049c8e683a50cbe046c8498243066e036434285d902910e961648fc70b1e1c9436c8ce4824f012c684405d80960aac11f81bd00ba111c684804b209a115412180b707ae473433b8669006e2b540938f5a80bb012c15581bd2166017412180b7046e489c1eb43458b7e0e920dec243047e2dc4121804b0fbe06f416483450caa0f3c54e465584862aba1a2c24307b20d120dec243037a012c3ef8061047e2dc40ea90810db21c947e380610486012c3ef81bd047e2dc40ea90810db21c9403a80610486012c3ef81bd047e2dc40ea90810db21c9436b874b023a2efc32a8fc8837b45ac1ec81bc8e1336bc1bd8da88e0f169c1ed8a1a8d5f1abc34b868d175d1abe5b4868916d91136319864886f313a422643718d5e1c1c27383790e120dc43834709a45e3aaa383c7531b6600dc75a875100ed0de61bc86af8e123a8a1bcce6b1d6e0de43838db30486090471080bb2006237c1758ff923b6127c3c68e9686f31c1c6d983791d0e085472f85ab06ee3aaa1bcce6b06f23ad43838db31c423adc357837d1d450de63838db30432397c2d583791d551d4e1c08eb48ea3014c1ba8eaa86e30dc41bb8db28e93012c8b346af86e236cc80186af05da3a5a384c37d06f636cc1b88eb48e0f00d403b80531d560dc41ba8eb486e31284751803506e20dbc75544a188aa128237ec931116a24648b189288ddf3a0c0168e3a8d77121421f45858b0a0f441ed8b008d734214045434988d60d2224bc25f04020c9419086b7081a125c0454125824a3c4478586331e1d1abe7fc8c5b04fe01ca33cd1b7048219e22efc031225603ea094c5f90251) (ReplayFast.packedGroup 6 0x80433a867f0cda0c847fc91db16b2029c05080770036023402586e90159023604b806f00f611dc1218cfd011a33aa050c09700de016c0df81b102a611dc0508cfc814f025c03791128143025c12f832306422ff467582190f19025e022805a80e7150c62a406f80e601bc066805b04be06fc0d883250642028462b8c231a02054c05d8215012d01be053806f019b128402d406f838619fc06683c90a0a3e3402d8675064606c40dc83210076028427a921b1f5a08ac1d181970c9e179c2df8707081a0fe468f8c0319d631c40378d0e819b249c02d89390cea03341d180d108163ef2068c05b124e03341d1832308ae097c0d881b90642028423781970e0e300c10a8cea819b249c02d835709ce0d62063c1cd144a1892053c05b0cda06c465a408d86460c84097405b80b6029c0688fe7225a0dec6678c511a2e35fc6448ce3005e487a02dc05b185a19b433a864b04be0c8c1928327188230ec62b8c5d186e18d417682a880b7029c068866d0cea192c12f8323064a0c8406380cd1afe346c046860f1a02085c23b805b0f1a041432240cd86f6333c64e8d851a2e3ecc31a877b026a3e2c6448cb32266338a063c0d1014e0cac33686750c960d0412f81f5018e033406e8c1d17ee309c1b684f70a6a04d47d78bef0af60ff460940dd805e0c8c190837f199e361468b86350c9205d40e240cd9afe0dfc61140c7865602dc06380cd06fe35fa066c02f06fe333c6c287d91a2d031e0178bf718460db427090b0814f028412f8201064e0c84039824701160e1c21d807304be08040508321064e091c045841d0e0a070c33f85ff079206c40dc84970322415c1918325224e4944133828f064a0c841d08b1906460c841808cea81430c9419080050c1a0b8a046c321086901ce22a8fd280c7141c1e9405f8d2e1d92022c0051ff1002e034806b1169001600280a709ea018c02280dd00160a240b5404581ba002c05380450236017a022c0a7000a13d40508045068603740058185005201cc06681f904d219347fd405f8d563d62005c08d030a03cc3ca873302363e7c0398063030a023407987950d8e09a405384e9018e15ac00580a100be3892079c26900e6018c04684df0845039618e85cf0771002e31a84df0afa0bb429a82750b1e1c0c3c786cb0b4614242f3800b0a4e13c41d840c7811a018c039826901ca14d42c780c681cb09a40c280730142023426f80630c6a029c2be8029023603942d984830f1e04c438083b70522183408082e681cb09a40c2807300c6023426f80f31c4902f6121804b12fd029e05e8269030a01cc050806302360a2c07280a707023d7a053c0fb02fe029a07dce5906fe393205ec063011a18d4145811b01ca0284039818504d203ec05e837d1c9503ee031808d0516046c07280730142061413480f306fe1efc71240f38c6a02f2063c77b0a81023605080050516031c04680d31ee20dfc7b1408d830a018c14580c71cba0284039800509ea1aac7b18f6b0682011476b80bb0119031e0638063030a0284014807305160374727921f1d9d031e145840500c60614050802900e6033413484bd01f61b3c3618f731cae18e407940638516018c08d8f3d0142031c1bf8f50818f0a2c031811b07e21aac2fe406387e2046c31d8269030a01cc050810b023611440a2806306b6031a031c57d005203346b4861b02de177c39687310c621c043c283b704ea443c1a0837f00c644841df82f4828b046c050837d1e75046e00280d2821700141f8810b01a64802085c00509ea38fc06ec37d0141031e05080050702034c79a86ab1e71029e06685de81430fc400280d3014e37ac06e828b1bee0614018826900e615f4126834108a2300460280cd03f20a9c6e085351f3e05bc2ef872d0e621cbc0e58f8b0e021dc43c2877d076e09d42d4910f02360bc41778631018e062c1df8fa7044602842a5833e818f174437086dd0e1a1dcc27d8296814f0fc41458185000a01cc06e810b04d2034c70080cd018e029c085c0d304d215f431a863d226e16ca06ec3f11b920a2c1f88e13030a01cc6fa82690a6e3672063c4e10bbd02f6016817f0be5029e0bf8d9e80e70fc413f80a7051637340638073000a061413480d3017a373a053c0a7000a09fc069837d06ee1aac77540c784fe029c1f8800509ea1aac33940bd8c6a03746c740a7851609fc1f880bd04d201cc06380a707f2042c7738ee51dc615bc26e410b851609fc0c283f1017a01cc06380a707f2042c77c8f891c55042e13f828b00e606141f880bd018e18d40c180f3851619440028289033228ea063cf010702375205ec27f017a031c2028ef081cf474c11040c784fe0a2c03980bd080a0fdc77681851dc23e2471440bd84fe0fc41a880a680bf05fc7b9400587e20a2c073800500be367c14583f11c2637dc0c2827f00e600b437c8dca80bf0614014838100be00141458f711ea209fc03980e705f61be476a4005828a001405e810b00be0fc40c2827f018e37ac6e786350ade12dc3bd870104ea0bb43c340c7800a0fc420280c70c6618d46f840c7800a02f41fc84db07e209fc145826901e616a424a8790800b0fc400280c7028a37d431b84051c1905161c080bc818f042c07383f1030a09fc1348f3b1bfe3bc401480cd01f61b34380827505da3b32002c0bd09b6039c1f8818504fe)) (q (ReplayFast.packedGroup 6 0xe2c21082a72391017e15f89ad043e270412f9211012201d402f87250f3a270c1ec838b137e10ac4dd425f843e270421b825e857f087c4e0823f07ba22d210fc241057e0b3421b821e859b26fc12183db1169087e4d69211048622d40ec89c3008e1c9437889790a2a002c10f4201840202d215fc243116a0f6c4df83d124b626e2158c90707b224220e9c1d903a626ca140c33520c60a02155c4550a3d0176258805c84bb15742ac855b0f8646a20c8d085241e15da0aac92f13be249a01bcf910a160f22001c2b5006e147c01b90ab006e01ec0018191006e0554202840b0ca2115c49c86e7211613f4092817382e615320c8c03700063fbc03d8567127100de00181910856459421b8fef0096101422b803720b6199c12e8f0d06ea3c2212ec3ef0f2d0646001805c82e70f6c1144003806e13bc00180fb03fe10042da8458800700dc27780d3008a01e42068359231e000c1c8838f071a1f240b98437087243043cb4173881a00dc25084ef008a03ec03b81ff0802006c027804d051e19dc22c849b1eb609740b981908553017449c4297881a033214ac4e90e7501e601a80788523066453a807484f307740758a2684ef09e413b837085171a1c7ca428989ce40ba005c00b0cb625e2140c6930d1a2f9213fd25311b109d637e83d1089d09c62e6808c84d724a41ed8b9884bf0f644df4255805a00a46c942298a32185c114423d939e2ddc5e49163177108ee23083c2846300147d6422991d2248c158890a82db11540b6421d87c23e9a0ddc4450441000e2508ff901f608b40018f2f06ea3c8a001d18f080a3fe41348203024e000c71c8f291d8616443c0808e8007049c7fc8269000602dc121821d045206ec7624229824e3fe41af85bf024a15bc52b41bb8dde38ec0dd8f0c843b3fe4134820309b2137c79886ef1c763c34762840318ca1be42a28edc8007049c101807b0262000c36786c30efa087426c86ef1c764014762421d843a18e47bc8fa71d7d087646a83dd096d080e70c82291d06080c6d2821d1cfa03ec1ba8e7e8453080c6d2821d094239f2101ce85043a39f405d80271ff239841018e7b0a6a1f6c36482ed0f0639b47d9828706e1087610e837d1b4908761bd8e830bfe0dbc73f42098462489a101ce191f6a39820d2c2030f3e197414b40d981b224e20d0c6990d161a42041c24309ce198a03fc5c10dd501d603a828113da01fc51885cd0486232c041808d1445020e1208075850227b451b807f146201d44658a1d04e2259a03aca3701060a0403f8a310b9a179c4f687cb0cfa1e94394828b0106082403a82891195020e140826b04be10e451a407f80fe28d41ed82290486232a03fc281034a288c34980831426179409685e70866259c0ea82cd066e1c9439086d90de21c4411d82430d52232c03390cf07a20684517855b00fe18444f6851d043a08043a086df049228642c382f2847710cc1408a370a2e06945118967059a020c50985e5025a179c4f6852d00d6153c10090b30dbe030c2c38df2834b09d4215823c8107020c4b3804b04aa232a041c2810b9e0aec13f8a370a2e020c33e88cb0f4a1ca403a8a2304760a0415d827f146e173c28b867d0f321c2c37d81a513d909fe14082910d2609fa148c2810486232c313851d13d90a2e11f8a228513012c4b3423b847627ea140c289050212a411442898486232c1ed8280850711f40c24281883228e213fc241144509d611f88ca84e328dc02583dd119509ae4b382cf13d9097e02583db11950956219823d87b628d210cc2550f160ba210bc12514a506d603f8427036908560af8349129e119c4aa41fb9196188c49641f5806a1394300840b080e13ac352866b08721414121841d062e0ebc49341cf850616dc3a441798bb605e206fc40b011501be06f806e81cb037c07241a981be06a20e6c0df0ee505ae272816b07d5072e28284ea815f1164057414f829e14aa0ddc6390c9106de0dd81b6838f012c1218b1d0096090c16482b11339071633886f71f1902360ec808c804b00941f985928387102c15541bf8872041202dc05b06c9063602d818c8373016c1b341b780b60bda0dac05b0c8106ce02d853a8363016c29c419780b61db20c8c05b0b79027602d809c801f016c007418b80b60d720bcc05b02f1061602d832e82ff016c17e416f80b60afa0b5c05b050105a602d827082b3016c135415380b631f20a7c05b0479052602d81c680ff016c03f4113a45a044a0a2c05b0d3a187c11e412f9f5a3fe400886b8823723741e88a848217131c47283dd155d04160d98b908203047434c918881f700dc2d840f3800a0a3a06ec00520bd03462ad90d3095d03360688e89019a03cc6d384a11d26355406e40f381a23a2474a8e1b1cc614d47da86c90f0610142058e910f520dc2068c37d1b4e03442ff853e819b03cc6d380cd06fa3a22079c0cd1d12115406840cd848603cc74980cd09ce48ba066c0f31d2611540668da681e70e046d3804b0dea03761ba8e8a81a30dec74940cd86ee3a2a050c3290096028406682c90291033619482431412012c05081d5029247dc39286f10a36029e035821e81432654188895e80af156c02b89de812f11a430a8159039e1c9c39186e30e3e1e4c5bc818b0896112480380cf0949023628e865880df0c7c22f405b80b6034c01d806f04be) (ReplayFast.packedGroup 6 0x2b62ed901080ab015405680b189d240ba056c055047205e4808408da10a062c00c844280ab0154046809d83ea037a046c49f0f46191c328869d0c96015412184050116107403d86b70ace422c058815301e6298c56c88f7078e2b9402dc5cf0119015602d80550486420c355863b00b6021406092370159016e0608573032e494404e869d00b613940b581450a0a021c2e2857324a205ac28284e5028708ec10c8104818342e462d849e813b132c26784c5013a449a056c24103d902461c285ca80ab1014328400d8e02094c2be800d0ee100de1068055006d01f60488aaf00fa0f6c4734091952e10e421b897f00a610ac551916321822a2a03ec143065201f421b80ac80fb02444f98aaf00fa419c55b407d955e02444f9832900960564812846715520304128807c8183187c060819a80fb02444f9846715521a640608329017a012c0a68a6503e60ba41f4820300c20ff483b807c82b327cc1868a65029b08b454b40c1812227cc05e83290096118c0608aaf0d320f34812833d054e094453992070622299414f85db04ae08dc55b8063122103062428a9681232a5c0488ab703c2124c0608305201229f2060c14d00a610dc060414d8652059c21580c1955e409423287e101822aa20a1c23f151502b6029842b02cd013664f801700f605340a19083239a1c140ca803500f201dc0ac804d015a441c632829d03460a643a18b188347091c11990d30ac2159429981aa815b327c01a8077009a005c03d814d02b201e484191cd0e0a065405682470466434c2b0867709361b448458b18815b02b400b8c9f00f6053401a815900f2420c8e68705032a0a64373908b0346156c2ab81ab8da22c620d1c195193e005c84191cd00f601e4373908b045215dc354815787b61532056cc9f00f200d400b9083239a107403d8195034602b492e86e702ad068e33b849b02ad06560ca91cd04820a9c00b8c9f215624e40cec03500f6053430e9240832b0ad464f4017993e090c26a80170552327c26a84370329005e258855f0ac6005c0cac23f009606548e687ed242106568e681950096165a0cac04b087e327c859820900b9062e7c880d081c7038c1ed83dd13b1038e45f83d9117902260858d8708dd00267138e591c8614d40048e5b1f661dfc3c28ff901c638747d1848a80133fe472c8e270a6a390c134828d050e387471682ed082239540448639062a1c6c38e8f8b0e021dfc00484b90a8d038e7218e271cb20a3414280e282a7054c1364167848602f41998a8a82c736640824161893649720aec63324a9054e13b85e2827b13a481541118386479a087c10f02c5016e272805a8207048c0ae4101830e1e5c05fc257053900ce0d1878c804b090c28f400f895204441218153001e01d4088804b04860f644e08103017e118c0128b250566492c088824307b2118c05f8103001e01d40128b250096270425486d919ca1f82012c3d90c3e090c2548105015604045cd83ed0bca1cfc096845d22a210a481e80d303560e541b180250b4a105c01982a08203012c12183d9138212a408091630fce2eb48d182628207003c088824307b246d2007c1110952041405580bf08c6059c0b08397001e12c4338847f0279003e254810508c602fc08880ab02c207840b3800f072e040a0b0cf8d0ce241ea081c1030f9904f60f0818b1419044605f84a9020a118c49781110c3e156c5878fbd072a16940a281ba82230f6c05f84a903f624bc08284ab08c624cc120891902c209ac09e819501d2044408388f70782017a0cac0d302c207340ca819c839b156c2ea83c8832b06540b3850507f61cac22e419581a605840b38195033a141428687b120e21bf20cac55b032a0f220cecc9720f2022a0b0c1670ab60d3c1f68d1908b619bc3328397055e040c1b084270eba034c229413d895209ac25684ab095224bc0fd80bf0482246415383370e4a1b6446f85a1093a087a05fc4a9027a02fc1ed82430b3904f60b0823f02c2012c12183d91746119c03a83a5095212ac256846323f60cdc39286d90096090c1d2805f0fc201ac0d3813c82c30f6c2548105125e24ac23380750d3a15c46cc4153847e47ea05fc4a907b23ff2029c05304be014c1ee81cc80a7054c55a819d15620f741e788e915322a840f79099015602fc3a3918b091a19a41e4805302c1054e0a989f5033a41f4558415395322a341408ab90622054a140ca8d033a2ac454c8d8914fe0c0c0a9c19d02a5097e11f88e8839b090455a419d833a090c1ec8ab482a72ac41218485087210ac4c0807b154a04741218695217627d447483d1075a2a841538bed1d962aac83c81530116070c55c419d87b623a205fcab9151a27d455a80bf079e2a8454c8bed1556054e6c187270e3e41d41c18485075502fe4fa8a8d15722ac42f080be812725fc28b898080df01ac45f405f80be26fc10f83d91381017e02f89c5043e27041ee83cf116a26e40f780ab086e08fc4d6809300ea1224215905b1376199433483c906b641e40a9806f060a42dc4d2415382ce33fc0a983fd127501be4e185cd0632087c4e0805f138a1a244de80b50c2a261403785510e9e07342108721033a0a02049c21f13820f7445a843713860f3c4dc80ab00be27146c183110e4a025c3a6879d137a11cc82d86670cd210ac1e4809313760d6c83c89990b9a)))) (q (q (q (ReplayFast.packedGroup 6 0x284266406d890a0004062805d000a04e202ec007001a0e040014049839e04ea015c0050001009e02e8aad09e62a9a004c00304360032000c049000e08fc83b8009080a103420584d30001002600391f1047e012403680090056027c013804d0a0e01da015c02b009601fc1ec81c680db01e400382430dca012402580b709821414280806d07ae1f7c035815a80f3001c37280778486486a036c2430c0d0126003824303de3fbc21b842b00da47c483b80490a5a06e40de406d800e488a024c04b048609441e7819f0db501061e88b74806b00d401cc00700f500d601a8127007210e4154800702a2067201cc439000e01e417f82a8806b054401a905709d21284020843d0071010604d852d0a5615640a18007248204aa01cc005000e107426b803502da026c2508317025500366fa80410092026c6fb84df1b823e9c3c08733001a3edc7fc80cd1f3e37aa006c0411b2600e46e08049013637dc26f8fa70ef63e2c11182270a6a37340fc8269000a3764036807d00ee36d41498205001901de031813c80db0014020809b00720a3c20680411b2600e46e08049013637dc26f8fa70ef63e2c111822709d2047a020c0031bea47fc0228dd91b263704047877b1f16088c113804102123e442e54041a3fe000c0228dd91ff2012403e82990082014a024c04909d201dc2b58039013603cc7fc806c80c702b403140778ad6012420684e900db48bc31d4049800615bc6fa403980920a1401c8ff91f5a47fa024c04924023fe40668255009237d413482871bee000c90084d9019a10141fc8df11bde05746c94049813601b46f582db019a09246c98df51bd637dc7cf87350d921cb47c583411802370405184990d6604d4111911102fa05dc6fc80b90e2e1c540d486ff019208bc02483be80db10146fa8df1019a026c6fb8dc11b2629d412a84df089901062f58244807f171424f8141016200f6069808a80631244018403b857a0b0402940318ca2026c0dd402b848601f4003804b079e0f643eb922300fd00260258008805300641d04027800e0e148f8809e8013090c0044007806611540a9400380063d442058026800700ac0668007004e000c6f98e4301763d3c786827b00520f2c0a3402b881a009e7a7802b004e0402015cf391d8e13846f9802b0e6a1b247da8e42800f390c0038f4f000a009c0228fdf1e7213b47638f510e320df47a6803b1be5001e0038f51096a37cc0229194800f001c0228f38800f03341a0803109c63e7c396814d000e3c347218ec701ba13047a780291e963e2c0408ca5044614d41758227088e422477382071d71001e06680031e723e7c39686ed0e6a138c018827b007a3d3472181811e9e17b42ef824d0c66001c25d82ad00f20b3c15d820b1d7100f6066802907ee3d2a014ce43005237cc0018f391f3e1cb401880cf068e00d401e8076805347f47a7803f0052033c2bd827b026e03e436987950f5610147a6403f808a3c32013ce4302ae000c0228f0d004e024408440279d8e05640ab800302be079c0668df31a2a02040fb804b004e02dc11f911112ee02f43f1895d0d7e1b04020817d02ee419435e872700da00fc0d4415f881a055a0acc157000637cc0228f0d026e0a5a0abd20102a7012c684804c829b0df46f941479e960ffc7a641458442026c042402580f2090c1fa841d020e077c82381fd024e162c012809b224e099c079412b825604120a1c243215504ae09582ab02c104ae09582430e0a49441d0412b848604ac217807a8257459402640418082032435841278066090c080411f81160dcc80886a30a1d040626b804c818316ac85940b38ab635141e480b3018103ee83c80d08087010c7ae837f13a1036615883db07ba2ce201bd0d3006d03161218524815f003c81240a1848646ac050408987320e6c26185c680bb110455984f308ce27da027c5170a36014a01dc1470319000620684ef007608dc7fc865101a60eac01991f10096090c022828f0002013c2bf80ab071a017408f8089065a02bc4b0809f04b63e443e940af87b201f2044c651024a378c4b8806b13ed01763288a2712d627c452982c90249013e8f8804b0486049c53a804f00fe027c1278f9106f2286c2e5404f8096090c1ec807d038e01ac04f825b04b21f7c7c880ae8003012c12180450002049c004c25107b21ad2000c2430a5a3fe4134865101a6012c05b80450afe0d7c1c6800900021b1436487850f06013c08f8f6d1ede0c6c7a6404f8ca21ad410b403389de128406e840b006610dc21d849b1a12017403d403389de03740198241047e067406c403380061014205865109de10340cc8ff900f20fe406e84a1007600cc2b582430dce01ec3d78439009e05cc09381250112147452c404f84d2194402781571e523cbc79884dd1e4d013e0cc85a7045218ac093815f1e5100ce01d8077009e3fe41348003080a102c32884ef081a066403c83f901ba128407d80b70066080c093835f018a002207dc0fb00f6091c21c85128067012c11f8101006503fe78e809b1e31038630682410d4e3f3c0d7812b1fde486c90e850505c901be037807c81bf00640098076813b0014174409b8816101c1d784eb0c02037c070809b000a027206fc6010a5a171430084eb24a2132c20381cb09ca15d40a2809d010e050a060c0ff0849027627585070139) (ReplayFast.packedGroup 6 0x7c3958141232202240c7800c8113007c0a0802100660b54061804b00be0a9c0d083890b02118c0748290806700840258199004601d402f82a705ce02a401986990712160423181a680672c8c3b48baa804700cc010802305aa09041ea8057803e00f635181628047002c01082a70482012c0ba8033007a008c39286d900be0eb408e87dd085a2bd201ec0a9027100ce1208025813a008200fc02508720904012842b0066007c02b81aa8067183401040258042007c35581548043007c01a8025078a0904010801f004a0f140df401f806a00cc01e85ab0112034400f408981a600cc040c035012a022a019c081003e00cc2ad925c8103034c040408782a201ac03c4081803e00cc92d80350482012c04381b7010201d2043c24101390206153814b085e02bc2ec4033803e156c01986a30a4217ec29181c3036900ce120912724a2046414a800509d208c42838503010e160c00a8f9d0291009601a803c8043002c025805f005a0b2454883d102ad007e0128005003e08e4010839d0026006410840218992130c0bd401f84820094002801f00260e740df81b305d1007e0128005037e00cc044804502423eb40ff84c1098613141ce8019003e0904315826105d20b8413285db054a0da40d6810f0f8e03b4010403381ba130c06f839c804b00941cd80df004a08e43e2803c804b034c01a808b004a097408286a90aed009611c862b048215ac09781ef004a050c01982ab01ea07b40408ebf1c6213e478741ef847204bc27480d3013608e4045850720221c3c0a4829b01620a3a057c0af17522a540798271173102be2f880ae835306a401341e7808201a41e88b6f047a0a2c4d74041808201720f0c9cd07a202da0efc06b00d202da0c4c1891c1507360c59200835301a40d441818a9a0f6c0c041b9837207340be41dd8002102c09241cd8596067a0c1c6b507b605e20b0c039005903fe21c8038812b16ac026402f805e00b4040cec11e3614d47198f07010203fc04a856f1e32415c04d8f1d0f7e3ecc76d8781050a1b1c2c4820281ff137c26c80fe812b3c1c760853501023e9c3bd87811f161b1c1128cb30b120bac76d80db040500be019802d805a080c017840d1bb500b60b08de5013600346f48de709be02546f181830c72364401686491b7d058600680951bc6060c6f384d90ade3644016821d1b7d02560178ddb082200bc6ed8413040637a40178ddb1bce36441ff8de11f120032017cde706a236fc6c88ddb005e13846b4872f012a0032089c24102dd015606681130019012e025805f08720582025c04b16d610dc0b0404b809607345b183d116c22a0c0b0851d143a14445b4868724b601545b641cd8856058602583db16cd04560e6811502c207744c6806707a22b9457390bb02222fb492d8a0115e62bac1c38469086e061c17484851bc5077621c811480df01a403740a9815207740ef816e83bb16dc8e981dc83bf16dc2b441dd85060882049d2150125025e188809683b306dc2e141d1874e176413e9200839f129c2dc81b7887600140d7c4870926041c29786030872041424381af177a0e4a0d7c1070f8e14bc0d7843903be133c92881b702c610bc83c869e835f10e4082855b020e14bc1e4418d825601a44c140a3831a0f6405140eb81d606ba0e0c5bf0d4e038423c41af83ba07040d7406d87b201b20e6c16107ba2bba0e5c10709a1028e1ed80a2806f3e0c01b41c7821a0d320e2d0451ff2022a097d057025d070e009823081631cf405886b7081a022c20484370bba0ebc068810481631adc20680b1011507060ec809e8003000427e406f800201ba0ddc00104fd038e00080e282ab00040aa41b9800224f206cc00101b106be00082788357000413a41a9800208520d1c0010b09046e000811a818f0004063419f8002175a07ac00101e9067600087068337000420e419980020e7a0cbc00103a106560008612831b00041de418b8002107a085c00102150456000811483030004114417d800211ba005c001001505e600081c081d7000407540238002008a0bbc001069505ce00091a682df0004497416d800224e20b5c001048d059e00088be82c3000447a415f800223ea0aec0011161056e00088e282b3000446b41578002237a0a9c00111b5054600088dc829b000448a41478002244a09ec00111d904ee00088ee826f000445b41358002246a095c0011185049e0008952823f00044a1410980022512080c00112a103e6000892081e7000449640cf8002241a064c0011251031600088f2817b000447b40bb800222f205cc001117102de00088c0815b000447540ab8002256a051c00111a5028600088ac813f000446840918002255a047c001121101fe000895880f700044784079800222ca03bc001123901b6000891e80bb0004491404b80022462024c00112a900ae000894880370004492401780022532003c8bb000300040f0800720ee4742000c001002e183403c40178002001400b823f00da017403b83d90f75005e03d869b00920004015804b039e19448e985e902de005400f801b008a08c40ff801709820da405590b90389012e003807b0002012c11f802b05c2176c8f88243054a0e141bc8001008a005a024c00720ee000480c804900f7000403cc04b047e0272036d0bf047e07bc000804b00da18fc04e40778486)) (q (ReplayFast.packedGroup 6 0x17c0418bed079e04da028c00f00a212243c54051803e04ac0288021010601e41878437016e05cc2cf83310e4a1e7407b4051a3b6017a010c0a700ea014408a878b090a0082028c07500fa02f43ac82c900ea014205ec0a7086e0ca406180bd05d1030e05384390376058205ec439014d014621d805080eb01d41e38437014d01d61ee80a700ea057c05e8439218205748b18114817b0f7405e40758856029a037c51d00dd007e088848f00ea166482c81c903d607c402f804b086e10ac16380230e4a030c00f83dd0191008e02391f70045030e08e86d90f3a3154077802107160f1a060c0c107b60f7400c40c1806e0f6402440bf87ba0f64093406f809e01f2000c00100dd01f6000807c8127000404940b98002036205ac00103a502ce00086ae816300041af40af80021982053c0010329028e00080a281370004085409580020942048c0010b85023e0009160811b0004598408b800205b2044c0010a590216000816a810700040b340818002053203fc001134d01ee0008b5a80ef00044c440718002293a031c00116710186000810880b700040804057800203e2028c001132101360008b86808700045c04041800225b201fc001012100f6000808e806f000403f4033800201ea018c00115a100be0008abe805700045ef4029800226ca013c00116f500960008ac8804700045d6402180022bea00fc0011735007600089e0803700045c4401980022f8200bc00117c90056000801680270004070816a802300040b7400f81c6000612082390002004400a92510046006400d843f0246003c27382890f71003e0088001001e004c1168023002a026c058828f04ae15d4928847b0b2a13a40a7401b802a008c008800f21661794144808d0291000600a801d0136008c00d82390002404401c802d01161014092801e8037005405880150136004c04285730aea008c008828f02fe066c01f4001847200d400a8023003a026c00980110032003c808808b045602cc0008405024900561208021002a008c0098019001e00741168025003600cc0ee4025880a008200dc019004600841a88015003a00bc0078013045a006c0d483811e51008600a80230472009401a808a803b004400c81808037476c00740158046005400d842f007242cc0968011003216ac3a2801c80370054011801b0042006c007802707f20eba013c0110032008c21f801323f20434091910508da009c83c80bf0055009e00a80230379006e00a8023080a00d40459079003900560148015001e476c0094015804e090401b8011002a090400c800f009a006c0dc4027802a009c1fb9140804f008c06040158026009c01c91050046066c11c810304ae0054028802b8dce15b2013c023002200640158031004e00f409690b30b56010c2178744807b00440098023048200640078037087e02cc0be40378022008c00c90790dce422c0c1403180560064019817c8057004c0088019006200ac0198011003209040dc4033801e40cc6cc403180e216ac011824100260064021840d08160a3c0048257033900ae2d782cb059e0f9c0e38968803f008c00f898300ce02b2014c031001d0096007820f041a00dc264802880470014009402180c200bc1a88015875e003a009c0210022006401a8ff900264944893836b09d20a547d68643086240bc120801501fa027413281d9028a062c31d40139ff2003c1d483af0046009434e80e70902004c39b4025806a3fe40118011048202740d780190399008e7fc8080804300442aa803504720712008c2410021007e2bc802d00d60632009c01302410046008925d003e00440028738803f004400f8019033e068c7fc8035015200041879200802315cc15585230a421a8c0078283013617e430681850266109c008808b081a3fe414785950362084a008c1850a46148400f86a3004208e40c8870f00220d62010c5210a46061421385f90266183414180210b2a08e403140218bf21a8c00781b10751007e3518d990c1a1a8c0078d990136148c290855b050602c40c28129084e084c216838f01f6165405a828f025d006621b800f2182006200dc3a313bd0066007801907f21fb200cc4390d52003c00c8d9924a2007c115801b0d763b2a00fc7ed001d006e2ad82890456009415740198872003c8608039003210dc00790bb02221fb4242802308560a241dd909f003e08f428181ad07a2008400d9163005500962f2826f05ce020a011c00f2176031c01c80190a2a10dc08887ed090a10ac14483bb213e140c0d680210d0e0094011811b03ce01e409a85f700ed0096153920c8047011c39286f10f3a17d42e68023014e271c1e880b88047056c1e88a9a8043014c0f081df00820b240168713143e003200cc437001e1aa439582a30aee430421c842b0fda1214109803902d20fe41aa909f004210c40d68019032217242dd879703790086007872b0d520e8c39b914f213d007e4e783d10255003e00f800f087a015c007c00f0042007c120804b054e06dc03a8439085e02ba007c01f0872008400f81b70042007c120804b054e008c1698025001e0e22012c241009603cc54a8ba900b62c8a011c023019a00840a5801e804701d4010824100960a9c0f68139061a045c06a401f8482009421b82410016007c0108023007a0ba2011c0210066012c061802300ea) (ReplayFast.packedGroup 5 0xc402780b100f201ea018c039011200c47074047801600e401d802d05d2003400a8021095202240498e0f008e014431a8313061238444b780751351011e049800b007200ec01682e9001a008400a801f0112009c00e859f06260c24708804100ea01fa005c021002a007c0008043009e014c0058029004e019c2a980ac801700540f886ad20d6002a01dc015054e3fbc0c3403787ba0002018c6350c72062200ac015006200e401d802b00de0224051800f013600440cb806b059e379401b802105a208b405c86790a9100de001800f013601ac0088039062603bc0608daf093e105485c4015806200e401d802b00de022404280150d6a013404e8de4802b00a40518183011600441ec83db20de0e242338014806300ec0158031010a00a404d82cb006e0e241ed83d90146022c008846720de005201bc02b006200a404d82cb011e021401d80eb00de022c01b805b00d2080427f4037806200ec01580eb013600a416580470e4a1e741c583dd085e047a018c09b006a00dc0108057007600ac0378089000600c4051917f060e0f641ed80110182030c04040318076028c02b802b00de00ec01b80210112000c0248069005a0b5c19d81e9062601740318019046a01648cd803080bb00ac037803b00ae00dc010808900060f74024c05b013e08d43478313060e04ec02481470f1202642cd80cf0b9e12fc2f7403780ae00ec015806f0112356416e86791e5e379403482350006028c01b805b027601242a8862f061603940a38171019d00de1ec803708d618d479484071e61015e015809b058a0084086802b01360ae401a834d0171010e034806b000d0006000807c807700ec0899175081a463a01dc02b011201bc01d80430072013401682e90006383c014817716e618d433d80c0809b003c035809a8087073c01a81ca807700a401d8021009a00d4021404d809a00a401d802123b610ac008404d805200ec01087cf087d010e15381928053006c014804d07ba010a026c3db0053015c036801b8872006c04b8069010d006e21b802900360f7402e402981fe00a40988097059e027401640298872006c013c3dd000d006e21c84370052015c05a809700d2007c00d804d012a02bc3438f950856009a04bc15107ba01f2041c3df00f901be2f3806e807f174c29e8478805702fc01583db007d01e624490a680eb1224207816480a3278c00f89da800f017c00380a7086e02ea003c083017a01e434b8051014201d400380b7019a00840b99187012e04ac00f800e819b02f4066822d0255033605b807900a201d400380a1012e360a061c6211fd502f6860800e814f12a40074075801e))) (q (q (ReplayFast.packedGroup 4 0x8c032801302c20b7c16c8339002e02a421b842d005e0f6c0108085159a006c0f183e504962b3a00dc021003627f2009c023000210dc15b82c30042004c017c02f07be2af2009c0850002004c1a2401b803603bc02a402580ee0f7c4c3401380260222011c01f018a10dc09d83d90065007e2f3800080372b4c18989fc800f076c0eb8006802f00941ee813c8023004452e8015886e0002008c08302b1002e204800b081a0ebc008400b803e10dc206802101d21e2c00583af0872012c02f813901660b1c0638023014a10ac39280c90db2477a005c40d075e07942598685020e1e2c21b80e90096017c16381d5004601cc392811d0db210ac8ef80c8800710ec000c01508720054044800b002e0004021804f00a6000c014801b006e005a00dc00722c610ac0ad400380021a3c021801f046a3fbc0018779054e00dc056815302b2173c2a880e50c5e0ed200bc00b0072005c00a82a700360ca404a83dd02f1006e7f7801a802f0014016400b807200542548089004200ec005802d05d20034023801700de383c0248e11080e00c431c8e0a8093003413e82731b5e374c2048fff214e036a018ce0f0042103c20584071b5e37f470580ef01e211c41a94017801600e401d802d002a007c018801707ba02aa018c039001a0ba401083130612) (ReplayFast.packedGroup 3 0x1e0098007005100160488004801f003c009400b80220082002c2b500020114002860504d2002c0e84003802a08d4001401580320c4c0384005800a0082007c2bd005100260218012800f0b240074003810a005c001801300120a9c00a82df05b20084053808d000e010c09f86d70df61c2c00d8bd1034a018200ac0170195002600b84a9087e004c00a80d7015200e400980e10012004401082c3003a0c4c020401b87b600f200bc01f085a12a4015401580860582009c015013500460fe8fef0d4e07042df808b02260e3c24d803e8007004400180010026008c054843707b62b4a009c001086e008c01280850002)) (q (ReplayFast.packedGroup 1 0x10ec01a8005000600240164003800210ec0098035000a000402180a9001a001c00782c301ae10dc0138002800f00040058437000d002e00280e10015) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25334 : (runProg 6 (evenMask 217) (s25334,get4 s25334 0) p25334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25334 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4136,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5104,Z917,Z917⟩,⟨(R u106 Z2168 106),(R Z5985 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u108 Z3111 108),Z6847,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4616 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,(R Z5257 u84 84),Z1317,Z1317⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨(R u127 Z3262 127),Z7114,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4824,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1501,Z5562,Z1501,Z1501⟩,⟨(R u113 Z2621 113),(R Z6486 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3553,(R Z7630 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z689,(R Z4935 u84 84),Z689,Z689⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5747,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2927 49),(R Z6703 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4232 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,Z5137,Z1037,Z1037⟩,⟨(R Z2214 u44 44),Z6020,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6900 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4712,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1390,(R Z5290 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7135 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4856,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5607,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,(R Z6532 u94 94),Z2678,Z2678⟩,⟨Z3614,Z7657,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z731 15),Z4990,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z5807 u38 38),Z1923,Z1923⟩,⟨(R Z2986 u42 42),(R Z6733 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4372,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5169,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2295,(R (R Z6058 u70 70) u94 94),Z2295,Z2295⟩,⟨Z3201,(R (R Z6986 u70 70) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z385 88),Z4749,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1407,Z5443,Z1407,Z1407⟩,⟨(R u113 Z2525 113),(R (R Z6308 u85 85) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,(R Z7424 u85 85),Z3373,Z3373⟩⟩,⟨⟨(R Z591 u44 44),Z4889,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5660,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),Z6567,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3694,(R Z7702 u94 94),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z753 79),(R Z5026 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2019,Z5833,Z2019,Z2019⟩,⟨(R u106 Z3008 106),(R (R Z6782 u85 85) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3958⟩⟩,⟨⟨⟨Z141,Z4468,Z141,Z141⟩,⟨(R Z1283 u81 81),(R Z5224 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2347,(R Z6100 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z7070 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4776 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1441 u84 84),Z5530,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2547 49),Z6436,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,(R Z7578 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),Z4908,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,(R Z5717 u38 38),Z1808,Z1808⟩,⟨(R u127 Z2847 127),Z6628,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,Z7767,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z786 79),Z5055,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5870,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u127 Z3061 127),Z6823,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4160,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,Z5112,Z940,Z940⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5991,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3115,Z6873,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z238 65),Z4640,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1328 82),(R Z5264 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u106 Z2387 106),Z6158,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3266 63),(R Z7118 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z499,Z4835,Z499,Z499⟩,⟨Z1507,Z5581,Z1507,Z1507⟩,⟨(R u113 Z2632 113),(R Z6495 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R Z7634 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z694,Z4963,Z694,Z694⟩,⟨(R Z1894 u38 38),Z5751,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6708,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4248 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z5145,Z1141,Z1141⟩,⟨Z2241,Z6027,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6961 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4728,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,(R Z5304 u84 84),Z1395,Z1395⟩,⟨Z2454,Z6256,Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z7142,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4870 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R (R Z2696 u84 84) u100 100),Z6540,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3619,Z7682,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),Z5000,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5812 u38 38),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R Z2990 u42 42),Z6738,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4400,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1235,Z5183,Z1235,Z1235⟩,⟨Z2318,(R Z6064 u70 70),Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R Z6992 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z5478 u38 38),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z6320 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7444 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u108 Z606 108),Z4893,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5677 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6580,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3703,(R Z7719 u94 94),Z3703,Z3703⟩⟩,⟨⟨Z758,Z5032,Z758,Z758⟩,⟨(R Z2028 u104 104),Z5837,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3013,(R (R Z6791 u85 85) u118 118),Z3013,Z3013⟩,Z3992⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4496,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1288,(R Z5234 u84 84),Z1288,Z1288⟩,⟨Z2358,Z6120,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R Z4782 u84 84),Z459,Z459⟩,⟨(R Z1446 u84 84),Z5536,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6448,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3465,(R Z7587 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),Z4916,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),(R Z5722 u38 38),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,Z6664,Z2855,Z2855⟩,⟨Z3761,Z7795,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z790 79),(R Z5061 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2107 u42 42),Z5915,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3073,Z6828,Z3073,Z3073⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4176,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5116,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u106 Z2179 106),Z6000,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3124,Z6882,Z3124,Z3124⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4680,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R (R Z5277 u38 38) u84 84),Z1341,Z1341⟩,⟨(R u106 Z2391 106),(R Z6164 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3270 63),(R Z7124 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4843,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1516,Z5585,Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R Z6512 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7642 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4976,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1901,(R Z5793 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R Z6719 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4336 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R Z5159 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2274 108),(R Z6032 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3188,(R (R Z6971 u70 70) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z343 79),Z4737,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z5308 u84 84),Z1399,Z1399⟩,⟨(R u108 Z2493 108),Z6280,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨Z565,(R Z4874 u38 38),Z565,Z565⟩,⟨(R Z1628 u24 24),Z5640,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z6555,Z2700,Z2700⟩,⟨Z3637,Z7686,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z745 79),Z5008,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1978 40),Z5823,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z2997 106),(R Z6746 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1257,Z5188,Z1257,Z1257⟩,⟨Z2330,(R Z6090 u70 70),Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7006 u70 70),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z420 1),Z4764,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1421,Z5503,Z1421,Z1421⟩,⟨(R u113 Z2535 113),(R Z6340 u85 85),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z7458 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u108 Z611 108),Z4898,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1712,Z5686,Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z6592,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z7731 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z762 15),Z5042,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5856,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3036 63),Z6812,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4016 u38 38)⟩⟩,⟨⟨⟨Z178,(R Z4520 u38 38),Z178,Z178⟩,⟨Z1294,(R Z5243 u84 84),Z1294,Z1294⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6126 u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z7097,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z473,Z4810,Z473,Z473⟩,⟨Z1465,Z5540,Z1465,Z1465⟩,⟨Z2594,Z6455,Z2594,Z2594⟩,⟨Z3510,(R Z7595 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z660 79),Z4920,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1821 36),Z5728,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2881 u24 24),Z6672,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3765,(R Z7852 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z794 79),(R Z5069 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2116 106),Z5960,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3094 u44 44),(R Z6835 u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4196 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z5129 u38 38),Z980,Z980⟩,⟨Z2189,Z6015,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z6889 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4696,Z300,Z300⟩,⟨Z1369,(R (R Z5283 u38 38) u84 84),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),Z7128,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4850 u38 38),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5599 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2665,(R Z6524 u94 94),Z2665,Z2665⟩,⟨Z3596,Z7649,Z3596,Z3596⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4982 u38 38),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1918,(R Z5803 u38 38),Z1918,Z1918⟩,⟨Z2961,(R Z6727 u70 70),Z2961,Z2961⟩,Z3858⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4356,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5163 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6044 u70 70) u85 85),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3197,(R Z6978 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u40 Z357 40),Z4745,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1403,(R Z5312 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2511 49),Z6290,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7350 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z587 u44 44),Z4879,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1649 88),Z5647,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),(R Z6562 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,(R Z7694 u94 94),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z749 79),(R Z5021 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,Z5827,Z1990,Z1990⟩,⟨Z3004,Z6770,Z3004,Z3004⟩,Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1264,Z5192,Z1264,Z1264⟩,⟨Z2342,(R (R Z6095 u70 70) u118 118),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4770 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R Z5512 u38 38),Z1427,Z1427⟩,⟨(R u49 Z2542 49),Z6410,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z7567 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),Z4902,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u100 100),Z5704,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2837 127),Z6608,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3743,(R Z7739 u118 118),Z3743,Z3743⟩⟩,⟨⟨(R u15 Z766 15),Z5051,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5865,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3050 127),(R Z6818 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4600 u38 38),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1301,(R Z5247 u84 84),Z1301,Z1301⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨(R u127 Z3258 127),Z7106,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4818,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5555 u38 38),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2606 49),Z6472,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3524,Z7619,Z3524,Z3524⟩⟩,⟨⟨Z677,(R (R Z4928 u38 38) u84 84),Z677,Z677⟩,⟨(R u36 Z1828 36),Z5738,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2912,(R Z6696 u118 118),Z2912,Z2912⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5090,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5972 u85 85),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3105 108),Z6839,(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z5106 u38 38),Z922,Z922⟩,⟨(R u106 Z2170 106),(R Z5986 u94 94),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3112,Z6852,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z201 1),(R Z4620 u38 38),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1318,(R (R Z5259 u38 38) u84 84),Z1318,Z1318⟩,⟨Z2383,Z6153,Z2383,Z2383⟩,⟨(R u127 Z3263 127),Z7115,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4825,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1503,Z5564,Z1503,Z1503⟩,⟨(R u113 Z2622 113),(R Z6488 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3557,Z7631,Z3557,Z3557⟩⟩,⟨⟨Z690,(R Z4936 u84 84),Z690,Z690⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u49 Z2930 49),(R Z6704 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R Z5139 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2217 108),(R Z6022 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),(R (R Z6934 u70 70) u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4716,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,(R Z5300 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6252 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7136,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4857,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5621 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,Z6535,Z2684,Z2684⟩,⟨Z3615,(R Z7658 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),Z4991,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1955,(R Z5808 u38 38),Z1955,Z1955⟩,⟨Z2987,Z6735,Z2987,Z2987⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4376,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5171,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2300,(R (R Z6060 u70 70) u94 94),Z2300,Z2300⟩,⟨Z3203,(R (R Z6989 u70 70) u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z396 88),Z4750,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1408,Z5450,Z1408,Z1408⟩,⟨(R u113 Z2526 113),(R Z6310 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7430 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z600 108),Z4890,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5661,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6568,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3697,(R (R Z7703 u94 94) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z754 79),(R Z5027 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),Z5834,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3009,(R Z6783 u85 85),Z3009,Z3009⟩,Z3976⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4480 u38 38),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1285 u81 81),(R (R Z5226 u38 38) u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2348,Z6106,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7071 u85 85) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4778 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),Z5531,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7582 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),Z4909,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R Z5719 u38 38),Z1809,Z1809⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R Z7768 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z787 79),Z5056,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2095,Z5871,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6825,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4055 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4168,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,Z5113,Z941,Z941⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5992,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3116 108),Z6878,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4644,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1329 82),(R Z5265 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2388,Z6159,Z2388,Z2388⟩,⟨(R u63 Z3267 63),(R Z7119 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4836,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1510,Z5582,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R Z6496 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R Z7639 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z695,Z4966,Z695,Z695⟩,⟨(R Z1896 u38 38),Z5752,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6712 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z5146,Z1142,Z1142⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6028,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3166 127),(R Z6967 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4732,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,(R Z5305 u84 84),Z1396,Z1396⟩,⟨(R u40 Z2468 40),Z6260,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3299 127),Z7144,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4871 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1618,Z5629,Z1618,Z1618⟩,⟨(R (R Z2697 u84 84) u100 100),Z6546,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3620,(R Z7683 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),Z5001,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5813 u38 38),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z2991 u42 42),Z6739,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4404,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,Z5184,Z1236,Z1236⟩,⟨Z2319,(R Z6068 u70 70),Z2319,Z2319⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6998 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4759 u38 38),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1412,Z5484,Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R Z6328 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7450 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u108 Z607 108),Z4894,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5678 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2808 63),Z6587,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3716,(R Z7720 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z759 15),Z5033,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨Z3018,(R Z6792 u85 85),Z3018,Z3018⟩,Z3996⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4500,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1289,(R Z5236 u84 84),Z1289,Z1289⟩,⟨Z2364,Z6121,Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z7081 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z460,(R Z4783 u84 84),Z460,Z460⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6450 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,Z7588,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),Z4917,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R Z5723 u38 38),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2859,(R Z6667 u118 118),Z2859,Z2859⟩,⟨Z3762,(R Z7796 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z791 79),(R Z5062 u84 84),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2108 u42 42),Z5931,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R Z6829 u94 94),Z3086,Z3086⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4180,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5118 u38 38),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u106 Z2180 106),Z6006,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3125 63),(R Z6883 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4684,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1343,(R (R Z5279 u38 38) u84 84),Z1343,Z1343⟩,⟨(R u106 Z2392 106),Z6167,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3271 63),(R Z7125 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z506,Z4845,Z506,Z506⟩,⟨Z1519,Z5586,Z1519,Z1519⟩,⟨Z2645,(R Z6518 u94 94),Z2645,Z2645⟩,⟨Z3593,Z7643,Z3593,Z3593⟩⟩,⟨⟨(R Z719 u70 70),Z4977,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1905,(R Z5794 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2955 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1181 u85 85),(R Z5160 u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u108 Z2275 108),(R Z6038 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3194,(R Z6972 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z344 79),Z4740,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R Z5309 u84 84),Z1400,Z1400⟩,⟨(R Z2504 u104 104),Z6282,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3318,(R Z7168 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z567,(R Z4875 u38 38),Z567,Z567⟩,⟨Z1629,Z5642,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6556,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7687 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z746 79),Z5009,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1983 40),Z5824,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2998,Z6747,Z2998,Z2998⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4424,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1259,Z5189,Z1259,Z1259⟩,⟨Z2338,(R Z6091 u70 70),Z2338,Z2338⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7024 u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z423 1),Z4765,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1423,Z5505,Z1423,Z1423⟩,⟨(R u113 Z2537 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R (R Z7486 u85 85) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z612,Z4899,Z612,Z612⟩,⟨(R (R Z1737 u38 38) u42 42),Z5693,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2821 63),(R Z6596 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3737,Z7735,Z3737,Z3737⟩⟩,⟨⟨(R u15 Z763 15),Z5046,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2038 40),Z5857,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z3037 63),Z6815,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4020⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4524,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1295,(R Z5244 u84 84),Z1295,Z1295⟩,⟨(R u106 Z2375 106),(R Z6128 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3255 127),Z7101,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z476,Z4811,Z476,Z476⟩,⟨Z1470,Z5541,Z1470,Z1470⟩,⟨(R u49 Z2595 49),Z6456,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,Z7596,Z3517,Z3517⟩⟩,⟨⟨Z669,(R Z4923 u84 84),Z669,Z669⟩,⟨(R u36 Z1822 36),Z5729,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u88 Z2892 88),Z6690,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3771⟩,⟨⟨Z810,(R Z5070 u84 84),Z810,Z810⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨(R Z3095 u44 44),(R Z6836 u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4204 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5134,Z990,Z990⟩,⟨Z2203,Z6016,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4700,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z5286 u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),Z7131,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4851,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5604,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2666 36),(R (R Z6526 u94 94) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3598,(R Z7650 u118 118),Z3598,Z3598⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4987,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1919,(R Z5804 u38 38),Z1919,Z1919⟩,⟨Z2965,(R Z6728 u70 70),Z2965,Z2965⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4360,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1216 88),(R Z5164 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6050 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3198,(R Z6979 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u40 Z366 40),Z4746,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,Z7392,Z3327,Z3327⟩⟩,⟨⟨(R Z588 u44 44),Z4880,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u88 Z1650 88),Z5648,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2743 113),(R Z6563 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R (R Z7695 u94 94) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z750 79),(R Z5023 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1996,Z5828,Z1996,Z1996⟩,⟨(R u106 Z3005 106),Z6775,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4456,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1265,(R Z5210 u84 84),Z1265,Z1265⟩,⟨Z2343,(R (R Z6096 u70 70) u118 118),Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7035 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4771 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1430,Z5520,Z1430,Z1430⟩,⟨(R u49 Z2543 49),Z6412,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7568,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z632 15),Z4903,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨(R u127 Z2840 127),Z6619,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3745,Z7740,Z3745,Z3745⟩⟩,⟨⟨(R u15 Z767 15),Z5052,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5867,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z3051 127),Z6819,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4040⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4604 u38 38),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1304,(R (R Z5249 u38 38) u84 84),Z1304,Z1304⟩,⟨(R u106 Z2379 106),Z6136,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3259 127),(R Z7107 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4820,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5556 u38 38),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2607 49),Z6479,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,Z7620,Z3536,Z3536⟩⟩,⟨⟨Z678,(R Z4929 u84 84),Z678,Z678⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5740,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u49 Z2920 49),Z6699,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5093 u38 38),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5980,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3106,Z6844,Z3106,Z3106⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z924,Z5110,Z924,Z924⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5987 u94 94),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u108 Z3113 108),Z6853,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1322 82),(R Z5260 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2385 106),Z6155,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3264,(R Z7116 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z497,Z4827,Z497,Z497⟩,⟨Z1504,Z5577,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6492,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3559,(R Z7632 u118 118),Z3559,Z3559⟩⟩,⟨⟨Z691,(R Z4957 u38 38),Z691,Z691⟩,⟨(R Z1892 u38 38),Z5749,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6706,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4240 u84 84),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1048 u22 22),Z5143,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2223 108),(R Z6024 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),(R (R Z6936 u70 70) u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4720,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z5301 u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7139,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4858,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5622 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z6536,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3616,Z7659,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z735 15),(R Z4993 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5810 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2988 u42 42),Z6736,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4388 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),Z5178,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2302,(R Z6062 u70 70),Z2302,Z2302⟩,⟨Z3209,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4754,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1409,Z5453,Z1409,Z1409⟩,⟨(R u113 Z2527 113),(R Z6312 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R Z7431 u85 85),Z3376,Z3376⟩⟩,⟨⟨(R u108 Z601 108),Z4891,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5662,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6572,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3699,(R Z7704 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z755 79),(R Z5028 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2025 u104 104),Z5835,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6784 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3980⟩⟩,⟨⟨⟨Z158,Z4484,Z158,Z158⟩,⟨(R Z1286 u81 81),(R Z5232 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R Z7072 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4780 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1444 u84 84),(R Z5533 u38 38),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2569 113),Z6440,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R Z7584 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),Z4910,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),(R Z5720 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,Z7791,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z788 79),(R Z5059 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2104 u42 42),Z5872,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z6826,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4056 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4169,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5114,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5994,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6879 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z268 u22 22),Z4648,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u82 Z1334 82),(R Z5266 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2389,Z6160,Z2389,Z2389⟩,⟨(R u63 Z3268 63),(R Z7120 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4838,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1512,Z5583,Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R Z6500 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7640 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z704,Z4968,Z704,Z704⟩,⟨Z1899,(R Z5790 u38 38),Z1899,Z1899⟩,⟨(R u113 Z2947 113),(R Z6713 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6030 u70 70),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,(R Z6968 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),Z4733,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1397,(R Z5306 u84 84),Z1397,Z1397⟩,⟨(R u40 Z2469 40),Z6264,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3300 127),Z7148,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4872 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1619,Z5638,Z1619,Z1619⟩,⟨(R (R Z2698 u84 84) u100 100),Z6547,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3632,Z7684,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R Z5003 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5814 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u106 Z2994 106),Z6744,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4408,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,Z5185,Z1242,Z1242⟩,⟨Z2326,(R Z6078 u70 70),Z2326,Z2326⟩,⟨(R Z3226 u94 94),(R (R Z6999 u70 70) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4760,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z5495,Z1413,Z1413⟩,⟨(R u113 Z2532 113),(R Z6336 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R (R Z7451 u85 85) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z609 108),Z4895,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5679 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2811 63),Z6588,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R Z7727 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z760 15),Z5034,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5854,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u63 Z3024 63),(R Z6807 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4000⟩⟩,⟨⟨⟨Z162,Z4508,Z162,Z162⟩,⟨Z1291,(R (R Z5238 u38 38) u84 84),Z1291,Z1291⟩,⟨(R (R Z2369 u38 38) u42 42),Z6124,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z470,(R Z4804 u38 38),Z470,Z470⟩,⟨Z1452,Z5538,Z1452,Z1452⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6452 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3498,Z7591,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),Z4918,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R Z5724 u38 38),Z1817,Z1817⟩,⟨Z2860,(R Z6668 u118 118),Z2860,Z2860⟩,⟨Z3763,(R Z7849 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5064 u38 38) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2110 106),Z5942,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u44 44),(R Z6830 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4088 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4184,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z5126,Z978,Z978⟩,⟨(R u106 Z2182 106),Z6007,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3127 63),(R (R Z6886 u70 70) u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4688,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1364,(R (R Z5281 u38 38) u84 84),Z1364,Z1364⟩,⟨(R u106 Z2393 106),Z6168,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3272 63),(R (R Z7126 u94 94) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,Z4846,Z512,Z512⟩,⟨(R Z1525 u22 22),Z5587,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2647,(R Z6521 u94 94),Z2647,Z2647⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩,⟨⟨(R Z720 u94 94),Z4978,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1911,(R Z5795 u38 38),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z6721 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4348,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5161 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 Z2278 108),(R Z6040 u70 70),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3195,(R Z6973 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z346 79),(R Z4742 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R Z5310 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R Z6286 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,Z7171,Z3323,Z3323⟩⟩,⟨⟨Z568,Z4877,Z568,Z568⟩,⟨(R Z1630 u24 24),Z5643,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),Z6559,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7688 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z747 79),Z5010,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1984 40),Z5825,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u106 Z3001 106),(R Z6768 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4436 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1260,Z5190,Z1260,Z1260⟩,⟨Z2339,(R Z6092 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z7031 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4767,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1424,Z5509,Z1424,Z1424⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6348 u85 85),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3420,(R Z7487 u85 85),Z3420,Z3420⟩⟩,⟨⟨Z618,Z4900,Z618,Z618⟩,⟨(R u106 Z1755 106),Z5698,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2826 63),Z6599,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,Z7737,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z764 15),Z5047,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2039 40),Z5863,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3045 127),(R Z6816 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4028⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4544,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1298,(R Z5245 u84 84),Z1298,Z1298⟩,⟨Z2376,Z6130,Z2376,Z2376⟩,⟨(R u127 Z3256 127),Z7103,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4815,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1471,(R Z5553 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6460,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7603 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z671,(R Z4924 u84 84),Z671,Z671⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5730,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u88 Z2903 88),Z6692,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,Z5968,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R (R Z6837 u94 94) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4208 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),Z5135,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z6898 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4704,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,(R Z5288 u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6246,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),Z7133,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4853,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5605,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),(R (R Z6528 u94 94) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3602,Z7651,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z727 15),Z4988,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1920,(R Z5805 u38 38),Z1920,Z1920⟩,⟨Z2966,(R (R Z6729 u70 70) u118 118),Z2966,Z2966⟩,Z3860⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R u88 Z1218 88),Z5167,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2287 108),(R Z6052 u70 70),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3199,(R (R Z6980 u70 70) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u40 Z368 40),Z4747,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1405,Z5439,Z1405,Z1405⟩,⟨(R u49 Z2518 49),(R Z6300 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R Z7422 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R Z589 u44 44),Z4881,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1655 u94 94),(R Z5654 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6564 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3690,(R Z7696 u94 94),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z751 79),(R Z5024 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2015,Z5830,Z2015,Z2015⟩,⟨Z3006,Z6776,Z3006,Z3006⟩,(R Z3938 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1268,(R Z5218 u84 84),Z1268,Z1268⟩,⟨Z2344,(R Z6098 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4773 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1432,Z5521,Z1432,Z1432⟩,⟨(R u49 Z2544 49),Z6416,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z633 15),(R Z4904 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u36 Z1770 36),Z5706,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2841 127),Z6620,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3746,Z7763,Z3746,Z3746⟩⟩,⟨⟨(R u15 Z768 15),Z5053,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5868,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3056 127),Z6820,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4044⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4608 u38 38),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1307,(R Z5255 u84 84),Z1307,Z1307⟩,⟨(R u106 Z2380 106),Z6140,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4822,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1496 u94 94),(R Z5557 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2608 49),Z6482,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3539,Z7622,Z3539,Z3539⟩⟩,⟨⟨Z682,(R Z4933 u84 84),Z682,Z682⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5743,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u49 Z2921 49),Z6700,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5098,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5982,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u108 Z3107 108),Z6845,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4156 u38 38),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z937,Z5111,Z937,Z937⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5988 u94 94),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6854 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4636,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1323 82),(R Z5263 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2386 106),Z6156,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3265 63),Z7117,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4834,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1506,Z5579,Z1506,Z1506⟩,⟨(R u113 Z2624 113),(R Z6494 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3560,(R Z7633 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z693,Z4962,Z693,Z693⟩,⟨(R Z1893 u38 38),Z5750,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6707,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4244 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5144,Z1129,Z1129⟩,⟨(R u108 Z2224 108),Z6026,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R (R Z6943 u70 70) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4724,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R Z5303 u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),Z7141,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4868 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5623 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u84 84),Z6539,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3618,Z7675,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),Z4999,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5811 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2989 u42 42),(R Z6737 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4392,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5182,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2314,(R Z6063 u70 70),Z2314,Z2314⟩,⟨Z3215,(R (R Z6991 u70 70) u94 94),Z3215,Z3215⟩⟩,⟨⟨Z406,Z4756,Z406,Z406⟩,⟨Z1410,(R Z5477 u38 38),Z1410,Z1410⟩,⟨(R u113 Z2528 113),(R Z6316 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R (R Z7441 u85 85) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z605,Z4892,Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5676 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6579,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3701,(R Z7708 u94 94),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z757 79),Z5030,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),Z5836,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3011 106),(R Z6790 u85 85),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4492,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1287 u81 81),(R Z5233 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,(R Z6112 u85 85),Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R Z7078 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R Z4781 u84 84),Z455,Z455⟩,⟨(R Z1445 u84 84),Z5534,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2570 113),(R Z6444 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,(R Z7585 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),(R Z4912 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R Z5721 u38 38),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2852 127),Z6663,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R Z7794 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z789 79),(R Z5060 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2105 u42 42),Z5883,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,(R Z6827 u118 118),Z3071,Z3071⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4172,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5115,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5996,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3119,(R Z6881 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z269 u38 38),Z4676,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1337 u94 94),(R Z5267 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2390,(R Z6163 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z7122 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4840 u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1513,Z5584,Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R Z6510 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R (R Z7641 u94 94) u118 118),Z3579,Z3579⟩⟩,⟨⟨Z710,(R Z4970 u38 38),Z710,Z710⟩,⟨Z1900,(R Z5792 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2952 113),(R Z6718 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4324,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z5157 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6031 u70 70),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3186,(R Z6970 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z341 79),(R Z4734 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R Z5307 u84 84),Z1398,Z1398⟩,⟨(R Z2477 u44 44),Z6272,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3316,(R Z7150 u118 118),Z3316,Z3316⟩⟩,⟨⟨Z562,(R Z4873 u38 38),Z562,Z562⟩,⟨(R Z1627 u24 24),Z5639,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6548,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3635,(R Z7685 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z744 79),Z5004,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5815 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2995,Z6745,Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1256,Z5187,Z1256,Z1256⟩,⟨Z2329,(R Z6088 u70 70),Z2329,Z2329⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7000 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4763,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z5499,Z1414,Z1414⟩,⟨(R u113 Z2534 113),(R Z6338 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z7452 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u108 Z610 108),Z4897,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5681,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z6591,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R Z7730 u94 94) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z761 15),Z5035,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5855,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3025 63),Z6808,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4008⟩⟩,⟨⟨⟨Z172,Z4512,Z172,Z172⟩,⟨Z1292,(R Z5239 u84 84),Z1292,Z1292⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6125 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),(R Z7096 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z471,Z4809,Z471,Z471⟩,⟨Z1464,Z5539,Z1464,Z1464⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6454,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3505,Z7594,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),Z4919,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5726,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u40 Z2871 40),Z6671,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3764,Z7850,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z793 79),(R Z5068 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z2115 106),Z5958,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,(R Z6833 u94 94),Z3093,Z3093⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5127,Z979,Z979⟩,⟨(R u106 Z2187 106),Z6008,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3128 63),(R Z6888 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4692,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1366,(R (R Z5282 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2401,(R Z6234 u85 85),Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R Z7127 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4848,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1553,Z5597,Z1553,Z1553⟩,⟨(R u36 Z2664 36),(R Z6522 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3595,Z7648,Z3595,Z3595⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4980,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1912,(R Z5802 u38 38),Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R Z6722 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5162 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6042 u70 70) u85 85),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3196,(R Z6974 u70 70),Z3196,Z3196⟩⟩,⟨⟨Z353,Z4743,Z353,Z353⟩,⟨Z1402,(R Z5311 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2510 49),(R Z6288 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7172 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z579,Z4878,Z579,Z579⟩,⟨(R Z1631 u24 24),Z5646,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),Z6560,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7693 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z748 79),Z5011,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z5826,Z1989,Z1989⟩,⟨(R u106 Z3003 106),Z6769,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4440,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1262,Z5191,Z1262,Z1262⟩,⟨Z2341,(R (R Z6094 u70 70) u118 118),Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z7033 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4769 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,Z5510,Z1426,Z1426⟩,⟨Z2541,(R Z6408 u94 94),Z2541,Z2541⟩,⟨Z3432,(R (R Z7488 u85 85) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z621 15),Z4901,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1756 106),Z5701,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,Z7738,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z765 15),Z5050,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2040 40),Z5864,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3049 127),Z6817,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4032⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4592 u38 38),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1300,(R Z5246 u84 84),Z1300,Z1300⟩,⟨Z2377,Z6131,Z2377,Z2377⟩,⟨(R u127 Z3257 127),(R Z7105 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4817 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1492,(R Z5554 u38 38),Z1492,Z1492⟩,⟨(R u49 Z2598 49),Z6471,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,Z7604,Z3522,Z3522⟩⟩,⟨⟨Z676,(R Z4926 u84 84),Z676,Z676⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5731,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6695 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5970 u85 85),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z3097 u44 44),(R Z6838 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4224 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5136,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),Z6019,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4708,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1389,(R Z5289 u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6248,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),Z7134,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4855,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5606,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,(R Z6530 u94 94),Z2669,Z2669⟩,⟨Z3613,Z7656,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z730 15),Z4989,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1922,(R Z5806 u38 38),Z1922,Z1922⟩,⟨Z2978,(R Z6730 u70 70),Z2978,Z2978⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4368,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5168,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6056 u70 70),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3200,(R (R Z6982 u70 70) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z374 u24 24),Z4748,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1406,Z5440,Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z6304 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R Z7423 u85 85) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z590 u44 44),Z4882,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z5659,Z1659,Z1659⟩,⟨(R Z2774 u38 38),Z6566,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3691,(R Z7701 u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z752 79),(R Z5025 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2016,Z5832,Z2016,Z2016⟩,⟨(R u106 Z3007 106),(R Z6781 u85 85),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3954⟩⟩,⟨⟨⟨Z139,Z4464,Z139,Z139⟩,⟨(R Z1282 u81 81),(R Z5222 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2345,(R Z6099 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z7067,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4775 u38 38) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1433,(R Z5523 u38 38),Z1433,Z1433⟩,⟨(R u49 Z2546 49),Z6428,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z7577,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z4907,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1785,Z5707,Z1785,Z1785⟩,⟨(R u127 Z2846 127),(R Z6623 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3747,(R Z7766 u118 118),Z3747,Z3747⟩⟩,⟨⟨(R u79 Z785 79),Z5054,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z2050 40),Z5869,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3057 127),Z6821,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4048⟩⟩,⟨⟨⟨Z194,(R Z4612 u38 38),Z194,Z194⟩,⟨(R u82 Z1316 82),(R Z5256 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u106 Z2381 106),Z6147,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),Z7109,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z488,Z4823,Z488,Z488⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5558 u38 38),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2610 49),Z6484,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,Z7629,Z3540,Z3540⟩⟩,⟨⟨Z688,(R Z4934 u84 84),Z688,Z688⟩,⟨(R u36 Z1834 36),Z5746,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2926 49),(R Z6702 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3814⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5103,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u106 Z2167 106),Z5984,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u108 Z3109 108),(R Z6846 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25334 ok25334)
