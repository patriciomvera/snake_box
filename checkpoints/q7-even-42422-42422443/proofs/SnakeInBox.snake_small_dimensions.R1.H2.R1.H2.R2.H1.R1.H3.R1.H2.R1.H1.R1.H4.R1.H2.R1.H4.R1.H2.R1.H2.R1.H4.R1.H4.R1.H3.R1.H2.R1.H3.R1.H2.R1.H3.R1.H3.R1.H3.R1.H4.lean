import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s19912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112156629106728) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 134154915053663) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315726437) (lf 1098979471933243434) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 1138699) (lf 131948912312384) (lf 1138699) (lf 1138699)) (node (lf 136351858475160) (lf 8560172030501967134728) (lf 136351858475160) (lf 136351858475160)) (node (lf 16175194343) (lf 1098987168515063878) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 10182981046450943836164) (lf 105014500835340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 120410416439435) (lf 118760812396556) (lf 120410416439435) (lf 120410416439435)) (lf 136905775456473) (lf 136350381572192)) (node (node (lf 1319055) (lf 118760074952742) (lf 1319055) (lf 1319055)) (node (lf 136903762043033) (lf 828753594659684388) (lf 136903762043033) (lf 136903762043033)) (lf 3318163) (lf 1116976278525444120))) (node (node (node (lf 1597579) (lf 1117024657037197352) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 74774038544392) (lf 1466419) (lf 1466419)) (node (lf 7047274535) (lf 9002839868166017318962) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 9887797112474236461060) (lf 981897974907617358) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 565315) (lf 9003056017858387312648) (lf 565315) (lf 565315)) (lf 2105585) (lf 89620398735384)) (node (node (lf 14429642887) (lf 12818677772) (lf 14429642887) (lf 14429642887)) (node (lf 13758972100) (lf 1044916484390027284) (lf 13758972100) (lf 13758972100)) (lf 9445854496202495295672) (lf 79171280175120)) (node (node (lf 6509830169) (lf 118760075051058) (lf 6509830169) (lf 6509830169)) (node (lf 6510305365) (lf 1098979471933243428) (lf 6510305365) (lf 6510305365)) (lf 3178773) (lf 1116992771199516700))) (node (node (node (lf 107762072748165) (lf 100061195796534) (lf 107762072748165) (lf 107762072748165)) (node (lf 134152768077972) (lf 882780298319003656) (lf 134152768077972) (lf 134152768077972)) (node (lf 8121098345) (lf 972886383511781432) (lf 8121098345) (lf 8121098345)) (lf 3473761)) (node (node (lf 1224988445433233416) (lf 1117024657037197408) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 125357547602052) (lf 107756703219724) (lf 125357547602052) (lf 125357547602052)) (lf 2007157) (lf 10939433000)) (node (node (lf 119307817394325) (lf 118757188689940) (lf 119307817394325) (lf 119307817394325)) (node (lf 16107815056) (lf 7231952420594004721684) (lf 16107815056) (lf 16107815056)) (lf 909407) (lf 918817891967893528)) (node (node (lf 10773348921001831055364) (lf 118760409915460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5704884253) (lf 127557845188644) (lf 5704884253) (lf 5704884253)) (lf 3309863) (lf 131948912214044))) (node (node (node (lf 7305658333200028598407) (lf 112155823800384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737953558553) (lf 909801896485928968) (lf 35737953558553) (lf 35737953558553)) (node (lf 16846250187) (lf 972886384317087812) (lf 16846250187) (lf 16846250187)) (lf 3285391)) (node (node (lf 10134659219) (lf 860288693024784392) (lf 10134659219) (lf 10134659219)) (node (lf 7047012361) (lf 882806686598234124) (lf 7047012361) (lf 7047012361)) (lf 16712130803) (lf 117658683621440)) (node (node (lf 6107144219) (lf 115455096930340) (lf 6107144219) (lf 6107144219)) (node (lf 64327135158293) (lf 891794097328144404) (lf 64327135158293) (lf 64327135158293)) (lf 8658067521) (lf 83569326637080)) (node (node (lf 8486322024707295297670) (lf 118760812568650) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 942183) (lf 828753598149492774) (lf 942183) (lf 942183)) (lf 3391803) (lf 927841584031383592)))) (node (node (node (node (lf 548871) (lf 113255335444520) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1099005860212703327) (lf 1433647) (lf 1433647)) (node (lf 7852630117) (lf 107759387836458) (lf 7852630117) (lf 7852630117)) (lf 3457353)) (node (node (lf 5033517067) (lf 131949717749824) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957843482) (lf 8560181037701221892104) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911055) (lf 1044946171472969802) (lf 16040911055) (lf 16040911055)) (lf 3383707)) (node (node (lf 83572884127876) (lf 107764957872140) (lf 83572884127876) (lf 83572884127876)) (node (lf 1679437) (lf 14496399372) (lf 1679437) (lf 1679437)) (lf 136905641238745) (lf 684626310076760080)) (node (node (lf 1564827) (lf 1098969576328912934) (lf 1564827) (lf 1564827)) (node (lf 136354006220952) (lf 1044926379994693668) (lf 136354006220952) (lf 136354006220952)) (lf 3211529) (lf 100059182333980))) (node (node (node (lf 1409359877) (lf 95663954591790) (lf 1409359877) (lf 1409359877)) (node (lf 11289920813158002606098) (lf 7231790284410349322248) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16040927463) (lf 9002920932959310135346) (lf 16040927463) (lf 16040927463)) (lf 3342675)) (node (node (lf 3154255887) (lf 119853210615892) (lf 3154255887) (lf 3154255887)) (node (lf 1614019) (lf 828743699054886924) (lf 1614019) (lf 1614019)) (lf 7986896947) (lf 10939072540)) (node (node (lf 18143619751945) (lf 105013292859412) (lf 18143619751945) (lf 18143619751945)) (node (lf 13893198023) (lf 6789149498030877360148) (lf 13893198023) (lf 13893198023)) (lf 16846250203) (lf 79171280338960)) (node (node (lf 10805780625) (lf 882806688410271800) (lf 10805780625) (lf 10805780625)) (node (lf 6107603021) (lf 1044942872669356068) (lf 6107603021) (lf 6107603021)) (lf 3424537) (lf 119852807749660))) (node (node (node (lf 2617434119) (lf 9150503894947532996662) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258023) (lf 1044909887320260616) (lf 65424633258023) (lf 65424633258023)) (node (lf 108807751488355205487820840) (lf 972888582535069752) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3228003)) (node (node (lf 9731956873) (lf 12818571276) (lf 9731956873) (lf 9731956873)) (node (lf 6912925767) (lf 127550328438796) (lf 6912925767) (lf 6912925767)) (lf 13724936103172250681444) (lf 95668450885678)) (node (node (lf 101715631349897) (lf 81371108990996) (lf 101715631349897) (lf 101715631349897)) (node (lf 102158438002440724053245970) (lf 972878684514353172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2105583) (lf 1116976278524985368)) (node (node (lf 56628003282983) (lf 107759388057668) (lf 56628003282983) (lf 56628003282983)) (node (lf 12839366270349736509468) (lf 1099005860212703268) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3162411) (lf 119855089664028))) (node (node (node (lf 22541666230281) (lf 113255335444544) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524279136281) (lf 6789203534629336137736) (lf 66524279136281) (lf 66524279136281)) (node (lf 68727060930637) (lf 8560235113882099269700) (lf 68727060930637) (lf 68727060930637)) (lf 3482023)) (node (node (lf 12013723795) (lf 909801897895477256) (lf 12013723795) (lf 12013723795)) (node (lf 1663051) (lf 118759604289548) (lf 1663051) (lf 1663051)) (lf 16577880279) (lf 136350381572160)) (node (node (lf 119857170497674) (lf 127550328922148) (lf 119857170497674) (lf 119857170497674)) (node (lf 64327135043605) (lf 9002920916466635718676) (lf 64327135043605) (lf 64327135043605)) (lf 8657969249) (lf 963853888912883736)) (node (node (lf 31338833174537) (lf 1098989372571549770) (lf 31338833174537) (lf 31338833174537)) (node (lf 106994141370981130044981282) (lf 8560235097389424853030) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961) (lf 1116992771199516712)))) (node (node (node (node (lf 1106053) (lf 131948912214056) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 74769206706184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852564517) (lf 945866977925742634) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 42333143932939) (lf 112158508220492) (lf 42333143932939) (lf 42333143932939)) (node (lf 516151) (lf 909801898767892488) (lf 516151) (lf 516151)) (node (lf 1657386792662171752) (lf 9003056058540317540434) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 10939433027)) (node (node (lf 5838659591) (lf 111063492804620) (lf 5838659591) (lf 5838659591)) (node (lf 7315497035) (lf 134148204101644) (lf 7315497035) (lf 7315497035)) (lf 141303956185273) (lf 79171279880208)) (node (node (lf 1564815) (lf 107758515421226) (lf 1564815) (lf 1564815)) (node (lf 138003407855819) (lf 111055640805412) (lf 138003407855819) (lf 138003407855819)) (lf 3244301) (lf 6442778652))) (node (node (node (lf 2483134469) (lf 927837187193028654) (lf 2483134469) (lf 2483134469)) (node (lf 1515699) (lf 972858892499451912) (lf 1515699) (lf 1515699)) (node (lf 16040911047) (lf 1098976173398786098) (lf 16040911047) (lf 16040911047)) (lf 3178845)) (node (node (lf 5301985295) (lf 8322285652) (lf 5301985295) (lf 5301985295)) (node (lf 1613893) (lf 118757188075532) (lf 1613893) (lf 1613893)) (lf 16443662547) (lf 10939432988)) (node (node (lf 10330320810210796666888) (lf 882810540257738772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 13893165199) (lf 9002758786880050085908) (lf 13893165199) (lf 13893165199)) (lf 14020102025499227619436) (lf 783709901133414424)) (node (node (lf 319523) (lf 1044940129259290680) (lf 319523) (lf 319523)) (node (lf 8389353501) (lf 1044943972181000228) (lf 8389353501) (lf 8389353501)) (lf 3490079) (lf 8322023452))) (node (node (node (lf 10134560903) (lf 100063880314934) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 6789149491433807593480) (lf 101717107957927) (lf 101717107957927)) (node (lf 131957033582820) (lf 945857084065988664) (lf 131957033582820) (lf 131957033582820)) (lf 3211625)) (node (node (lf 1187977) (lf 74773166129160) (lf 1187977) (lf 1187977)) (node (lf 127008023109831) (lf 828753594659684364) (lf 127008023109831) (lf 127008023109831)) (lf 13724936103172250566740) (lf 100066497560630)) (node (node (lf 6789122479188201341064) (lf 105015708942372) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 981902380672499858) (lf 7305793440084505690132) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056383) (lf 783709903683698712)) (node (node (lf 88858040197222780681601030) (lf 945864779774967878) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 778319) (lf 909818389160345638) (lf 778319) (lf 778319)) (lf 3457327) (lf 131949717749788))) (node (node (node (lf 79790579942186610048679940) (lf 6443139136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 66524279021593) (lf 7305739390291907379208) (lf 66524279021593) (lf 66524279021593)) (node (lf 13429788191944845590604) (lf 1098997069488488516) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277173)) (node (node (lf 14161436819) (lf 105012488142856) (lf 14161436819) (lf 14161436819)) (node (lf 99740291179273090748661770) (lf 891820483057057804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577650871) (lf 10939531348)) (node (node (lf 270351) (lf 105014500868134) (lf 270351) (lf 270351)) (node (lf 135804250415315) (lf 1044953870738718740) (lf 135804250415315) (lf 135804250415315)) (lf 17249009904) (lf 83571205734424)) (node (node (lf 57728185999397) (lf 1044950569250971730) (lf 57728185999397) (lf 57728185999397)) (node (lf 1876163) (lf 9003056034351061729318) (lf 1876163) (lf 1876163)) (lf 3547567) (lf 113254932676648)))) (node (node (node (node (lf 1138823) (lf 119853210615848) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 891787497707765768) (lf 1433745) (lf 1433745)) (node (lf 16443547845) (lf 1098989367538040874) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 81000833945388945089052676) (lf 112158508318796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1441187619047669792) (lf 1044953869933412360) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175194345) (lf 134154915053676) (lf 16175194345) (lf 16175194345)) (lf 963859940119330832)) (node (node (lf 12282175639) (lf 14497079308) (lf 12282175639) (lf 12282175639)) (node (lf 5167947789) (lf 891794094777729044) (lf 5167947789) (lf 5167947789)) (lf 9445854497302812360888) (lf 79171279978512)) (node (node (lf 4362346525) (lf 127556167467050) (lf 4362346525) (lf 4362346525)) (node (lf 1126021967331868874) (lf 882806686598234148) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3375377) (lf 95661806960668))) (node (node (node (lf 4630814725) (lf 1116988373153349678) (lf 4630814725) (lf 4630814725)) (node (lf 16443138197) (lf 747672307484622856) (lf 16443138197) (lf 16443138197)) (node (lf 15503777959) (lf 972885284000137272) (lf 15503777959) (lf 15503777959)) (lf 3342685)) (node (node (lf 13892968591) (lf 1080981565830070358) (lf 13892968591) (lf 13892968591)) (node (lf 125907840311429) (lf 91262015537164) (lf 125907840311429) (lf 125907840311429)) (lf 16846315731) (lf 136350381572124)) (node (node (lf 119307280507017) (lf 909832138022010900) (lf 119307280507017) (lf 119307280507017)) (node (lf 13893214353) (lf 81371108556820) (lf 13893214353) (lf 13893214353)) (lf 1056863) (lf 1080947480969052184)) (node (node (lf 1466531) (lf 891820484734795844) (lf 1466531) (lf 1466531)) (node (lf 8389402701) (lf 1044946171204288548) (lf 8389402701) (lf 8389402701)) (lf 3260709) (lf 112158508154908))) (node (node (node (lf 13355835527) (lf 100063880413238) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 9002758780282980319240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925227) (lf 1098997068683182136) (lf 1925227) (lf 1925227)) (lf 3244397)) (node (node (lf 5570207763) (lf 74773166325768) (lf 5570207763) (lf 5570207763)) (node (lf 1035941177349128326) (lf 111055640805388) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023543) (lf 10939269178)) (node (node (lf 7969822190145161576584) (lf 108858027065380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7852433491) (lf 882786898073387028) (lf 7852433491) (lf 7852433491)) (lf 2105473) (lf 819738700702728216)) (node (node (lf 819750800901554310) (lf 1098987173548294214) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1585337444088922144) (lf 9002812839971183280166) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326259) (lf 95663149137960))) (node (node (node (lf 79174032212100) (lf 117654187327552) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416639129) (lf 828737105475076104) (lf 12416639129) (lf 12416639129)) (node (lf 7584210991) (lf 1044953874094161990) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 10182728842672787832836) (lf 105013292728332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 129206509478091) (lf 107759387836428) (lf 129206509478091) (lf 129206509478091)) (lf 13872496543863466164280) (lf 10939760724)) (node (node (lf 778255) (lf 882796792805621798) (lf 778255) (lf 778255)) (node (lf 9076798002144061571270) (lf 9003056024455457079316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227907) (lf 927825092565123096)) (node (node (lf 10920940896786378440740) (lf 127557845901416) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1892515) (lf 882806686598234154) (lf 1892515) (lf 1892515)) (lf 3293509) (lf 131948912050216))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767592) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 127556167499880) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852597349) (lf 891820483057057834) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 1006739467) (lf 136347495694400) (lf 1006739467) (lf 1006739467)) (node (lf 32439015923739) (lf 882780301003620360) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175194287) (lf 1044953874362597450) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 10182981046451145187332) (lf 12818137100) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8634004080183119200394) (lf 1044946171204288524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905775325369) (lf 13087244384)) (node (node (lf 1564833) (lf 1044940128051331110) (lf 1564833) (lf 1564833)) (node (lf 16644776150) (lf 882796790993436708) (lf 16644776150) (lf 16644776150)) (lf 3326211) (lf 83571205996568))) (node (node (node (lf 7158066364012550996100) (lf 136347764326440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284424723) (lf 1098953083653816328) (lf 32439284424723) (lf 32439284424723)) (node (lf 7449927719) (lf 9002893911361545863218) (lf 7449927719) (lf 7449927719)) (lf 3227987)) (node (node (lf 1171471) (lf 1080977167783559246) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 1098953083654602760) (lf 581699) (lf 581699)) (lf 1990771) (lf 89620398899224)) (node (node (lf 14429905047) (lf 7248535564) (lf 14429905047) (lf 14429905047)) (node (lf 1695823) (lf 81371108507668) (lf 1695823) (lf 1695823)) (lf 8389615675) (lf 1080943082922835984)) (node (node (lf 4362346513) (lf 1044940128856637490) (lf 4362346513) (lf 4362346513)) (node (lf 6510305357) (lf 891820483057057828) (lf 6510305357) (lf 6510305357)) (lf 3277077) (lf 112155286831132))) (node (node (node (lf 1105927) (lf 100062001102902) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 891787497707962376) (lf 1499191) (lf 1499191)) (node (lf 66528037642281) (lf 8560181064089500958776) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 1224996691971784716) (lf 131949717749856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1026932878448541828) (lf 108856349065228) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 68727597867123) (lf 131952334995496)) (node (node (lf 101715094446217) (lf 1044940126843371540) (lf 101715094446217) (lf 101715094446217)) (node (lf 16107798672) (lf 7305739396888977145876) (lf 16107798672) (lf 16107798672)) (lf 115457138689183988937637950) (lf 83568521183256)) (node (node (lf 1315106069256880132) (lf 1044942878508122180) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8389304349) (lf 14496399396) (lf 8389304349) (lf 8389304349)) (lf 3326247) (lf 136347495596060))) (node (node (node (lf 1122313) (lf 112156629106752) (lf 1122313) (lf 1122313)) (node (lf 66524816023607) (lf 118756382949384) (lf 66524816023607) (lf 66524816023607)) (node (lf 137454927306954) (lf 891820485607211076) (lf 137454927306954) (lf 137454927306954)) (lf 3375473)) (node (node (lf 10403094675) (lf 882810539452432392) (lf 10403094675) (lf 10403094675)) (node (lf 7046995977) (lf 891813885987192844) (lf 7046995977) (lf 7046995977)) (lf 16712130791) (lf 6442975267)) (node (node (lf 6107389979) (lf 14497079332) (lf 6107389979) (lf 6107389979)) (node (lf 7852433477) (lf 9002902902068126203924) (lf 7852433477) (lf 7852433477)) (lf 8658034801) (lf 918817891968090136)) (node (node (lf 31338833174565) (lf 1044946171204460618) (lf 31338833174565) (lf 31338833174565)) (node (lf 942187) (lf 9002839861568947552294) (lf 942187) (lf 942187)) (lf 3350935) (lf 100061195714600)))) (node (node (node (node (lf 155659) (lf 113256140750888) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 134153237332076) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315693637) (lf 1098986069003108394) (lf 7315693637) (lf 7315693637)) (lf 3539273)) (node (node (lf 13624270987) (lf 136347764326464) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 891787500258377736) (lf 1564735) (lf 1564735)) (node (lf 16040911023) (lf 1098989367538319434) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 3691192343) (lf 107758515421196) (lf 3691192343) (lf 3691192343)) (node (lf 5167996997) (lf 134154915053580) (lf 5167996997) (lf 5167996997)) (lf 136905641238713) (lf 684626312492679184)) (node (node (lf 1826971) (lf 105015306240042) (lf 1826971) (lf 1826971)) (node (lf 16644776088) (lf 91266713174052) (lf 16644776088) (lf 16644776088)) (lf 3293449) (lf 4295295004))) (node (node (node (lf 2483101701) (lf 1080959575597252654) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 7305577260705321746440) (lf 12282388627) (lf 12282388627)) (node (lf 16577798375) (lf 9002956961756329164850) (lf 16577798375) (lf 16577798375)) (lf 3359063)) (node (node (lf 5301739535) (lf 119855089664084) (lf 5301739535) (lf 5301739535)) (node (lf 1630403) (lf 882786895388639244) (lf 1630403) (lf 1630403)) (lf 7718199347) (lf 4496621596)) (node (node (lf 31338296188949) (lf 81370236092436) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040714443) (lf 7453232284685629177876) (lf 16040714443) (lf 16040714443)) (lf 138004951548122) (lf 981863890047156240)) (node (node (lf 10805772432) (lf 891817741928415288) (lf 10805772432) (lf 10805772432)) (node (lf 8389353557) (lf 107759387836452) (lf 8389353557) (lf 8389353557)) (lf 3490073) (lf 6442975260))) (node (node (node (lf 4765048839) (lf 927841585239539766) (lf 4765048839) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 74774038741000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136905372803303) (lf 909828287046959160) (lf 136905372803303) (lf 136905372803303)) (lf 3260771)) (node (node (lf 9731956873) (lf 107764958093380) (lf 9731956873) (lf 9731956873)) (node (lf 5839052807) (lf 7248052236) (lf 5839052807) (lf 5839052807)) (lf 13724936103172250681428) (lf 95668451147822)) (node (node (lf 119307817394313) (lf 105014500835364) (lf 119307817394313) (lf 119307817394313)) (node (lf 102158438020455122562727954) (lf 8560117993903508357140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105535) (lf 83571205537816)) (node (node (lf 30239724199943) (lf 1098986074036666436) (lf 30239724199943) (lf 30239724199943)) (node (lf 794719) (lf 134148204101668) (lf 794719) (lf 794719)) (lf 3309867) (lf 131948912312348))) (node (node (node (lf 1677860873) (lf 113256140750912) (lf 1677860873) (lf 1677860873)) (node (lf 35737953443865) (lf 8560090965708674318344) (lf 35737953443865) (lf 35737953443865)) (node (lf 13429788193594314408036) (lf 9002956971651933814852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506545)) (node (node (lf 14161207443) (lf 945830694914506760) (lf 14161207443) (lf 14161207443)) (node (lf 58829979623499) (lf 1044936275599491084) (lf 58829979623499) (lf 58829979623499)) (lf 16577880247) (lf 10939760704)) (node (node (lf 18143888187405) (lf 12818677796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1761367) (lf 972892978165727252) (lf 1761367) (lf 1761367)) (lf 8657969217) (lf 83569326686232)) (node (node (lf 57728185999399) (lf 1098989367538212938) (lf 57728185999399) (lf 57728185999399)) (node (lf 1892581) (lf 1044953871946678310) (lf 1892581) (lf 1892581)) (lf 3473729) (lf 100063880069160)))) (node (node (node (node (lf 1138821) (lf 136347495596072) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 747672307484426248) (lf 11745419407) (lf 11745419407)) (node (lf 6778560549) (lf 118760812396586) (lf 6778560549) (lf 6778560549)) (lf 3260747)) (node (node (lf 15944059559941) (lf 963882476886474828) (lf 15944059559941) (lf 15944059559941)) (node (lf 516143) (lf 972892977360420872) (lf 516143) (lf 516143)) (node (lf 1657395039200723052) (lf 1098993765584830546) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 734170311808974864)) (node (node (lf 5838921751) (lf 111057050353676) (lf 5838921751) (lf 5838921751)) (node (lf 5167996941) (lf 747678904554389524) (lf 5167996941) (lf 5167996941)) (lf 141303956054201) (lf 1080943082922541072)) (node (node (lf 8191210140627507527822) (lf 111063492804650) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410684874907) (lf 127550328487972) (lf 120410684874907) (lf 120410684874907)) (lf 3260685) (lf 131948911853596))) (node (node (node (lf 4630618117) (lf 927837189072076846) (lf 4630618117) (lf 4630618117)) (node (lf 16443187379) (lf 8559955857719852957704) (lf 16443187379) (lf 16443187379)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015)) (lf 3244381)) (node (node (lf 9731956871) (lf 1117024657037197396) (lf 9731956871) (lf 9731956871)) (node (lf 5704884293) (lf 1044916484389896204) (lf 5704884293) (lf 5704884293)) (lf 16443662515) (lf 13086916636)) (node (node (lf 10330428900450345598984) (lf 882786897200971796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040714383) (lf 828743699055067156) (lf 16040714383) (lf 16040714383)) (lf 1056891) (lf 819738698689249304)) (node (node (lf 352291) (lf 105015709368376) (lf 352291) (lf 352291)) (node (lf 6510256205) (lf 108858899480612) (lf 6510256205) (lf 6510256205)) (lf 3178789) (lf 112155823800348))) (node (node (node (lf 11208302727) (lf 963870382258569270) (lf 11208302727) (lf 11208302727)) (node (lf 7010591510958326464662) (lf 972868788104249352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136355080093924) (lf 9002956965054864048184) (lf 136355080093924) (lf 136355080093924)) (lf 3228009)) (node (node (lf 1319057) (lf 860268901815189512) (lf 1319057) (lf 1319057)) (node (lf 127008023044231) (lf 1044926379994693644) (lf 127008023044231) (lf 127008023044231)) (lf 16712114419) (lf 1080963977066709046)) (node (node (lf 7969714099905612644488) (lf 107764957872164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1089988771729391762) (lf 7748515297854340235284) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023663) (lf 783709906368053272)) (node (node (lf 88859811084653856798556166) (lf 1044943978019749958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827035) (lf 1044926379994726438) (lf 1827035) (lf 1827035)) (lf 3506479) (lf 136347764326428))) (node (node (node (lf 84122371432583) (lf 131948912214080) (lf 84122371432583) (lf 84122371432583)) (node (lf 11511056563710617518104) (lf 7453313342881852227592) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 13429788193594314358860) (lf 1044942872938086468) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3309941)) (node (node (lf 7748434236364146507923) (lf 74774039224328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99740291233316286277107722) (lf 909834881834975244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2039929) (lf 6443139139)) (node (node (lf 778273) (lf 860285396503117862) (lf 778273) (lf 778273)) (node (lf 135804250415303) (lf 118757188796436) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 918817892505059352)) (node (node (lf 57727112224777) (lf 115461539594322) (lf 57727112224777) (lf 57727112224777)) (node (lf 1876131) (lf 1098969576329019430) (lf 1876131) (lf 1876131)) (lf 3178821) (lf 5637668904)))) (node (node (node (node (lf 1204359) (lf 131948912312360) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 909801896485683208) (lf 1974447) (lf 1974447)) (node (lf 134155989721284) (lf 127557845188650) (lf 134155989721284) (lf 134155989721284)) (lf 3440975)) (node (node (lf 9887797105876965343236) (lf 9150666036628746534988) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1441222253865320504) (lf 118756383490056) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1974511) (lf 1099005860212736104) (lf 1974511) (lf 1974511)) (lf 1116982327450206224)) (node (node (lf 14429659287) (lf 14496292876) (lf 14429659287) (lf 14429659287)) (node (lf 59928551661581) (lf 909808493555646484) (lf 59928551661581) (lf 59928551661581)) (lf 9445854497302812229816) (lf 1116971880478474256)) (node (node (lf 6509830173) (lf 134153237332010) (lf 6509830173) (lf 6509830173)) (node (lf 999919527894007962) (lf 118759604289572) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457297) (lf 100059853537308))) (node (node (node (lf 10000343173) (lf 95665833902126) (lf 10000343173) (lf 10000343173)) (node (lf 1515669) (lf 74769609555976) (lf 1515669) (lf 1515669)) (node (lf 9076870068535266164902) (lf 8560172056890246201400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 1080983764853325914) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 125358017388738) (lf 2818867212) (lf 125358017388738) (lf 125358017388738)) (lf 16846315699) (lf 10939760668)) (node (node (lf 119309428007063) (lf 909808494965243924) (lf 119309428007063) (lf 119309428007063)) (node (lf 16107815116) (lf 1098959680723828756) (lf 16107815116) (lf 16107815116)) (lf 1007727) (lf 83571205439512)) (node (node (lf 1315073083908046852) (lf 909834883244310596) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 6510190621) (lf 111057922768932) (lf 6510190621) (lf 6510190621)) (lf 3309861) (lf 113256140750876))) (node (node (node (lf 11208417415) (lf 6442975290) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 828737101985300488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742795) (lf 1044936275868319800) (lf 7315742795) (lf 7315742795)) (lf 3260781)) (node (node (lf 3422740499) (lf 860278797419986952) (lf 3422740499) (lf 3422740499)) (node (lf 1035945575395639430) (lf 828760191729549324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147479) (lf 10939433018)) (node (node (lf 7969822190145161560200) (lf 111063492804644) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5704933397) (lf 9002893894868871446548) (lf 5704933397) (lf 5704933397)) (lf 8658067577) (lf 819738701508034584)) (node (node (lf 1035927981531652258) (lf 1098987168514957382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 876645) (lf 7231952430489609371686) (lf 876645) (lf 876645)) (lf 3424567) (lf 95663954444328))) (node (node (node (lf 83572078723204) (lf 117656066375744) (lf 83572078723204) (lf 83572078723204)) (node (lf 16711622839) (lf 9002839845076273135624) (lf 16711622839) (lf 16711622839)) (node (lf 7449927727) (lf 118760544239686) (lf 7449927727) (lf 7449927727)) (lf 3473785)) (node (node (lf 83418980732527781374738436) (lf 81370235961356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 113813212455051) (lf 1098986069003108364) (lf 113813212455051) (lf 113813212455051)) (lf 13872528070710259417144) (lf 13087244372)) (node (node (lf 86441664369572614215221262) (lf 909832139229970470) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9076798002144061571222) (lf 1098959680724369428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3252619) (lf 83569326850072)) (node (node (lf 10920940888539839889416) (lf 14497079404) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1990819) (lf 909828284765110314) (lf 1990819) (lf 1990819)) (lf 3342661) (lf 136347495432232))))) (node (node (node (node (node (lf 90119) (lf 1117004865827602472) (lf 90119) (lf 90119)) (node (lf 10994736874783047434250) (lf 127550597431391) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7047258181) (lf 909834881834975274) (lf 7047258181) (lf 7047258181)) (lf 3375433)) (node (node (lf 2885787659) (lf 8322285632) (lf 2885787659) (lf 2885787659)) (node (lf 67623924949035) (lf 9002893888271801679880) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040943823) (lf 118760812675146) (lf 16040943823) (lf 16040943823)) (lf 3539325)) (node (node (lf 10268876947) (lf 105015306240012) (lf 10268876947) (lf 10268876947)) (node (lf 8634058123378647646346) (lf 111057922768908) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 141303956283625) (lf 1117024659922944112)) (node (node (lf 1269911) (lf 105014501408806) (lf 1269911) (lf 1269911)) (node (lf 14564376728) (lf 909818389160312868) (lf 14564376728) (lf 14564376728)) (lf 3350935) (lf 9150666008041444212760))) (node (node (node (lf 1089541) (lf 819750795330633774) (lf 1089541) (lf 1089541)) (node (lf 63225878437907) (lf 666607514057605128) (lf 63225878437907) (lf 63225878437907)) (node (lf 7986798631) (lf 9002902918560800620594) (lf 7986798631) (lf 7986798631)) (lf 3277139)) (node (node (lf 1140973579) (lf 113258019946574) (lf 1140973579) (lf 1140973579)) (node (lf 614467) (lf 81366276538380) (lf 614467) (lf 614467)) (lf 7852679251) (lf 1116982327987077144)) (node (node (lf 1253401) (lf 134153237331980) (lf 1253401) (lf 1253401)) (node (lf 12322920488879339945998) (lf 1098959680723779604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8255135803) (lf 79173159223312)) (node (node (lf 6509830161) (lf 105015306715186) (lf 6509830161) (lf 6509830161)) (node (lf 8389402715) (lf 945863679390810148) (lf 8389402715) (lf 8389402715)) (lf 3293461) (lf 113254932676636))) (node (node (node (lf 2617319431) (lf 1116992771199598646) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 909801896485879816) (lf 31339772796967) (lf 31339772796967)) (node (lf 7584161833) (lf 891813888537444408) (lf 7584161833) (lf 7584161833)) (lf 3514795)) (node (node (lf 1224996691971784712) (lf 136347764326496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630279) (lf 111055640756236) (lf 1630279) (lf 1630279)) (lf 68727597867109) (lf 10939760680)) (node (node (lf 119307280490633) (lf 1044916484390510612) (lf 119307280490633) (lf 119307280490633)) (node (lf 102158438020456222141603906) (lf 7453313349478921994260) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105595) (lf 83569326489624)) (node (node (lf 1368103) (lf 1044942872669577284) (lf 1368103) (lf 1368103)) (node (lf 8389238813) (lf 134154915053604) (lf 8389238813) (lf 8389238813)) (lf 3424553) (lf 8322187292))) (node (node (node (lf 1677795335) (lf 1117004865827602496) (lf 1677795335) (lf 1677795335)) (node (lf 31339772715033) (lf 1044909887320309768) (lf 31339772715033) (lf 31339772715033)) (node (lf 68727060930667) (lf 972888583340376132) (lf 68727060930667) (lf 68727060930667)) (lf 3441009)) (node (node (lf 12013707411) (lf 882780300131205128) (lf 12013707411) (lf 12013707411)) (node (lf 180326886850568) (lf 909828284765110284) (lf 180326886850568) (lf 180326886850568)) (lf 16712130775) (lf 10939531328)) (node (node (lf 14698111123) (lf 14496292900) (lf 14698111123) (lf 14698111123)) (node (lf 5704818709) (lf 972888580119150612) (lf 5704818709) (lf 5704818709)) (lf 8658034785) (lf 927825091357048856)) (node (node (lf 22542605918217) (lf 111063493083210) (lf 22542605918217) (lf 22542605918217)) (node (lf 942147) (lf 8560172046994641551398) (lf 942147) (lf 942147)) (lf 3375425) (lf 100062001020968)))) (node (node (node (node (lf 548883) (lf 117653516222504) (lf 548883) (lf 548883)) (node (lf 61026049810471) (lf 134148204101727) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315693605) (lf 909835981346619434) (lf 7315693605) (lf 7315693605)) (lf 3162443)) (node (node (lf 13624369291) (lf 981896874993287244) (lf 13624369291) (lf 13624369291)) (node (lf 532543) (lf 972888579313844232) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 118761349546066) (lf 16040714415) (lf 16040714415)) (lf 3506559)) (node (node (lf 5838675991) (lf 108864469516300) (lf 5838675991) (lf 5838675991)) (node (lf 59928551710789) (lf 127550597431308) (lf 59928551710789) (lf 59928551710789)) (lf 136905641107641) (lf 684626314640162832)) (node (node (lf 1237135) (lf 105015708942378) (lf 1237135) (lf 1237135)) (node (lf 1794139) (lf 1098969576328445988) (lf 1794139) (lf 1794139)) (lf 3178765) (lf 112155286634524))) (node (node (node (lf 4630585349) (lf 95665833639982) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 7453151213295266594824) (lf 16308953267) (lf 16308953267)) (node (lf 15638257863) (lf 1098997068280528946) (lf 15638257863) (lf 15638257863)) (lf 3424599)) (node (node (lf 3154239499) (lf 131948912312404) (lf 3154239499) (lf 3154239499)) (node (lf 1663171) (lf 891794094777597964) (lf 1663171) (lf 1663171)) (lf 16577896691) (lf 100066497314844)) (node (node (lf 31337759285257) (lf 860278798225293332) (lf 31337759285257) (lf 31337759285257)) (node (lf 13893197967) (lf 8560036929110215540756) (lf 13893197967) (lf 13893197967)) (lf 70926889558125) (lf 1080943082923098128)) (node (node (lf 1335331) (lf 118760075100216) (lf 1335331) (lf 1335331)) (node (lf 6107602973) (lf 1098986069003108388) (lf 6107602973) (lf 6107602973)) (lf 3490077) (lf 131948912050204))) (node (node (node (lf 79187223900077411688054791) (lf 100062001266742) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 93696104730989123407855638) (lf 1098953083654012936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117024664621465828) (lf 9002920936257845018680) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309923)) (node (node (lf 1187983) (lf 14497079391) (lf 1187983) (lf 1187983)) (node (lf 56630687883271) (lf 134148203511820) (lf 56630687883271) (lf 56630687883271)) (lf 13724918087124272316500) (lf 100066497347638)) (node (node (lf 119309428072601) (lf 12818137124) (lf 119309428072601) (lf 119309428072601)) (node (lf 133605361377491) (lf 828743702544842772) (lf 133605361377491) (lf 133605361377491)) (lf 2056439) (lf 783709902341521432)) (node (node (lf 56628540203047) (lf 1098986069003329604) (lf 56628540203047) (lf 56628540203047)) (node (lf 778331) (lf 801731996492840998) (lf 778331) (lf 778331)) (lf 3359023) (lf 136347495694364))) (node (node (node (lf 2751602697) (lf 113258019799104) (lf 2751602697) (lf 2751602697)) (node (lf 66524816023593) (lf 9002812823478508863496) (lf 66524816023593) (lf 66524816023593)) (node (lf 13429734148749317144652) (lf 1044953873959944260) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539313)) (node (node (lf 12013756563) (lf 118760074706952) (lf 12013756563) (lf 12013756563)) (node (lf 99740291233317385855918146) (lf 101162317971468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16577781975) (lf 112155823800355)) (node (node (lf 1946329101) (lf 134153237332004) (lf 1946329101) (lf 1946329101)) (node (lf 12618104422856248573974) (lf 8560235087493820203028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8657838145) (lf 1080947480969347096)) (node (node (lf 57727112241161) (lf 118761350226002) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925349) (lf 118758396756006) (lf 1925349) (lf 1925349)) (lf 3506497) (lf 6442926120)))) (node (node (node (node (lf 1204357) (lf 8322187304) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 828737101985054728) (lf 16040452263) (lf 16040452263)) (node (lf 16443580645) (lf 1044946171204288554) (lf 16443580645) (lf 16443580645)) (lf 3293515)) (node (node (lf 42333143965709) (lf 981896875395989580) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564855) (lf 8560235080896750436360) (lf 1564855) (lf 1564855)) (node (lf 1657395039200723048) (lf 127557845221480) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 819744752043212816)) (node (node (lf 10268893331) (lf 115461539381260) (lf 10268893331) (lf 10268893331)) (node (lf 59928551710733) (lf 828743699055018004) (lf 59928551710733) (lf 59928551710733)) (lf 136904835801273) (lf 819734300642836496)) (node (node (lf 2214830105) (lf 111057050353706) (lf 2214830105) (lf 2214830105)) (node (lf 138003407855771) (lf 1044932977064558628) (lf 138003407855771) (lf 138003407855771)) (lf 3293453) (lf 136347495235612))) (node (node (node (lf 2483200005) (lf 95663954755630) (lf 2483200005) (lf 2483200005)) (node (lf 1466517) (lf 666607518889443336) (lf 1466517) (lf 1466517)) (node (lf 16577781959) (lf 7453367412465659838520) (lf 16577781959) (lf 16577781959)) (lf 3277149)) (node (node (lf 11745222795) (lf 131949717749844) (lf 11745222795) (lf 11745222795)) (node (lf 6778691653) (lf 81371108376588) (lf 6778691653) (lf 6778691653)) (lf 16577880275) (lf 10939531292)) (node (node (lf 119307280507029) (lf 891817739512496148) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781650092016033906830) (lf 882786895388819476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1056887) (lf 83567178907672)) (node (node (lf 417827) (lf 1098979471933562936) (lf 417827) (lf 417827)) (node (lf 8389402709) (lf 1098987168514752548) (lf 8389402709) (lf 8389402709)) (lf 3195173) (lf 981896874993221660))) (node (node (node (lf 13355786375) (lf 1080963973644025910) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925158) (lf 8560036922513145774088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136355549880550) (lf 1044953873154637880) (lf 136355549880550) (lf 136355549880550)) (lf 3342697)) (node (node (lf 1204243) (lf 666607518017028104) (lf 1204243) (lf 1204243)) (node (lf 1035945575865442498) (lf 91266713174028) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712114405) (lf 1116992774085738550)) (node (node (lf 7969822190145161576596) (lf 107758515421220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1089990970752647314) (lf 972885281584218132) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023615) (lf 819738699360550936)) (node (node (lf 88859811120682653817520134) (lf 108864469827654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1827031) (lf 1098969576328478758) (lf 1827031) (lf 1827031)) (lf 3162419) (lf 95661806960680))) (node (node (node (lf 684626317392527492) (lf 136347495596096) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11511308769138242404392) (lf 972878683709046792) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1957999) (lf 9003056050843736145988) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1220629) (lf 1098983321566609416) (lf 1220629) (lf 1220629)) (node (lf 99740291233317385788735498) (lf 118760409694220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 66528306077753) (lf 13087014996)) (node (node (lf 221207) (lf 860288695038050342) (lf 221207) (lf 221207)) (node (lf 135804116164807) (lf 1098997066267262996) (lf 135804116164807) (lf 135804116164807)) (lf 3187075) (lf 918817893310365720)) (node (node (lf 57728185999369) (lf 115455969452114) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925351) (lf 909824986230177834) (lf 1925351) (lf 1925351)) (lf 3227973) (lf 117653516058664)))) (node (node (node (node (lf 1335431) (lf 136347495694376) (lf 1335431) (lf 1335431)) (node (lf 1974417) (lf 118756382703624) (lf 1974417) (lf 1974417)) (node (lf 1892455) (lf 14496399402) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 9887797112474236461066) (lf 113256140800078) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11806492703664705568800) (lf 1098997065461956616) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 17248952553) (lf 89619862355984)) (node (node (lf 12282159251) (lf 127556167467020) (lf 12282159251) (lf 12282159251)) (node (lf 7315496973) (lf 945837291111481364) (lf 7315496973) (lf 7315496973)) (lf 9187586568371679461560) (lf 819734303461523472)) (node (node (lf 2214797329) (lf 882810542271004722) (lf 2214797329) (lf 2214797329)) (node (lf 1126021967331868826) (lf 1044936275599491108) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490065) (lf 100061195714588))) (node (node (node (lf 13221568645) (lf 100061195747382) (lf 13221568645) (lf 13221568645)) (node (lf 2007225) (lf 801715503818375176) (lf 2007225) (lf 2007225)) (node (lf 1908841) (lf 882806689282687032) (lf 1908841) (lf 1908841)) (lf 3375457)) (node (node (lf 1187857) (lf 1117012562409160794) (lf 1187857) (lf 1187857)) (node (lf 112163408068740) (lf 97859890610188) (lf 112163408068740) (lf 112163408068740)) (lf 16309182643) (lf 13087244316)) (node (node (lf 88520954912905) (lf 945837291984273428) (lf 88520954912905) (lf 88520954912905)) (node (lf 13826097296) (lf 7748434233061047418900) (lf 13826097296) (lf 13826097296)) (lf 974959) (lf 819738698689347608)) (node (node (lf 1315106069458231330) (lf 945863686705791044) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8389402653) (lf 1098989367538040868) (lf 8389402653) (lf 8389402653)) (lf 3326245) (lf 119852807913500))) (node (node (node (lf 13355901063) (lf 6443139130) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 882780298319052808) (lf 1515577) (lf 1515577)) (node (lf 7315742763) (lf 9003056044246666379320) (lf 7315742763) (lf 7315742763)) (lf 3309933)) (node (node (lf 3422773267) (lf 105012487602184) (lf 3422773267) (lf 3422773267)) (node (lf 7047012421) (lf 97863783038988) (lf 7047012421) (lf 7047012421)) (lf 8121147447) (lf 136350381572154)) (node (node (lf 1946378251) (lf 111057050353700) (lf 1946378251) (lf 1946378251)) (node (lf 64327135158341) (lf 972886381095862292) (lf 64327135158341) (lf 64327135158341)) (lf 8658067569) (lf 9150404799263056248856)) (node (node (lf 1035923583015338118) (lf 945866985240674378) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 942181) (lf 972878685722312742) (lf 942181) (lf 942181)) (lf 3277113) (lf 100059853537320))) (node (node (node (lf 83572548509830) (lf 1080983764853276736) (lf 83572548509830) (lf 83572548509830)) (node (lf 136901614297241) (lf 7748515291257270468616) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449731119) (lf 1098997069622706246) (lf 7449731119) (lf 7449731119)) (lf 3539321)) (node (node (lf 10182981046451145187346) (lf 12818087948) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129207314784459) (lf 1044943972181000204) (lf 129207314784459) (lf 129207314784459)) (lf 13872528070710125199416) (lf 1117010366271782998)) (node (node (lf 1319067) (lf 909818390569893926) (lf 1319067) (lf 1319067)) (node (lf 9076798002144061472918) (lf 91262283989028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3285391) (lf 1080947480969510936)) (node (node (lf 10920940896786378440712) (lf 14496399455) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8929278100447367282850) (lf 118759604289578) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439) (lf 8322023464))))) (node (node (node (node (node (lf 155655) (lf 112158508154920) (lf 155655) (lf 155655)) (node (lf 10994736881380117200906) (lf 1099005865245966440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7047258149) (lf 1044942872669356074) (lf 7047258149) (lf 7047258149)) (lf 3424585)) (node (node (lf 5033271307) (lf 1117024657037197376) (lf 5033271307) (lf 5033271307)) (node (lf 11585104751532957909018) (lf 972886380290555912) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040943791) (lf 1098997069891141706) (lf 16040943791) (lf 16040943791)) (lf 3359103)) (node (node (lf 10268876933) (lf 105015708942348) (lf 10268876933) (lf 10268876933)) (node (lf 8634058124478159274122) (lf 127557845188620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 141303956283609) (lf 136350381604984)) (node (node (lf 1269903) (lf 1098983323579875366) (lf 1269903) (lf 1269903)) (node (lf 136354006220952) (lf 118758396182564) (lf 136354006220952) (lf 136354006220952)) (lf 3408135) (lf 1080947481775046680))) (node (node (node (lf 872488965) (lf 95663149285422) (lf 872488965) (lf 872488965)) (node (lf 11289920815357227327522) (lf 6789068426640514777096) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6912794663) (lf 909824988512075826) (lf 6912794663) (lf 6912794663)) (lf 3293523)) (node (node (lf 1140973575) (lf 117654187327572) (lf 1140973575) (lf 1140973575)) (node (lf 680003) (lf 747678904554258444) (lf 680003) (lf 680003)) (lf 7852679219) (lf 89620399226904)) (node (node (lf 13745439023113) (lf 134148203995148) (lf 13745439023113) (lf 13745439023113)) (node (lf 12322920488879339913230) (lf 747678904822841364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16846315739) (lf 918813495263854608)) (node (node (lf 6510092321) (lf 882810542673657912) (lf 6510092321) (lf 6510092321)) (node (lf 6510305309) (lf 118760409694244) (lf 6510305309) (lf 6510305309)) (lf 3326229) (lf 5637668892))) (node (node (node (lf 4764803079) (lf 100063880151094) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 118756382900232) (lf 30239992635415) (lf 30239992635415)) (node (lf 8121032745) (lf 9002902921859335503928) (lf 8121032745) (lf 8121032745)) (lf 3162467)) (node (node (lf 1224996691971768328) (lf 105012488036360) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 5839118407) (lf 14495809548) (lf 5839118407) (lf 5839118407)) (lf 68727597867093) (lf 8322048040)) (node (node (lf 119309428007061) (lf 105013293449236) (lf 119309428007061) (lf 119309428007061)) (node (lf 102157552558725185994768402) (lf 7748461254658811691028) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2105591) (lf 1080947480969150488)) (node (node (lf 30239724216359) (lf 107764958199876) (lf 30239724216359) (lf 30239724216359)) (node (lf 12839492374438240485452) (lf 127550597431332) (lf 12839492374438240485452) (lf 12839492374438240485452)) (lf 3522857) (lf 119853210615836))) (node (node (node (lf 1140924421) (lf 112158508154944) (lf 1140924421) (lf 1140924421)) (node (lf 66524279136297) (lf 74774038790152) (lf 66524279136297) (lf 66524279136297)) (node (lf 68727060930661) (lf 909834884116725828) (lf 68727060930661) (lf 68727060930661)) (lf 3457393)) (node (node (lf 14161191059) (lf 891817738707189768) (lf 14161191059) (lf 14161191059)) (node (lf 180326886834184) (lf 945857082320945164) (lf 180326886834184) (lf 180326886834184)) (lf 16712130743) (lf 6442999872)) (node (node (lf 14698111115) (lf 127556167467044) (lf 14698111115) (lf 14698111115)) (node (lf 7852433429) (lf 909808495837659156) (lf 7852433429) (lf 7852433429)) (lf 8658034753) (lf 83568521379864)) (node (node (lf 57727112241189) (lf 111057922941002) (lf 57727112241189) (lf 57727112241189)) (node (lf 942115) (lf 972886382303821862) (lf 942115) (lf 942115)) (lf 3408193) (lf 1080963973643681832)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6443139112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 666607512983797768) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852564549) (lf 1044943972181000234) (lf 7852564549) (lf 7852564549)) (lf 3195211)) (node (node (lf 111061010333835) (lf 112156629172300) (lf 111061010333835) (lf 111061010333835)) (node (lf 516155) (lf 8560199052099731406856) (lf 516155) (lf 516155)) (node (lf 1974385) (lf 1098997070428012626) (lf 1974385) (lf 1974385)) (lf 89620398759960)) (node (node (lf 3691175943) (lf 108858027065356) (lf 3691175943) (lf 3691175943)) (node (lf 42336231399437) (lf 1099005860212703244) (lf 42336231399437) (lf 42336231399437)) (lf 141303956185305) (lf 79169132396560)) (node (node (lf 1564823) (lf 107764957872170) (lf 1564823) (lf 1564823)) (node (lf 6107586635) (lf 101158828195876) (lf 6107586635) (lf 6107586635)) (lf 3195149) (lf 5637472284))) (node (node (node (lf 1409392645) (lf 918829987938271278) (lf 1409392645) (lf 1409392645)) (node (lf 1089971177395601554) (lf 7748299118475156291592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15638257831) (lf 9003056040948131495986) (lf 15638257831) (lf 15638257831)) (lf 3473751)) (node (node (lf 3154239495) (lf 136347495694420) (lf 3154239495) (lf 3154239495)) (node (lf 1728707) (lf 909808493555515404) (lf 1728707) (lf 1728707)) (lf 16846332147) (lf 10939269148)) (node (node (lf 84626873552489231146975240) (lf 860288693830090772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040714439) (lf 747678909252026388) (lf 16040714439) (lf 16040714439)) (lf 8389566573) (lf 79173159485456)) (node (node (lf 303139) (lf 122610043519032) (lf 303139) (lf 303139)) (node (lf 6107537437) (lf 118760543928356) (lf 6107537437) (lf 6107537437)) (lf 3359007) (lf 136347495432220))) (node (node (node (lf 9597689991) (lf 1116992771199762486) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407757334) (lf 747672307753074696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117024664621465828) (lf 972892980581646392) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342691)) (node (node (lf 10805715081) (lf 105012487356424) (lf 10805715081) (lf 10805715081)) (node (lf 98531217821735768159698950) (lf 801731996492808204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13724936101522781798484) (lf 100066497396790)) (node (node (lf 119309428007049) (lf 105015306240036) (lf 119309428007049) (lf 119309428007049)) (node (lf 1089990970954113218) (lf 9002839851673342902292) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056431) (lf 7600842268271616311320)) (node (node (lf 56628003266567) (lf 909835982755938374) (lf 56628003266567) (lf 56628003266567)) (node (lf 778327) (lf 828753594659717158) (lf 778327) (lf 778327)) (lf 3440943) (lf 8322285596))) (node (node (node (lf 2751668233) (lf 119852807913536) (lf 2751668233) (lf 2751668233)) (node (lf 66524816023577) (lf 7231952413996934955016) (lf 66524816023577) (lf 66524816023577)) (node (lf 13429788193594314408012) (lf 118760410021956) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178869)) (node (node (lf 14161240211) (lf 1044940126038065160) (lf 14161240211) (lf 14161240211)) (node (lf 99739700883462732043010058) (lf 1098979471933243404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781943) (lf 6443139107)) (node (node (lf 10477894764999764770828) (lf 134148203995172) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119311441748167) (lf 9002956945263654748180) (lf 119311441748167) (lf 119311441748167)) (lf 17249018097) (lf 1116976278525181976)) (node (node (lf 31338833158153) (lf 1044950575089516626) (lf 31338833158153) (lf 31338833158153)) (node (lf 1990885) (lf 1044926380263669798) (lf 1990885) (lf 1990885)) (lf 3522881) (lf 112155286831144)))) (node (node (node (node (lf 1335429) (lf 117654187327528) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 882780298318807048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15638241477) (lf 111057922768938) (lf 15638241477) (lf 15638241477)) (lf 3342667)) (node (node (lf 9887580933094851559428) (lf 1080976068271931468) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564847) (lf 9002956938666584981512) (lf 1564847) (lf 1564847)) (node (lf 1657395039200706664) (lf 1099005866923688040) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 89619861864464)) (node (node (lf 10268893319) (lf 115455096930316) (lf 10268893319) (lf 10268893319)) (node (lf 7315497029) (lf 882786895388770324) (lf 7315497029) (lf 7315497029)) (lf 9445854497302812360920) (lf 79169132494864)) (node (node (lf 2214830097) (lf 14497079338) (lf 2214830097) (lf 2214830097)) (node (lf 138003407790235) (lf 1098976173398310948) (lf 138003407790235) (lf 138003407790235)) (lf 3326221) (lf 8321826844))) (node (node (node (lf 4630683653) (lf 1080959575597416494) (lf 4630683653) (lf 4630683653)) (node (lf 2007219) (lf 9002677715489687502856) (lf 2007219) (lf 2007219)) (node (lf 16577781927) (lf 7748515317645549535288) (lf 16577781927) (lf 16577781927)) (lf 3293533)) (node (node (lf 11745222791) (lf 136347764326484) (lf 11745222791) (lf 11745222791)) (node (lf 97926681115943859833552900) (lf 1098959680723648524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577880243) (lf 13087014940)) (node (node (lf 101715094462601) (lf 891794096455729172) (lf 101715094462601) (lf 101715094462601)) (node (lf 16174932173) (lf 909808493555695636) (lf 16174932173) (lf 16174932173)) (lf 1056879) (lf 83569326391320)) (node (node (lf 1368227) (lf 891820491177246788) (lf 1368227) (lf 1368227)) (node (lf 6510256157) (lf 118760812396580) (lf 6510256157) (lf 6510256157)) (lf 3227941) (lf 112156629106716))) (node (node (node (lf 11208351879) (lf 1116992771199860790) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 747672312182259720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136355549880548) (lf 118759604715576) (lf 136355549880548) (lf 136355549880548)) (lf 3178861)) (node (node (lf 3422724115) (lf 105012487553032) (lf 3422724115) (lf 3422724115)) (node (lf 963883583311200390) (lf 1098969576328445964) (lf 963883583311200390) (lf 963883583311200390)) (lf 136355885498596) (lf 100066497888310)) (node (node (lf 7969822186296669536392) (lf 108864469516324) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5704933445) (lf 8560172037099036901396) (lf 5704933445) (lf 5704933445)) (lf 9445859000902036996286) (lf 7527091320773662916632)) (node (node (lf 127005875364007) (lf 108858899685446) (lf 127005875364007) (lf 127005875364007)) (node (lf 1827023) (lf 801732000385220646) (lf 1827023) (lf 1827023)) (lf 3309875) (lf 927837185984806952))) (node (node (node (lf 684626317392527492) (lf 8322187328) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11511308765289750265880) (lf 8560117987306438590472) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7584211023) (lf 1098986069003436100) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 46731190542357) (lf 1098953083654496264) (lf 46731190542357) (lf 46731190542357)) (node (lf 120410416455883) (lf 1044942872669356044) (lf 120410416455883) (lf 120410416455883)) (lf 13872528070710259515496) (lf 136350381572180)) (node (node (lf 188431) (lf 882810541465698342) (lf 188431) (lf 188431)) (node (lf 118211661586583) (lf 1044916484659019796) (lf 118211661586583) (lf 118211661586583)) (lf 3219847) (lf 918817895189413912)) (node (node (lf 10920724715757726105608) (lf 1098993765584724050) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1990887) (lf 1098976173398310954) (lf 1990887) (lf 1990887)) (lf 3260741) (lf 6442975272)))) (node (node (node (node (lf 1204363) (lf 8322285608) (lf 1204363) (lf 1204363)) (node (lf 16107552912) (lf 1044909887320064008) (lf 16107552912) (lf 16107552912)) (node (lf 7047274567) (lf 972878686527619122) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 9887797112474035109892) (lf 963883576398102606) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1441222253865320480) (lf 1044909887589253128) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1974505) (lf 819744752580083736)) (node (node (lf 14429642899) (lf 127550328922124) (lf 14429642899) (lf 14429642899)) (node (lf 13758980293) (lf 118757188206612) (lf 13758980293) (lf 13758980293)) (lf 9445854497302006923448) (lf 79170474868752)) (node (node (lf 4362346521) (lf 882803389875388466) (lf 4362346521) (lf 4362346521)) (node (lf 1126021967331803290) (lf 101162317971492) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522833) (lf 100062001020956))) (node (node (node (lf 13221666949) (lf 918834384642506806) (lf 13221666949) (lf 13221666949)) (node (lf 2007189) (lf 828737101985251336) (lf 2007189) (lf 2007189)) (node (lf 66527500754985) (lf 9002893914660080746552) (lf 66527500754985) (lf 66527500754985)) (lf 3440993)) (node (node (lf 9346855575561) (lf 119855089713242) (lf 9346855575561) (lf 9346855575561)) (node (lf 1026932878448541828) (lf 101158828146700) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9224480056519836713138) (lf 4496818216)) (node (node (lf 101715631349909) (lf 118760074805268) (lf 101715631349909) (lf 101715631349909)) (node (lf 131955221430416) (lf 9002812830075578630164) (lf 131955221430416) (lf 131955221430416)) (lf 974943) (lf 83567179005976)) (node (node (lf 10773348921001831055364) (lf 945863680263340100) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8389304397) (lf 1098993765584617508) (lf 8389304397) (lf 8389304397)) (lf 3162407) (lf 6443139100))) (node (node (node (lf 13356032135) (lf 131948912312378) (lf 13356032135) (lf 13356032135)) (node (lf 35737953558569) (lf 891787497708011528) (lf 35737953558569) (lf 35737953558569)) (node (lf 7181262891) (lf 1098979471933669432) (lf 7181262891) (lf 7181262891)) (lf 3342701)) (node (node (lf 5570453523) (lf 860285394489851912) (lf 5570453523) (lf 5570453523)) (node (lf 4765294601) (lf 1098976173398310924) (lf 4765294601) (lf 4765294601)) (lf 7986667575) (lf 10939433024)) (node (node (lf 3959660571) (lf 115461539381284) (lf 3959660571) (lf 3959660571)) (node (lf 46734814781461) (lf 8560181044298291658772) (lf 46734814781461) (lf 46734814781461)) (lf 8658067553) (lf 819738703387082776)) (node (node (lf 1035927981061849222) (lf 945866978798223434) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 876647) (lf 8560118003799113007142) (lf 876647) (lf 876647)) (lf 3359035) (lf 918834384642424872))) (node (node (node (lf 83572548509828) (lf 119855089664064) (lf 83572548509828) (lf 83572548509828)) (node (lf 16711622809) (lf 972885280778911752) (lf 16711622809) (lf 16711622809)) (node (lf 16175194347) (lf 1044943972449714246) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 10182981044251920580612) (lf 6375637004) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 120410282221707) (lf 1098987168514752524) (lf 120410282221707) (lf 120410282221707)) (lf 136905775554777) (lf 131952334995552)) (node (node (lf 1319063) (lf 945860936248999974) (lf 1319063) (lf 1319063)) (node (lf 9076798001593970114710) (lf 801731996492808228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443) (lf 1080947480969609240)) (node (node (lf 10920940896786378424328) (lf 134154915668084) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1876069) (lf 1044936275599491114) (lf 1876069) (lf 1876069)) (lf 3211591) (lf 112155823800360))))))
set_option maxRecDepth 524288 in
private def p19912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6615582d885ab0aac16a42d785560b5a181c2ad06050c16156830486ab0abc1aa437987aa0de21cec3d307390e6e1e9839a873f0f4c1cf4d1384fa344a66fc29519bd345601f8cb68bb718fc2d4c6790b51171633c85c4816f19e42ed40b5816e02d40114d13852a139c08c825686a70abc1a94d0786d20d846344845835205423f4cd07174a0d6c58b43d987960f62160c03d058111fe240847f07f91dbe14a811904a51d7631f86778cf219da39ec75d0ede1cfc131873c8edf09bc13487dc8ebb09c4133826d0ea90d4e25e83528e931d743a4435381e20d4a0bec17d030a05423aec75d04d609843f4475d8ff6099442247498eba1d2412f876e9a23039c1aa4d0f9a16343602981de9a1710dc2198556845306d41144d09855e039c1a94d0786ca0d5c58e4d05855e0d4a2c5c63b0b15340e0d4815880f700ec0a2807a9a030aac21682d899ff06dc21781da998b12542e6ccc50b9933f605482108b0b1094254824907d207542c2864e98f306cc0428206960b2c1463682e118c12c1617182df18f12bce5798b0506162be2582c31115e72c1418b8af299f715342a2851e99f300cc6794cf782fa06140a94cf388160ada2fcc63b0bf133860be818502b1336e06c803506c23334653c5a301fd169631d85a48b4f178c2d34c9d862e0c64510452b87ea0fdc295468187da0fbc295457b887215ea32cc5610539190e206845d0366021467882050c3333042d9460d811208122eac67f0ba9056e0ad8411081a31da0adcbab08122eb20abc15702fe056a126c291049917261468c9c8b7f17942c4c6890b99160608d81588afb1254662861883bb06dc0ee457b836e329a2bac4790929149623c81c7042114862f6851d8c8a190a0b1c52502c60a1a15fc03f057d0af61f482bd08e10fc61b480d702010f9e1358265107d070620381c086ef16d41bac6810b1100860108c55082e30e420a8c5719b62ba217dc5210a8e14720e1cce50b6d06fe1718c388043008453a8ae9004e2ff43068c5907fe2e6c62b81f308ba328c2db857b0cb20206297831d08e100863068c5907e60fc41f783eb135a06fc00c801f00420f841f384a5094e313c60f8b9b18ae2ba40188ce10b6615d42df85c901022f7411781e7048607540258c4105b60ddc1ba82588043315c5cd81bf0c1a10f420d802103850af632b867f0c8d070e1ff8c4915d2070c5ee80810b9215d42d98cf0810306fc5fe845d035e020400c83f307d6081410481dc838706fc574803117fa117421e860d083606bc00c801307fe0fc41f5842103ce328c2d985750c8e0fa41518c4105b20bec15e41bf8c1a31640df83f307e22e6c2c08c39007a008c67b8cf3169200d462b81af07fe070c2dc857d0ce233d267bc4a5094e313c0788c1e99eb14bc1b384ce99e72ff45cd81af0c1a31640df83f307e2160461c803d0046039460f84a701aa0ffc62b8cf30b6615d42ea82290486039c6278647054e0fac22e83e90842077c5ee4cf395d233c60d78031038533ae22d846c8b0316040df83f107d60b7462082d906522ba41878c488b032e6c01c82a1035e183462c8ceb00762d2466885f90b0216ec6664ceb973600e40df860d18b20ffc1f983f1004633ac677c5f90b0216ec676c03919b133ae1508cd1056e2d241ae80e7189d33a622e846c837f06fc5cd803115d1339633a8658837f33940298bdd03620ffc5cd81e7037d33965cd801b008601546208c570b6615d432385bf00a62f740d8841f0546183462c83ff07e60fbc0f381d504862ff422e83e9094e08bc60f460d9736106461c80390542315c1ff83f107d60b741718c4114ea015416c832306523124186845b19ca2ff422d808905e2328c30684450aea195c2364ce786362ba2672c5b30aea183420c8c390542105462a83f107d63394624830d05ba0b8c6208a7500aa0b6419182f1010e2ba2672c4191872105462a83f107d60b741718c4114ea0ca402a82d899c715f433884ce99c306bc1ff81c299b72e6c0188c59035e0ffc0e1831b05420ffc2dd85810bf2336a66fc4f10246095a66ec0d100f1336e1b182b699b306bc0e14cd78c1a19fc2f9402198ae116c152841918b20ffc1f780810042007c57483150a5e038c32b85750c1a0bcc1c6838f06aa313a66ac019002601e2669c60d0cfe16ca668c40f006e0da415b4ccf86c203640804ccd8822070a665c1010b4716e4239c6610b4501fe306867f0b1901f603f801100f911be280850f0aad0f6e23983db08dd038e22d831108e1038607180e1032533262ea867f0cdd331e1eb848d0669170e08c827902a116162c285c28c0318ec3004cc58d12198a661c67f0c190b0e15482c28bfb15d42fe4cb7855232da660c67f0b9132fe15482bc8ca3046c0c946258afa18922bbc5770ca117fe2bb85fe997b18542e54cb5805a00ac0138025196232d265dc4710c1a19fc32b4cb98aba125265bc419058518562c08614996b2b04659c2a9058132c65608417159132be33f85be995b19042cdc6690b35047e08f8121004532ae08b8115004532a605480c4994f017c0ef429f851a0a7a61acca718960c6c61a4ca7862a0c3c61e4ca586c60d5c6294a8785ba0b8c5434ca3835e06fa650c05700b6064a64fcc9f1942009c0158aa49943327c5128031141d327e014802f006a284264ec1a70539) (ReplayFast.packedGroup 6 0x236c4a580351b2a252c65181ef1b6b08f44ba4da3929600d46c989770826368c2dd8cd89b47252c20980350bf20adc4c1c31713092606151841f0b5d0afe6da897712960afc4c184071b4600d466c85bb0b4a25fc6db810106ce26044c34db7920205b46d14981847a106415489809b6b24044a582bf1306101c6d1803519b216ec2fc82a1130a0d943304da3925a08ec6d144c98b72192c2644da3847e252c15f898312ea07c42a58555130e146427a87fa93030afc4c1894b11b607cc07a818f030625d40a88da2857f252c6ca82bf1302261a26bc4b109ad26064c08453882a142426b83f708a50afe4a582bf006a33644b9c5b90c96128c33389848947129c251897292ff036406b897f1b6225ca6d9c417057536c614a8daf81e212f41174dad882e36ae01e82c289470a5425184a5045e03c44bf42bf920224b44c2894b047e261c208852f057d36a601f8398857f25c44a583d7057e34424b8c45d12e1369e2c8809a857f0c6c4bb8417057d369614b8d889b4704b439f42bf86120c6c15f89769b43356404f4d9f810a027a2c8c5910b6d367607f85a30381366e01a80ff0b46328a6ccc36f1a11365e32585b89b2b10344c24d9388320aa26c8c0ff08e616e466c4d8f894e13326afc0bd1abd363620b82a89b170a5c0688d89893e087a6c3c295052e361602981d89a7f0a3c2918646818715ac0d180c2897734fc65144b7897612da6aac035037518be0588d548c3b02ac317862b0c3a18f419385371afd0dde1bb8ca29a33346414e4d8382be148c1434d8189de096a6bfc1a507b120561de88149afb0ec41d688b0999b110c6664d7b82460dfa075c0ef01d6064a6bccc8516120c3c6374d77888a0b926bac3b907760ecc3e24d7387620bca68bc06b1ab9179e2f085e688af069c68b445588aa0fac22b4d71834a32b665680c49adf01140ea4d6d8c3a19026b5c005013d35a6091837c9a8b0bfc0b3839e8c37351430d4d67808a108433f4d4f864e0c9420f8d4f05e535962cb85fa8b9715e42e54051807601440114d63807a32fa6b0c5a90bd20a726afc48f043d0de61bf837902360e2a2e6c4790a4a17342494d5d821604ca344c44500da1a226adc4711ab3165c32f4d5789d2155a6aac47d064912de25b85569aa711f41074d518bda14741ec4d4f8c2a160a6a6c36d1a9716cc66c428982be148c1444d49883232ca328c3d50ca1351e30486409a8b18b41a54d4380d603126a0ccf90925176e0d2806b07b2176c0994d3f8b7a17ea656ccad07b134f614e85ab026534ee05883269a730b1c26f8113069534de08c82569a1f11dc6874d358152030e14f8d19018534ce08c82589a6310bc697c05303b934b621781dc9a57053c03e4d298ac20a7a693c4770649349603680c49a4710e41554d21881a347e1eb8d11838611c224bcd110649124624b8537092134760cc8d1b8ad60a7a68cc59d0bd9345e2b6829e9a230ba41904d0f81560c92686c64d092933f623b82c7064d19b62f7866c99f332a41ec45ab8b5617b267ac2c705c933ce028807899b71114666c477092932a628e866a8ceb19d4062474981a201f2346c47d04211a2e2178d0c8d13031433a84948d0f06340ac4683995a0312028c04f00a2064a33fc5790b0519e60bd86488ceb167c3364075803201d2338c0ab018916160d885848cd306dc6874667881233d2040c4090101198618d8cf88cb30a4c67e464f8e7a1d22322c28d0cb118ee0d78cda8c3f0a84679460d88be18322f8c035199907060d781c087e300dc1f841bb835e06ea107c293041d081e0d98206840b06cc10242f5854a0bd2148c1a31951093e148824e83ab06c40ea41d38362074a0e8c1b103a10846149821085e30a94178424b8522092a0dec1af0379089e0da8226853b0a3414e429b851a0a6a14cc28d05310ade15082b686930a9c1a442cf85460b3a1a2c2a706890d1e1538346864b0f4419245ef8be217ba2e3c5f10b8d167e2f8859e82f719140bd45ad8c8a16b22f1c6450c3d1676322859c8b5719142d5400f8bc6003a2dec5e30b79165e2f185968bb3178c2ec45798c7615e231bc63b0c6d165631d85948c4f18ec313464d8cd2199a30ec6690c39182633486088ba319a42e8462d8cf218b2303c6790c0d178634185e08c8f1a24323457f8d1215fa315c6890c55177e34485de8c97198433846358cc218d22eec6610bb918ce33a86328c2319d430845918cea16422d7c67f0b5d0db633f836c8c4319fc31045438d16150a324c68d0a85191e343854287d3192c1f445b18c920fa22d7c64707d1161e32783e88b0719341f4417b8b6205ea2bfc5af02f501362c3804c801f160c00745798afe003a2b9c579001d0db62b9800e850f0a3c1434289851e0a221a5c3cf06d90c9e1e8832685df0a9417742f3854a0bca176c2a505d90b06153834a85530aa41604d0d836e3432157c2af1a2117262b685c899a30a8466843d7881a33c20b1c28f02c50afe15482be8733105c6594351807e32fa10bc297042d0cd61eb8334860f0f4c1cc42bb85520aea156c2ad060d095614a825484b30a5412c425b852a096a1a7c2af069d077e0db81de83b706dc0ed41e1836e078216dc2af06a107660db81d885570aac16d437f87aa0dfa1bec3d506f90dee1ea837a84a70a541294257852a095a117c1b9045d)) (q (ReplayFast.packedGroup 6 0x3642d380ff025a08c455f42f1884235ba032c4a501b20a9c03281ed03e62ae455e8acb03be06d41218229157617542ec845d0cde161c21f84cc80cb129406c806501fe168423986210b720d240e0809186d60aac1708ac280cb12940328b09158e37046514065824a129406c80650c4219bc6dd84cc801f03641ff83eb004a00440078acd144607cc0488adf0956328c2d9862106920dac15582e115fd024606c8acd03e6236c1188aee801f03641ff8025054e003c5e58aa303e62f2c0d78091154501961a4836b0709003e06c8025001e29341eb85bb0b4a05b4080400f87fe0fac01280111566003c18a8bbd12060b845da400f81b20a9c37682e1176a0b641948323177a021c22d82f10c2e169c007806501fd2ace06c8025054e06bc0f980918122328a4bac31505e10e1e1708c24812316ec2d280ff00ca02443ff42c987fe2acc1648c9b1792325c5878aa107ae25d406c802507ae16ec2d280ff024a04b462e838506d60d242558231185d0b2625282c9192a2f040d78dc10be10b2606c83ed07fe0fac012801300220b245e38a9f161a37a425280d9004a004c008834905820dac1c682ab060a31fc6448047010e379a164c4a501b20fb41ff83eb054e0e1c6588a1f035e37a41a482c106d60e34155830515fa2c0c164838309e6116c6e483e89bd318a42d385bd01fe01bc6514de7835e129406c82a706da003c2d0866f0c5203fc2668349024a379a1c3cde91492129406c8387069218843378666870f37a425280d9054e0dac1558bb1008e37ac37682c9070e0b041c683051772021c22d867e870f18a431085a70cde03fc2668125070d37ae06c831517720c141c683850582049431485a701fd37a625280d9035e18ec2f881250b6616e4310864b069213346f3c36b070f13cc1c34ab396ee2de45908ab31bcb12941eb85b90c96378e29784ce9af725d42f84cbb89e235ea481c3ed07d60ca416c801906052326043845b062a32ec1784851806200ac50b483d882600e465143f187e22422412c411094e328c3cec2290baa16ca1f8c8fd05d6241447c890301ae2324209803905420d943ce8907047a0fc4492479d857e06c41458295052e09140f1883d104a21046518283041608042dd85790f3a214402481991a5215fc2f243f1882600e415f81b10be2129c2dd85b90b4a17e432583f1056e0f142674de181be3782668c42d19a1378625582c09bbf260c3244277848a09da6eec5ef0cf93756325865a9b7f159c14e4cd186520b52175c2eb11f93316194833e85d70bac2098411046e272a175c23511f2331448482eb057e00e40f18ca30b7616e432585a51b620a5448e891501b20d7c07f81251232334449284a50e7a1332668c125052a14243274cc5921208d447c82bf007236c40d88915120e08cc49285f1094a0d8406c89b78b6616ec2dc86210b4a192c1608ccf0762133a4b9c045025a01c2259c21d08a10bae11a88f9121200e415082bf0842079c6d881c10b6616ec2fc84b306d2334417182dd0c420afc0d88915119e243406c84a500aa16bc1a482c106d60bac16b8329122112ce01c82bf03ce07042dd85a51b620a5448a892501b20d7c25982e301fe08bc4678125002a006c4b9492d852e087a480c45d0101239e1c782f291c7070c23642bf857e238c14a82971ba5238e15f88e711c6240415f892d136d239e4738901857e361c6df8a031b7e376c6ea891d081a23bc0158901061226641eb80850b6616ec2db8cc10b2a3394102809b08da11c423c855d198a19626edc45d1331375e6eb865c9bb3014c03b4dd78b2a371a6eac2bf1b7e259c49689571b0e0b8446b49b785c226da6e9c1db07d607640088cb291cf239c15f4dd1806a3674469497189623412480c2bf120225c26e7c5090899373606b80d9129e36c44af4dc5810a263a4e1c9c3080e10144a949c39386104c4b3497192e2371415f4dcb81be0db203bc03b028a01da427c25f109d372632584cc91cf0b8c4734dc5925a37144e189d31b0e0b7c4774dc7810a026a6e2cdc511ce238e6c388e291cf24b416e8d8711cd371649682e105c626da4b8c2bf052a0a5c4b883eb03b5370e01581c09b83365c3334dbf92020afa6dec2950c9d367601580291251261e1fa830292e325c415f49858822328a4c1c3d1016205ea4bfc0d71b3925ee19180bd091e0cfa4bbc411140d02462d985bb06da1694048810092eb189c2dd4971852a0a5c161801103b1252e2bc85ba925b0a5414b843900be0782480c295052e33fa46dc035025a3672251c40d19b2070c07142bf857e25dc4a589010062128c2d985bb0b6e330c2ca8ce511b60c2418f898512f610344b880e3010e35cc04f48db857e25dc46d83511259128e4a5890107ae261215fc98311b624b415f836312fd0afe4a580390826236c49682bf056e17ec2fb85bd0c96328c11d823f12ea261c13684a3099936ee279838a9b73021c6cac5bb0b2a027a4bfc23f130d25ce068807691b725cc46d8367130d236e4b9897f129600d446d836512ee10641548d950b76169407c816d120136de1b7845f80aa0aaa044c08908be0bca46dc23d11b536d6043809e91b725cc4ba812d11b6364c1b289769b470dbc1c24973929606bc6d189870be2368c4b989869b4725fc4a580351b46236c6ca85bb0b4a03fc0968db49b2b) (q (ReplayFast.packedGroup 6 0x388e0d385218ada0f6429084569c4319b468d4e1f9c12067c0cc873698cf06140c6808f195505d60ba828695e72bcc189831d0632319a27ccddd09f117862f08d829c03012c0ea44db89b619e229fc53f1c0138562b38e149c3b02ac05488308f53067c0ca870e874b0e943d44e1b834e0f623aec56509b61d7270cc0f106a937ee0258dfa9c2f0c1c0b44ab1963e00c45584e158ab62212709c03109f938466208c5505ba30e2707c56b053919ee33d82e49c1b039c084424b8216092a705c5650ace2202059c0b300c12f9e023804517cd38260d3819b03421cd2218c43105a921fe3d883a710fd35b63b581950f5512fe65584bf004511ce13784728c8b0b1c32283d89a7b10a422846459ada34ea316c199053912fe0828150845b09e4116434d869a12fa239c10d09b6067c2b386451a7a17a4316867708e534fe69f85e499db12246764ce798ae339c61c4e0784c60282702c2b3187508b61168d368a6b2ec416f8ba889fb103465144f989fa14d427c4e0383361c3a30dc0b102260b1c26f861a9c0302dc126425b8246096a5b8c22f0481186e30d832696bb2d545ae82dd16e137fe1cf830702ca3412582c56907b12a1e5828a8697470b8c1708ba29bfb00e415b4c3581da064a572cc3515da2b841868ae49bf7109c1674df98246096263dcc6f05ba31ea63fca9f18e60b7c63f44978a3a178c1ec8171092d37de0cc86449beb00c46fa8dc6813b00c404e8df58b22328a6f9c51508a9334e66982f28edb09c43b64df180b6077a3f3c7470ff209843f34def973228fc1718b9c9bdb2ffc52d82e317f137ae62d8a7905c630f269ec19f1a7937a602f81dc950f2a645438a7e80eb004c03a4d47948e2e9c16f8bae8cf7351c1ec46098c1219ea6a8c1a71aa1318e17082e318c535462b685c99aa217226f3c4f519311d763ae83d89bcb14341c540a189ba13ea04ec0a100020272680c0551a01378602a82d89b930404005809e9b0f035c6654cf1805633c22dfc1a30b7d25ce0f4897292ff00d44bf4d17833a345a69ac1a31a6919a66c3866892f7104c4bd4dc38062328a6bec035194526de01989b68fff00cc3ff49838526260a694c3a71af91496149852485e307b4178485180722142330c1991a5118361508660836706cc3064dbb88260d944bd4d97810a11741024d6989e235a26bdc4290856155a13bc1e304ed1b0e22384410d85359602e82d69aa710c416c4d2380b2064a2dfc2990b7e1962686c27b03b526c615f81e703c626c2678c1e506ef0ddc03847098332068c0cf870899df18cc3114ced890a0ff24bdc03912f5332e25382288c3300d46658ca2859b0b343df45f1835e17c430c860c8c0318042dd401f803e0ab2658c361099932a66cb8ca281ff00d407f4c7983e6370a5dec3b1176b0ef44544bb3843a0cf25b0c2b71aca027a0e9c421008a07b40e94b1980763372587c01519652c0e0a28748958702ac6b84abb81a20d0255ac40719e12ace1c78de0955f104c6764aad8fe609843f14aa38ae618442ec475d8eba13ea07dc5a701f5286e20c8a0f807e32ca4dbc30f056d25ee67782b692eb0f4c3e288ab074e22c2473c5950b760f5a25dc03909760ada3ffc319056d1bb60588d528ce7189c14e466f99521252314c56b0535189e68685ea8baf02f41a0459380aa0b5a239c34b05c213ea166c7c5039f0e943de416380be348a088c56f0a3d02be043831311cd01362d780850366330463c8205054e18841b682c10692044405781cf059a058c2f0804c87ff11cc2c942b98c4e175a007c00f057501960d785f0801f00f401f82b108320ae420b800f002600941ad80648593116c18a85d905920c0e043831501350196032835916f101960328359146d0b2e0a6813b032501961f683ff00ca0b2c1ac830285970b2c1ac8b7a85970b2c1ac8b2485970c5422d808703e6328c2d985bb0b6e330c2ca8ce50bb2026c164c97b08d901961ac8ab6801f0fb41ff83eb004a004c00882a70592003c03282cb156a2a9455b81af094a18a42d986210ce62abc22d85af083e2ab4155836b0cdd19ce182838d068a0b841b582ab155918a60f983ff19450b2e1f683ff07d618a45bd8b2305960b845b042cb83e6129416c82ab06460dac65186730b662d9c31082cb060919ce04381f3194616cc6618313071e0bba314c3eb0c522c9425282e116320b64155890306460dac58d85d90c261894337c38f06890c0e5b4830306520b845b1462983e60c743ff45d9810e116c4ba42cb871a0d12032c3ff146a289451b8de5141d003e1f683ff07d60094009801101b2003c25280650bb2292c50882cb0c4219bc52584a50ccd0b2e153834905820dac1c682ab060a290c522841f010e116c18a86ed059619fa2ecc4a501b2176431482c1071a0c141c78a1a8c5306bc6bd45d9894a176431486210b7a19bc0e08447099917662ec84a501b20d24160836b071a0aac1828a8b1522021c54d82cb1bcd17662528dc107ad01961ff83eb00ca17640f98ca30ce616ea2ecc3ff07d61764339c5a5136d176633984a5099a13cc2ec86290b4e26de0b68cce91b7117463c45d9894a03641a4836b05560e0c21f45a185c22eca21fc2e1175d02461708c7a80cb129406c8065012207cc4db8ca2812310fc048425184a2077a048c4a501b218a40488348887f) (ReplayFast.packedGroup 6 0xf5c32185b30b76083466085d5040e04ac4e5804d001a269c11d893101ae332c12481cb038e15e435586bf0d8e05ac14c852d1a7d003622e83d70b66330410385b719ca16e42ee85bb0b2a1754321820b041a103401881e30019013609589cb12a624244e383d70b6610344c7845d0062371415f81b1052a26746d782351d4a26f449882a7094a0d844a5804c801b11741418285094e0914114800d000e036c2c28275012e06640ca8272812f025c0d1879a8257263c4e3845d121237144a983d70b66330410385b719ca16e42ee85d5057e190c105820d081a00c40d888cb05160a5411b823f047a267449889a705060a1406b81e3048a08a41f284a906da012413a816b0256168a13ac17b0bda192413a88471a3611aa13ac5610ab609d2752c2951b5e08d44de80d9126119e625486789a030ca46804ea3881a238c709461b88fa186a71fc45d08e122463d98891077a223a6aacd591b3d19fe0d8867e995310446548e3e994f03641b082c1894a0b0259ecca7167e0d7459e4ca786d20d7c615413180d604c22f7c23719bd059e21682d482cb059c0b245318bde14c2342cd55006a035c65345ef8d0a17bc14f4ea1885a117a74fc41905753a764e48d9311e505960b280229063086441845278a4e14a41fe4e9b8b7a384a74cce8b02da184c31a83c892830d9c4a04e9785da18c63188cee9d2b15bc27285169d2736644fa4e8f88ba3442745c3d1079a3a2a113c4a7044d33be1e683cb1d1d0d161e683cf094a0d121e3c3cd079e12941ac83c719de0d121e3c3cd079614bc1ac83c69d23006c6824e8f8a5e0f1a176c3d1079a116c1764e8d83e235f2745c08705dd3a260b683c8868f0f341e780d9068d3a1e1778631998618c2742c4ab0451340e1ab897a80e701cc6814d2588b60bca33ec3811cf118be058862e8b8f071c05081f90b8e19f2650c29509ce155a601c05f1a492e8e272851883c332840f04a439806301c1708a5c8a6b290c5d185349a4b10e416c4a439492290416e8a42897313b41be44b5897212d42ab4ba586b22e92257c42f03bd12b625784ad0aad26be0d18d248d1b02c434649ad935e26b40c945c98ad6069c2e44d6189c613841fe4d17834609846b08d169a33068c68c4e8384fe1152740c27d1a6501fe181807f0bb139fe0d180691a3334640624cf999f215d26bfc5691afd39f629e84949cf70afc4b181e713f139e6272837c9cef11e405486889ceb0b5421884350aad32461ab8363192139ce0db82169ce3016416b4e6b83460a7a2c8ce130b22367a713c5631c4d18be23e862f1cd60842737c11902a1168e01a8ca30b4603e2720ce4118e9124e23b84929cdb015403c424d9026110440841758bd2179405b85df02ea0932714c5631c5139ae2f185d28207104c1af80d91b3503f6081800301f9398e2168450929706bc0f28045129606ea63ecc9705c231f2721c26b04be1d6a70ac5690abe22224b9c02912e5382e2098e429bf3159470a47a9833a1ea26f4c5631c1534ee23e8d3a845b13ac116486589e237e2424c4391bd1173614985cc907f398c424883f10c9212612f826d109120fe133883e8247048c1c2466f8cde2c126a9cc551736079c5ee432f865e354a5f1cbe303e207ac5c34be39782078c5f5486f97c6079c5d044298852105c22841fd83fa17142f447a790e21e9c1d3886e8b5704cc2d5829883bb014c0ee4e698c6617d21d7c3af077622a2733c08d072605a2720cc9106be2de258ecb1d1c822c9258ec35d06d22c72732c26d0f01396613187e290af396412f826d10ad14960588524886710cc0ed4853908609943b547ef8216043442947df943e07ac50947418e821fbc13087de9cc720143f782630fbd39867318b9f1cc2292a731ce631cc2078c52b4e6394f207945f04e6183de07a45c54e5f9532294c0f38a4694c7190c5314e499c922fbc5e381e5153d39267248a4b03ce295a724c1f31c91124e2498d1a9cbb28541718ae09cb7124c14c4e599106099c4214e578fee1f94131881c9cab069c0cd878a9ca701bc0994a1994320b7450f48b3888e111445944938cda124a54bc36306ae2a5a728cac903ca2b4a727c1ef03ca2f8a33fc04b0cfd393650981e7143d392e56481ed15712e165dc81ed170939265c581ed178d391e5a08b4f06ba2d1a5c4c407193529565c48a51149228e40f58a3e94a329440f881e314a929465288a769713391c0fa81e903de2e22723ce45170207b45ce4e4583e607945ef4e43881610145e34d87880e10342098c7283bb10cc0ee4a5183ce2942629cd8706d20d7c6294d87987e0d8461b4bd59b0e2f52517ce43145228bc1ae8a369c87390c1b4835f152d390e542836114f939061af8bbe899f129c2674a4f94ca079c5274e3f894a133a71ecba5162e0d845d64e3b888a189a678c04519e138e653a8b9b03ca2f7271bc38b0706046c1bf489b888e111444d4e359c6a07b40f98b7c9c6b2e4c0f28bd2995732ac0ac4e19897a3862719c035145138c60d48e089c5f104c6fa4d5b88ba02146ad809a9c5b102c0ad4d6d9c3e35b2337c5690cdd189e2b586271a3922361d3888c9c1305440ab811b070535b67048d6c89f3159c27c829c9c5703ac16d4e29960a11043374e2788821252712c4071be9124e2b5849281cb03940844afd85be2bf26a0c5691a81)))) (q (q (ReplayFast.packedGroup 6 0x1584365869908e61a6a544c69f0d9e1b5c34a85610d9529ae0dc8a6b14922a845198a89081a129c06b82a30cfd37160dc81b704f60952380c01d002e087403c46ff9c461bfc38086291b0f110c2354d798bd619342908445126135de5a581e71629357624f83f31ab905ae10e816b1339357e0dc81b704f21dba6aec3f908a1293e0db8a3b9c6a293c51d45ab833e16aa6abc1eb1725354e12d82809a9b0afc4b381eb12a1352e5e781e717fd34e656881e715d5062e0c4818a926311e44984585834216124d7c0ab135d294669c8a508adb15b470d4d4181da08ba0e6c40f039934fe2038e8c80e7045c0394d3b8ada385205ac61d0412148405a4d3983de39121d7c3c1075d16662b38e068a6f068c2cc859b0b1217ac32c85370539303e60786d49a3f082410f46d98db2057c3574d1b8a461b624a5c02b129534661f983f9096533e60198d9e8d93178c69d45218a4208643644be397c6354a664c1e9170d19f608d867c8d931b2410d85208d9314843648340998f02ac68c4c6597c2316c0f38b9e98a72f740f38c549887111461ac19f04d619ca361c6c3088a1c12619c26d088619ca607c06d15c52eae0db86f58dea39345084b1f831a085a365c26b1cfd1b2605c848d1ce514863658b1f0a421b2258fc6c9034e1b2a580cd1d0d592bd6243821695c7159c68c49ff86de058a4fdc1ed03e62e1a283c4ff0a0e155a241c48303b927e6271843a93db00f403c47a390ce0ef43d149cb8d8a01b434e48bf875a0f0c1db88be832f066c0cc81970e41205640788150f1d271e1c58d688ce715ac33949bd846e14624d6c37f0709269e1708c3293432bac16e8ae2933b034452a499794e20b7453b470385be0b8c62146fb846a344a35ec2e3181d1ace27382588c3b1acc30e86bd0d671acc37d83b70e05254e1e88952931f177c6c182210481258e0cf8e0e8d070694341464588fa19124a9c47d1bbd24fe2b08d18926315ac24a45e78bce360a0c5c18b0aad246666484cc84ab139c12a4903835e00c40438d4c8977104c25d430d9af20c34632831515e90c361868902921300ac20688e31945240e18d8b0091db15342a2851a919b109c70048cb88ee38a237ace4b03e6394235bc4771a811ace1e183bd0de9187635983b50d6d0b1e163861d1a7122f605c8cc68f1b1e3440048b5877a1e2a44dc5570722108a304c60905c9201e26a82fa900b201412c478d8f1a0ef44034805886a13c422f480394060c6c48e47bd888e19ea1d1c3a307760ecc3de47c1811a0ab23c2c43509ca117a009c31f00251db63e088ad077a22d2227c44f163d1b1e25883548d7f154c2a4851e8d57361c7058bab08022ea233ccde719291926043809a8c331fdc13187e48b472b240b68b20801f003c65f437b823613941c0837a8b0f2c1431f86071aed1616222856919f1096e278825a8a5b0ca46b244b78652300a236c0d10685108e25a8354850b0794709428387ee0fbc2264227893e1152009c90306520b0c0088013130e0b620dec32905b1064624f834281bf0c246b140dd89ce3a02024c2611ab900260c48009134236c42a8839d0306152c4f682bf031e064414a8555046e08d4118896313fe24fc4d6851b082200d41ac80d903c632a46cd861907620ef406e88bc8013258c15f81830312063c0c88049047626b40f18245047e27fc2088009009a00fc0de85b3195e1754665800701be07544f684211c1a27e46c681588093246449f8963006a002402688cd057e0a2c14a8227007a23b40f281bb0b6633044fd8997010a190c46d820d0091089e48c8963127e00d414b89fb07ae10342dd85b70b2a33944cb8085044e0c246748d5f013509a605e821e844f258c48c83d70b66330446682bf05160a54042864311b608341138e7b0091089e004804d082e0b0a004c00913f507361b187fe81bb09bc1344009856203744ff8009134236c4175823912c627b418d893f06be25ea004c9971232258c04280330636117406e89ff0816233415f818f03220a2c0c181891a96330446d8d9705060a14105820d07ae347c2dd85b70b2a339404f809b08da08f40cb855d0d1226b4122800881bb265c4b18039096e0d744f68db11342129c20582a1057e06c4466828b08ba33642d985bb0b6e33042ea85af0b2a339421181cd1996089c00580dd050a08140e489190636367c0048470839b0afc0e68d97123112de25b831b123112de4bd896287ab0f546ab4171896e08ba063c35708261ffa060c0c102e2031a235c5630bd217ac33b864d1cfa13ea227c3671789109605580c283ff17140ff43e598a6391a1b0ce19197509d606f8e8484e7037c41241dd8aa6077412c426984d2210426388468493102c202840f1935091e44d88050882200a103c26d0ed9072e3c2826b110d05ae1fc83f3089d04ae6b4884910c9047614a811d186a036e2738256809300c40dd85bb0b6633040d88d9705060a1410580490446092412381cb0af21aac2068031037616dc67285bb0b2a1b1c06d8095032e33a40bd855d0c91036e18e809a80931e243f5831d001300c40dd85b31982365c105845d081a16dc67285d5195e16f40d88df519d2065c2ae80db03aa002402486790b0d036e1f084250452192406d817a812f16dc6728900809b0a5414582bf119606c44a9898f1212271c6e2803108ba) (ReplayFast.packedGroup 6 0x1b2c17182dd14551b2e51482e116a113ae27784eb01fd1b1623982408d872f045d382dd175d1b0663f8c6315060b7454546bd94861b0435e8a5e8d830b7416f8a648d7704d40a081928d73397457546b58a9a151428c4137829204dc0c946b18272052c0c946458faa1fc432287f48d5f043c1bf46ad805e16942ca8dc8889b36540dd442b8d660964215844c8d5315441cf4649882235f20e1c1c301f116c6206841116f514de01886488a4b116c6694461905221ac2928842801b021400643ff872e0e5623082ac853b0e540c541fd83fa0a721f4c537135d0e3e043816d005e027c1ff80fc8583021c2ed41658812116c152838f094a16c41f486110c4a0b02047c16505fe023a353cabf02da2c5229bc25f038e14da352c2950232064a351c565034a01b43de46a1820a041c05a469f882637f234ec05b00ae064a34dc86506a51a6634c8b6f06c62d4a34cc35706b22d6a0e7c0ab08ee1a2202ec1cf00b9141e0e785068d2f073c44d4423839e108a237c1cf08dd0b2e0e782ca82e3073c0b8411d839e047234ac1cf1c5512d60e784b4895b073c2564693839e39d20f0c1cf03c11a460e78cf28d1f073c650467f839e35ea075c1cf01d501460e780508ceb073c6854669839e19a2070c1cf01c1155e0e785568327073c0c940038016000c04d455b81a2156a317c49f1d0518760e3862e8bdf369c55a45db87ae00c46d345bf87ee0fbc2284583848a09d22bcc515028e0a022adc14300f90b06692800b0581133e20884ce8a4f101401b82b68a43129c33344db842e087a1e9c26d109d073e1e981cf12e90f4e1e988bf09b60e841d587ce89b70f4c45f87c9076a1f1a0e7c3d309b6073c3df44db87a62ef2244c489076e2232244c7b507421eca242c5530a92122424284730a3513164d88d4c8987157c2ed44bf847a17ba239c4d509a603fa1a4c0d906be0d2200bc01708e61aa223fc31d1d1e384a239c6c507861b021fec4790ce5017602e8d2285871034678429190d620a4421861b10f108462a985490a31083633a8e26841710bc22842038c3a149a0b2c61d02c9080630e8d608393187465541b98c3a319a0d6c61d097d05d630e8cec80a31874028411f8c3a11fa087c61d023d008e30e802281ff18741fe40f98a5e0f6a00ec0351b21005e00b823d003a090c00b81c9037206dc10682810476049407f8b8d17b22b5c5f98b31006a0f5c06b85bb0b4a05b407c40ff803a090c00b820d0502049412e81c90a4206b40db820b05221b7c37b86f90db61a4435885670536137426284c30a4617a42f28175016e16242ef80d7049e0a240bb810f0402080c108847b0b0616942bc80ff005e2ae2148c3670417005c11d81c9036e082c597420d802e083413f82910d761ac41da86b485230a4435183c30d4d0a4607b86f9077a1bc2106c017039206dc11d8b2f1662082e5898aa7164e025c1eb401d802e007413f801d002e072427981b9036e371411d823d0d3e1ab4148820b09b62dfc589820d1719007600b81c90586007411e823b04150b0e0e48017047a08ec148401d802e097400e86e908e617942ef85ed036e06e436a825b0dfa0f3c2908293058600c46af86a5021a067c1eb87070d721b742dd815f051216540bd80a90d36371c10e84690e090b0e00b801d03920b0a239c62905321c140d1821d0d350b0e0db81b916fe1b5411d823d1abe1ae45898b8d0d4a083606b84a7081203dc48c8cca803b005c0e481b7003a08ec11e86d70522082c26d8b8d098e1b4200ec0170392148410481b9036e096c00e821f091e08ec11e8d5f0522082c18e820d07122e1a105c1b9036e2ae45678aa704162b5a148c1b9036e2e2c5eb8b2f17e6082e06b820b00c908360dc81b7081a0f5c2d985b70baa33946748bcd17aa2c9a105c4a70f3905ae23e85be803b087400b825d0415005e0db801702d6083200bc1c9037200740db801704aa0a44161867f0ab607bc34784db08e51a3e00e81b7002e01e452b467f843a1b4c3678d791601156e0e48521041206dc34a821f0e0201b451c44db881a00c41eb85bb0b6e1b5c35686cf0d9a165467286610bca177c14484db017a08746e384690da5136e29082090d2a136c10f42c3852206dc0dc8255039214841048b81179e2b445f0840d058602f41eb85b70d5a087c67284db812a0fce2478ce8858706dc5688b8117c2239c2ad429183920fcc0db80170522136c5c08bcf15a22f8401888e70585156e0db8b8100622f3c1f980170587371c184831b05862f6a26dc29104be1a5c0db8d19133911ce03c8a12852302f4106c01d002e01e40db8d5d14a9082e37f86eb0d5e0ef437241c98416357429081c7041206e400e81b707f2087c0688a551c92293c5d5823b047a021464f820d0d9e096c13d8d5f039108362908a4f041a06dc52a823d0476071c1488d5f04f600741fc81b7037214840e38a4f041a0a4412d81c98556293c22e8521039206e43618a6b03ca01bc5ca8bc916422ec434786a70d4a129c26280d70cfd0a463568e3b0da5082e6ae8521038e06dc3808a55149e0974106820b043a0a446af827f0d9e303c34a429184ba148414981b9036e2a2412d827b05221b8435086eb0dd21b6468d83cf021a1ea42ad84da8523148438482990bda167434984730d3a272c14846938a421a4c036829088e7)) (q (ReplayFast.packedGroup 6 0x1ba4148880b0fb61e440af84df0226068c2b08292858f388c16342638d36098a1e9c3d310191a6e3cd826d04be1e8219ec9bd067a07a44cb8ad0867b1a6c24f821d07ca26f419e878d06522b9234dc49f091e0c2435c869b137a0cdc56882590d821af45298534937b127c52a469b893e1a6c36c833704b22b4235cc49f091e37ac18486b914aa37bc751845d1bd91c3e39283bd0e1d269e2758d32932f21941c146b3963e1aca381c6c1063a1b621f2c9a70e06265a1b8c35307c909be1b88696837f127c0df856f04de095427389bc84df28e424f8a55021209bc1da82649473127c52a8a39043a2a2c3828741076a1fdc3f285611a2d14c62b0853095f7388c45a4af180d61cfa575c45d09dd2b5e1948af2946328c41b48a9c95171c5c6a887188da31b445a08363169d1f363e68a14934f30ec4d38a6e837f06fc3278865071207a20dfc49f071606fa471c06b198d1d2e40f8d510ff91a4e3a58319062e2bb20f4c1e9093e086c4248a868a9730ec53781f317310c3610d884883d307a42b7849f0a3e33ec2a5880709ca138c2b78a870d260ca454541e9893e087447181e915ae0cf43c68a8706520c3256bc8e3093e07a419b8ad104b22a1a568ce5704c60edc40648e3893e06fa3a5cc3d063a2b82277c40d11c633620e1c40d0386328a137c74b09de09ba12ccc0304b1135e20c84d6959f35945434aad86420d0a553c183031e0562545c54d09c2047a529c45d1d451a1e0c0868680bb10b402e4a4f8a36105469e4823942a2bac0f98abe886b208c71c425990ca0b546b2843504b107a60f48a4f14a51f7e24687de83d307ac0f48a98949f07d40f48bea837f29d40df8c548dfb1bf40f88a4e887f10fc52347df8172085a34dc7df03ea07a456944d18d3636ba265c06f14f10f7626883dd0995293e0f78a989047208c5274a89965207945134a6b9c9e2e8225cc57b1be239e2090c12b03b221240ed81210971297e2978a7894af105c7314a4f9992291a522c7a7074222fc3d543a1917e0ed41d04a4398da25ec5e04707963a38f21d7c3af0f7d12062088c9a81db1d0c66c40e981d203b221dc4810875152e2aa854b0a3d1a6634c83670e0d28e651c873e904315542a585188e8f20843a340eb853a03aa51ccd510e89261e0b68d6a8db71a3c36d4841920e0c6c4d9474380721d0a410c4471472221a3a3ca390ff11b7619489871bc113be135825f0ebd09be36e874a840f13bc69741cb83961d1c13787f88397081c0e543ed87ea0fb422847a988e6146a3acc0330f511d0e0188035155515162a685450a2d1d063f98d51101d09963a18759108209943b3409d880e02721f3c3e70e8109be13788209473111422087fa8f0f0ef43c34a2b956200bc56341b3836632f40444a29881a38fa4a9c56b19b5155e21b85568b8f099c2e34903854a240a149c29312a5158e2b18ccc9447108c4d8c9b1077e1f3a50cc42313621efa509cc7106ce2d5208fc017023d0f4e1e9884104ce21d23eec2791a650b1e38b87dd0fea0b1c3f847579a8209021f3c3e70ead27ee4428863077e21c2138c27113f51c1e1ad86d718d509c6383826b04e2220a4fdc7f7103a09bc3a249cb84c22132406c8131cb21fca076c0ed03251d0e55687428ec70c0c6ac8cea8eaf1d8c12f87568fc7013418b831912411ebe40688090fc6186c3ec475984d6097c3ac479b8f5e099c3cd47cd94de0c6c53c474b8f9a1dc236ec6dd0e9526c61e083c5116126761e187908de322643db83c3111d047e08f86f085830c541604867876a219a3dcc7f50fe21f7430d87d4884735d43dc4061821e0dbc03040eb81d6108a3dcc891076a0edc3dc4975877224661d98876916f08846c143d587aa155a457ce5f13f62fac0f28bc091371624346488d9bae33a22b3c567053521ee08381050045048e11b812301b5213e15f884f03d2078c46b484f857e23840f28950900b212440245ef806217ba423c31d15dd208e0f781e314a519d60e281db057e19d23f5cd651092360416a46a983121aa23dec3b90f791f4e11f83f08f9b1ff413288468f9321b4423887b0c3620b23cbc10b0b5504263a287f704c21f92070c0e1021112261db83b50f2d0eb61d18895111e0eb43db43a3874612223e1c3c10f211ef61e287908f6b00e455f47a9806e2a923cec4ed08751e265ed8b9903ce30ea3b4c1eb03e22e0a3b2cd39157d0dde015837684c71e543c482630f150e861d087c88e9b364c28c4709970a2912383ce650ed51c062b785170aaa1c02382c81f1c461ff2380c56f0a2e3a542a686928dff300c16a8d651b011bf65e081f5148d024654d809119291be63f587fd04c6208a37bc4eb1a6d07860be8e6f03c11bc623180fe8dd7060c0c7815085f30be423146e98fda148c40f44fb8ac613ea372c40f082638b45e541e1885e07820d6c107035903ce118823b01e5146e2a985490a350806100851680eb1ac403a46e198f632521d2c3bd07491b7e3aa87690e9a186c3b244b5896a341202ec05d05551a7634e81d8869f37fc1a746d98db228641718afc8dbb09843f546db8cea077a36ccaf115ee0b8450b46d786ca1a621eac3d509da03fa36acaff15f60b7c511434d84060d32369c0eb1a091b461b28367187d1b3e45788b7077a1f0a366c7d3076a1f32365c6cb16ae28cc16f8b5e8d97) (q (ReplayFast.packedGroup 6 0x6b674f8351197e0aec00a83ef16e1066e0f481f503de221c56440b3814206a406880b31cde09341c140b3811e02cc1a8821d08aa0344050819b14aa15ec29a83e503de07c41e9883f05662a020cdc08f01660d44050821d03360f4c1d9883e83371154075878d1c0a1d02059c0d1014238c2047c1a9011e034405083f90335023e1b9813503360e04123821901a20ce406680a103520874165843d1aba059c67f80b3020e06b4161808f109e1f0435d42c38f5e0b0c3fd42cb86e6066c1c082470432034419c80a1059629540b181db07ee342418483e50a6a07bc0f88a951a062a02165c38104321ebc10c821d05950dce0cd83810432034419c80a1035221140be86eb022a1a7410e8373072b16fc2848b7086e7086452a83728337091c19c80cd014206a41c1819b04b21a9465d80ef81de0c820cdc19b056b1b5c1e9419b843a115412380d1067202840cd8a5518060f920cdc21d08aa091c06883390142049405e819b07ca03ac5428c3b17be29dc5ce82b519e1091e06880a10352091c1ca83f98df639ba1cac24701a2028410e83950b7e36a42848845022a2dc21cac0d1048e08640d480a105360ce41c083738e0a186c1da87ae8597186c161ce551516388c2b4864485372954427869d03b605f41f58a0e848f08640688339014206a41c18e09048e093611a8cde848f02840d48e09141e0fac10e845503b629540cd86d707f1028613f80a08407021c69240a1847a028209dc39506410286050821d08aa053c12e8125017a033407582cb057e23bc50182c312cd03ae126861d15161d1c2e487f4814308c4050821d04ba086421b80eb14461e8c43140eb8c3a091c38283b90fe902860a7821906720974050827903b20c2410e8455017a1b343c58de9137a0fe437a8e49147602142ed86e90a5e171a050c14f035208641c181890276087405080b304f215c407540a1843a1154050841b00360064021814f002e0e0c19c814704ba049405e837306de0b4c2b881690406062c23a829b049206fc372870685370934367876d1bd211ac713829b0cd621c424b8868814300440a781a9043204ec0a38cb307d6028405985c303b502860a7821906720c2410e825d058a2a143f586cd1bd21e2c4de83f90f3e158c22380a11bba159a3c5c21d08aa02f40cd878b0dea392451d852f010a176c374478f86a609021afcb2d17d20d7c5f2424d916609321b0c36119bd1b5e4d886d68337203c40488130f1e20440cd88ca87670ecc3e146e586ee28ba0adc6e502b51e7e42c884d07861e7a549ca3503e62c8a545c81b076e1e4a4d8c3b704c51e2e43b8e2311610e5e2848454860b0e5c182452d90ca03741c143f9843a1fd46a883b70f150dfe1df837e8373045c29682ab07f206e244bc31709751b260f18be48ac7220c440886b10521b242b148638f6e225c43189b1105d2a1602f843906720b623e0c21d06720c841f687c094fb22bc3dc443182c6085c3ef8430910f0c7418c8c72902f1d745e3840917911d76203840308022f2a2abc21d017a1d742ab861d1782306c64b8c950062103418e852f1ab51fee3c887db0fee26c440d475d8eba1fd640e87f71036159c3f2c44108d51ee630d8d510f71186e3ed88170fca186c405475d9caa35443fa87fb0e8e1d7230ec447088a221a27ec86b108618744144481994613f424049b188f2189a43fc55f07b10e961d2887e90c330240428af88f3721843cd89fa933b1c7c6a88728913f0f2c1e783d1113d1226244899d103d1e8e6a887a28aaf2c1c50e81f3158d10ce0ed84330a56155a378c437084626c43784a2d96560794516485783020634350815490a7390c42941e19a6207820b2c31102c91e5e24f8df287ff02341ff412384f6048a030c01100c111fe206847e83c31bac0f0416586b2059236bc8571cad0eae130879687430ac436b42cd859a0e841d5444d8062113252ccca5187d06fe0df870703e628ba443c8c11aa2221a1dfc547077d152e2a5831910451e863d0843694a706947014a3d865609ba05ac0b5043d28e61b3838e93db014c4f640578af622f402b438f86260e3a3e3cc7d153909263e38249175a100c5d44a1982da24a2197c055065d1fae12d87ea9297021415180d7129525d654e835d1525171e42c88c31076110c2e3448989122052366c6cf075b1b341db83c311890ea6016803714490e8e1d183a907591e8e4ba87a28f431e8434d81f30d7126f66a883b7076a1ec2364c6c90cd5265e55081e517e1219e0f981e714b1015e42481d90866015c19a47d788f211dc3eb480d972a2dfc0f68a3c899310442648cd88f8f0924208840718e91ae635c87c68f4332443d047c7974a2eb23d0cc6906b231d234dca9714fa0d6454242c7858e087a1e0c89d106a0bdc16343af8d36383a1d6c3a3075e0eb21d4c3ad07520f043e3479b8766219a35bc7f103421ada1d5c7cf07561f1a21bca19112103ae42481db0d3a10cc21b8185030e03ac1bf40ef81de399a374ca4d179207b45c646b986c60d5c5df469b8cda12422a9c0d1043d137e13f8748877f15342a9855507a90cf613c8748858f1f7c2bd88bc852728440fa8ac883d33274541831d142d06fe7208d0716da0d745ab4113843a06fc4de833d01ba07a410d83810e0a20540898337077e1e32089c705058e205c3f687e50e32) (ReplayFast.packedGroup 6 0x31c602806101a2298401580c9084630541708c0d1826091c21c805f13fe306412881df18222fd41218272819301840f980e280c301840728c1480c32fec0648b37006a031c602808d17a202f40f88d3f0b76162c0708a61025a0b840308071181a3044021843905b20ce400740e180a6033e01e8cdc80c30b840308c0c8193031c602808d17a2039460a80c9036e2982064c0c7180a00fc02b8993019e032407041b785c2303402f8439007e0b6419c8cbe81cb031c602808d17a2087421140c7818e303416f81b681c7039460a40c7836e02345e88ad900ae08741718c13182a27fc6f98c1117f607bc06384bb06ba0e2c2848c18818f0c6c60b408d81a2071405e8a61011a2fec0638c1901c6301410e8c1305be0b8c6068c15085a10546e740e381c616ec2c5897314362cda071c1e515b2384c60b408d843a02340718c14811b29840468c16848f015c6f28c12837b142c22a41b781a22982072c21d01c737cc60940c780ae02f45fd80c70b76162c2d98caf17a225cc59b80e3182a0bc41718245180a2fd401f80e481c72fec05e80c70b76162c5e88973166e17e46d48c05039a2b62063c411005607bc651408d98f216e4325808d04762cda046c23117ea08f42908c1880c327fc609405b81a239b202cc05b17b22e5c02c81e303ce30842358c2e80b32e5c0db85b30b76330c2ca8c3101c6308c01c80591852018453682e3185e127c1238ade80c3016461481b70b7617e45cb80e318460cfc184869f186216cc66180d100c230bc16e8c2d184a015403b8b3d06de164c19185d915bd018606881b70b7617e45cb80e318460cfc184869f093e1d2422a85bf00f230b458183811a0a2cf202ccb9701c6308c0db85bb0bf20cfc184869f06ca30b459f8059160629b202cc017036e16ec2fc80e318462b7c5cb8c2d011a30bc0638c2b00b6018c16f81bd184a006402c806119a10cfe5cb8c31081a0cfc05e8adf063a37d45fb433f972e038c6118039186210340db85b719ca16ec2ca85b319862b7c1648c29070e29b419f8c2505ba30bc24f846c867f06dc2d98cc315be2e5c0718c23007216ec2ca85b719ca30c420682c918520c741948bf707e60cfa1c3c2e305be30bc612849f198906f617182df185e06f461240e395be038c1c38d6314d9038e618831d172e10340db85b719ca16cc661831f1852021c0718395076234921c3cb97036e16cc66180310b7616542db8ce5186210341648c29002630941708db3185d02365cb84130ffe0b8c1b28a6d05ba023402a8c24836f2e5c56f8e131861036e01d81451c19016e618805b17ee08245cb864315bd016e02d8c2f01b61d2402d8c2f036e212461282e114da34bc6c283eb07ea1bdc0a78c2c81b729b4424838680b734b402d842f03b6036c235c7971859036e06d8226811b01ec59f4075811a01d222bc6c1086f1af457585348847105c10543f986560ada1e9c31f06a10ece73482b6872b00c46dc8dc28727015c1a1437d843a01f21b9c55f098605dc6b8433b821a394a195c7430eb10c162f386608603388449842d1926219b422b42cb809a241c4a88e2f13190b0e27286ae853705b4226425b891220520dec42d0379094e288849d08a909365d9833a848f176418183230bad081e0a7874880f3005400d80788403013c05d41e986de1e720e4c2d106f906e629783dd1baa038a075c0eb032506b61c58a988353086402b82810462015c0d4825d00ae0e242ab41a9938e212412d4193992a064c583419b94ca29245478a330be22a820c5c5790011056612982071a6d02ce20d820080e710346888e1280af01cc02b800880e703440d4819b00ae160467080b300ba015c0ab8107043a01cc34381a902b20464257843d1aba07240c5821d00ae06a40ac858104320ce408c84350585062e6ae8455067612140c583348167066c02b80730352056408c858102ae08640ec80b306a2283c14d8339100e29f436b87ae8167066c02b81a902b216040598339159d02ce02b80730352056408c821903b22954059419b843a3a0c068819a8327064c5e0419b80ae066c11d8cf68337033413f823d04ba06a432880570aad064e1608c8283170c041d141358d3607bc35c41158c7a1fc444d87d481671e343de87048143103440b408f9b1a1d3202bc21d011e02cc19d8381019a086406880a10352015c737811d1a26037427386a506a20d4c0b18115026a0fb42878d2d0372062c00c854f1c2d04d67378d1307020d4c11c87a0822b023c059838100ae03740b181a90142034473783510232064a02bc21d011e02cc06680d1014204d402b8115035a0cec42786bb03360fb4280850f15e6062e195818a8337066c2a54115826a06a405080d1043202cc10e88450dd6045202bc1350142034410c80cd011e02cc10e81ad0702213c0f486bb0676091c02b85bf07da14042878d090372153c19583070745015e29a83e514aa07c40f7805707462a041c98d031529091e0b18a55087a108c43141e9909e06a410e8845022b05f408a869d072a29520dcc18b066904d60f4808f037204d405081ad0327087404780b30f1a0cec06680d103522bcc195870307da1404287818b0fc6064a0c5c08d060a062a0f4c21d011e1e34050833b035a2b5a0dcc0d10142211408a808f016608740d6838100821e340dc83950e05))))) (q (q (q (ReplayFast.packedGroup 6 0x59c03b8153009a0afc46b88d303ce23c418d83650975059e00381530ab623c415f8153000e156c46b81e700ee013470985bb047a17e40e688f480ef001c0a983f10ab6233a003c00712a2054c4708003098a013442084bb05ba00244d580d100aa01dc1b2892e800f000c262800700ae0134202892d091e059c32a86530b7a339441e88fd12d6253418d8ce882cf123c15f8421009a101414a844909e6098c37c83bd0c31001e00184c5057e1084026840502a60a5414b873d1b7a208400382650066059c0e085b5056615dc224848f043e02f471280d111b9059e15f8237129e091411b894f047e24a4004804d05ba255c1c2836b06de257c13a84ab05720d22003c2bf0842013417587d311fa00e40e085b3124a24146578245000d054e026800302a60b8c48e4153809a000c4e182e3057e259c0f2812d9b8626644018a030b7616dc25d80e78b2a33940da400d80aa01da001c04d02a6104c01c812d093e08ec0b3884f194616dc67285b90c9616ec2fc859501ce08d421e800d03aa18340c18003036a2372001c04d082600e465185bb0bf2183418d85b719ca16542d985d5195e000c0da898c80070afc0228295048a35bc0e883df07c211ec75182290016000c226806b0c4e1d520eac235009a1f4c4928905094e0752006c04d082600e44278ca30b7217742d985d5046a0afc0928aa7047e00344678905120e160c16f8277122a243427982831b3100362098039194616dc67285b90bba16ec2fc85950b6632bc15f831b0c1a00340c181b5131a266c13b8245098e35bc1ef8470836b0c6c67c818b878638fa006c2bf05160a5446e88c711c2237c00688f48307104c01c8ca30b7617e4306831b0b2a262c23f83c319f1059e14b855281cf01340968153093e104c01c8183194616cc66185d5195e08d415f89a511e226cc16f8245001227546b7827507be0f844f9822901ce0dbc16d800b02ce0e34191832905ea27920c1c2bf03ca24b406888f082a704b414a8d8b02a6062c4274153825a013447e81b50306054a0dac31b12d5054e15f88d7008a00cc4a681531b8e103c2c7859706ea17ec16f8071056e00244ab812506ba0e141b7895e82a700cc15f88d7129a25b402280851b8e08e42c6894f036a0b7c4af800912ae12c46cc412d9b16013419583f1052a0a5c096884f0306054c247821f00ae0a9a0a9c2bf02a607944a6843112d5054e46e843111e104b60968153030702f46d24153887a063c0c1829504ba0b2c02b81530e2e1c5428a871b0ace37742cc42cb852a0a9e1408515001104b6165815b052e127c10f8057017a362c1f8843d009a0a5409682a706361f9c1f383390fae04246b6866e85970a5c24f821f00ae02f46c5823d109e0a9c6de850900110a9e0268841059504b64d98a0b12d623c44a38369025a0a9a24ec67f0a3d125e6bb8b28841f15ac31640839b8e026c041820e8353087422a81a8806f00bc01b41b9881206e201bc029006e285a1fdc36706b6323a0eac40906c6378a003c825000e075200dc01b002a33721bbc5b30b7217f432582cf07c2199a153cd9b000e0dda0dac2a7036901ce2068072867f0fec19f41c989da0722195c2b10655069e0d38d6d00ae294a137c26f09690cfe1fb833e891309646b44485806213ba1f9c355189d0e8644483bd0f590e1e4038cb2869b1b245d440df96ea037c5ad8b7b069a0c6c55b434d964a0d345b480df16b60e1c51b82e316f22adc5bd8387146e037c5ad840b0f2e2d3c0f78072869b0e1c51b80df16b60d345bc82df16c610b425b832916620b540f2836f074212ea1c3cab7164a037c5ad8b7b081603441f98073070e2da21f9cb2507e62de40f88d2b169d0e1e59283f316f2037c5ad84bb05ba1a645b1836f0652164a1bfc3291bc10d361a680df964a0dfc18f8b6916f62adc06f85b100e50dfe6d9837e81bf0dfc1f98a37082e037c0f2820b16610dfe55b8387146e0dfc5b4831f1ac50dfe5928b7b090a384c2d98cc316f2101c1bf4485870e28dc068848480e70c540438e1300e61492242c387146e2c945bc81e713da2cc2039c45b062a0e541d8807288d7101c30b8cc30b7a195c0e0844519d50e1e5bd8b79156e2c9420081f318f216cc66182e1070e2d8a21cc309197d10c618d840b1119037e2188b5b01be28dc24f82e316f110c659d8ab716f6127c5bc845d08622c945bd80df146e123c48482e1062a10e45b144318862037c51b81f31649037e06f8ab708d6123c5bd8b251d46117459d446b87e62de459281f1169e081c5ba40df81be2d6c55b831b16f510e60098b688863127c5bc442f80a633721f9c3f31b1a2d6a1f9c49f01a22dd4695842f169e34c45988b7b07e62ada217c209093e11542df80d100fa01e415883811a0a2dec55b86990c1a17cc6608d9716750fce59281e31c2616e42ee81c501a201f409280790b7e115427980dd04ee08bc02c438780262da41bfc31508b6021c1ca8d7300e50d361718b5a867f13a41a642d9863e36ca139c1630fbe39c4218410f821e0dfa0dac1b51b95094652c8ca506b230da123cddb1405077e0198b60836f015c10f4181862a33ac0438da082ab1da43c440e580ae087439f87f90d6e1fda071c4a5196103260e28864818f15940368cac811b33ec35f86da80c306040c6815480bf2e4410e808d17a2) (ReplayFast.packedGroup 6 0x225c1ab89f680eb249c03a8a09082e04cc16c89ea826700341e885d90c2e127c10585bd050a262203ac00d07a231e42d98cc305c217644ed801313d5003647b80d111ee01d40068a091b1a27341848a01160636ec06f400d924e00344e6831f026627aa006c927033a16ec2fc860d004a0b74500800d13b506764938e1303e226d41038a0080eb01d40c88a0880eb23dc493819d139a0c6c55785b319863a2c4f582dd13b6280436e808b00e906764938031081a36b4504819d13d6004c4ed81e713da26220f3c41f07a20f3c0f3804b19461804167419d9b5a2824493813387a2176430b85bd13da384c0f3898880bf0214043805e80e301ac0ce863f0c8216a42cd813302ee01c2137c4750c4d091e10e8057048e09bc10c8751106e09ac4b185ed0a3a15b441a426f84321f62134c51d0ad90996326895284c7272c3bd42478432209a114c49f037907562068d11194506ee20681ba83a728d40b68a2083a3057c14341bb88122e820dac3fb01be0d645b5418383121d920aac309040e060c0da8d6302aa0d320dac1830612081c6b18788831f063c0da4183840e060a0c7c1e303e22fba0c4c18f03c607c456941838312060c0c7831b036b2f1c0f58b8a831f2b240f58ab88313319418d87648307078c0f88ad306362fba001c003093904de001813680eb000c03a408d800602320bdc003086505c60018a3c82cf000c1374165800612d202ec00300b903a600180e882a7000c369414780060f52096c0030d7504a600186b0824f000c34e41018006141a07cc0030d2d03de001846e81cf000c0b840e380061a5206cc003095902b60018690813b000c33f405180060142041c2f7117901de1668d29117e2ed4455402586ca0092038c19d1a8501260cf8048809b121c3d4404585ee0cd2012c36301bd002669f85b90c9613d41b3852f07b9000e0968003098a096a001c003001208cc012894f1b2625ac47e80031436235c6ce89291b9a04b44b38419057e06c42a8818908020b844ab80131966256c1cf8015054a021c22d86c71ace12ac4af4025804a00240018a1b025a364c74f81b511de37444678309080e328c2dd859511ba000c50d88d302da367a012c0090466000c74f82bf03ca286c0128077015a251a012c0031d3e009463c85bb0b2a0c240158045120a05b46cf898a808b31e42d9862100063a7c022831f0006106465980150aa20624488839f0d8e24541ad8ab2808b035c63c85bb0b4a101c00184191966005474f802b057e01142a88189120601dc1cf816d0d8e04041ad89dc804b0c2401582bf03ca000c50d812d128624740dd85bb0b2a05b46cf899880130134004802502ce23d2012ca0b124a00940968a07057e079c0394025825a281c00189e900260b844ec4009809a054c012812d001201c40da88ef0056280c1238ca302a6000c65f85b719ca0c24297847080e304b415f81b10e92156c092894300b618ec03289d313de16cc1518427048e36c42d784a7134500260b3804d0012233c01882bf03ce26142db8ce511e2240446e4009809a054c012802b00120b8406c8071057e079c65185b90c96027404180030aa206246598cbf07de0c7c1cf80ad028e0abc0c1807313b902b607388f8813b12941ac84cc8107000c4a389d513e6283c1f78d9880e30b84004802b057e01140f3842102a6097463c85b30b7616e42da8caf0b161654325857705e2074c071844901f201c409281270252060c23c82bf03ce0a2c0b2809b013a020c0ae80ad01ee173c2e9817b1b1e14fa0c1c90d1b4624520b2c439000503e6247829704d1036602680250882059463c85b719ca00ac07a800301b232fc18480f882cb13cc170804d001200ac15f81e7009a05940a3838a82cb000c47c893501b2004c073404d91fa25b4096896708060afc2108025000606c44b5831d0a5e013418f895b054a116c0b2895f1b62253c25382bc809b32fc0014025809a25ac0268003007e00f401280d882a704b4203897681b306d40968003057e06c44908a0311e2251c50580450c9216cc17089d500262794152808706da035c06c89a51b6227ca026c153031e04b4001803f007a009415f81b1049a0c8c0c188fd11ae24a44b38dcd008a01344ad801305c2255a0c1c003007a06d40a9818f0aa2000c0c4824d0646005415d83a307de0e743548d0500260dac0c141b5825a0afc0f381e511dd063e2478003004a15440c48309063e0e7c0c784ef08b611744c9418f800600fc47e8a190599060e001803f007a04b40c1894311a60b8449a418380060a5400a82bb07de08bc0c1803d004a06d447a818f11e106d609682bf008a07440da896713a612041bb8a0283a30afc4cd89d912da252c02c41b5831e0b844ea418f82da0d9c18e87b28307000c01e812d119e2474170890c82a7054c14b821f017a096c001803f007a04b415f81c50dea1bc418f8e49143205b41608a2c82a71bc4001831f0d520b32096c12d0006105c2598da4825b00240968da500ae063c2aa842d135904b66d2821d0006105c65982d9002a1aa42df835481cf01cc49c4077863e000a026c2a5010e2a8a003c4130066328c2dd85f90c1a039c2db40038006001c48e800302a6001c47789c312ce013403b89430ab613140964077809a001c0018967100636ea003c00700ee059e103800880ef)) (q (ReplayFast.packedGroup 6 0xa8c63041338b720f8c671402b805638ca096c0350c9216ec2d285b30c4232a465383b1199d036e196820080ff04b4094804080f72e6c62b8ae900e63122002c0050afd011e0028542802b0014323400f804a284a006c1f3144d0016007800d079a0f2c00282b3112a0f4445083390e5605cc0bc85410a720cdc141400f879a0f2c454800d8796003c023807b001a00543db407b843a0f2c00a8726801b0f2c0068095008e223c1e18898808f003c1e88337079601ea007c005079601fc00787b705661efa007c04700ae01fc007800d079600543ba816d01a22354037880080ff011c1e883cb067201ee45283d107961eec1e1889c80eb0d0417b8320808f0d0c02382f70681011e00282b106410056002831900190016006807500f601fc1848005063e036c6c980051436005449d8949008e24aa00ac015026606740c8895c833b0f341e58c790b7605b431b83c8802b001420c8cb3002a00141ad819d03da12c4682820d06de079c1708e9d008e23a2106c9e1008e27f20f6c9df008e27d20f3c9d7008e273a0cec00511b225944b082e1096234141b7895881b7278c502804712d101fe0028e9f00e901ee0028075083201ec18f82ba80f701d46c680050832286c0068c9f00f6127c105807f127623a44ae897d063a05b40f28e130b7616546cf899480ff001418a804708a6259203dc49f000a0e5c4fe4075801a01d44e289c9093e001420a8451093e001420a820b12f2115421689b9050a180c2de80050a1626a44aa81e31c2501d64e489c1001a01d42dc807b11ca255470981f1040e26a203dc5b918f2255203ac62500ea26ec4e489c1001a01ec47280d100fe26e44aa80db1a5626a206dc41f08020c741e883cf006207c40e081e70b6616ec4bc85fd0b2a37641678987126501fe06d807e80f700141e882e113720ca425b827712f226fc0f6819d126608f44d48259047201ec3f0407585d201d20cec35b068d036e11e800480ff01fc03ac00d00ea272203fc9a9000a0f441e58329096e09644bc884b046e01ee122899e80eb26ec1068955008f0f442ec8cc30cae185c2de85970a8205cc0bc8539081a384c29b868919d50036002800d11f6011c50d890a808f246c03a804711a101d648d800508a60b8c48f4047801a2c0c47d400f847e0012006c00512360034229891e801b0034487800f05ba242a007c0051b260b84468400d801a2344014800505c6242c74f80130612244c47f892308d60bb2006c91b000a0f3c1e58d9312160d9400685270be618841a38075122d00360028d9312160f441e5830b033a244a002c005001e23ec491807b001a0f441e7836700fe244c18f801305b2358c487891f11a223fc023837718f1003e00280db122e248c03d800d001e0d4206dc00511fe09d446880db123509d6002807b1b52247c491827506120c7c48982ed0c2e16f463c427586a201ea0cec329113901ee002807b121501fe1888e9680f70034002836300f600e447f407b801a103c0028923062e0ecc677407586de229a007c309078d0016006807b081201fc002803306360adc2fb863504e9001603f807b001a0a1c145819d063e001407a8074800b0a1c145819d063e003c00289e0833b01fc03d83cb063a223a03ac95d127609d403a8064801f0a1c03f807b001a003c4ef83450c4618cc13a400f85160c7c0098db31ac6003c4f8819d11d50a2e03f807b001a0c7467786350cb624044c8428780fe003403d831507a218c42ec428587a20f3c6fd428391761a2440c420d862a0c6c4dd41cd82521d220cec2e113a101fe006807b08120f44297836306b20d9c03f8005137e24f41e988c913bd01fe1b1852f08120f444a089c106a20c7c46489e0800b01ec18e800d0a5e10241e8800500fe073449b8013033907361e883d3141e0fbc6cc88c9139d01fe1e783cb137209dc1b7832111250016297840900fe255418e852f006215041e8817302f20f3c1eb8d210b6616dc1ef83e30bfa339426482cf07b60014023820d0bb501fe03f831f07a60b646b1894505c2235203fc3d100fe0676464893a80ff0f446d4807f1192257203fc3d1006223244f181e712fa01fc17088e880ff03446ec407b801a0f441e683cf00fe27244fe819d06b20d9c4fa8949141e0f4c6d4835107de279c50283091b32021c17789d70c1e107c2ff82cf05c2010c03d88f2833b27f403f89c9033a275c00989e7010e00341e883cd0626064417789490c2600fc3128cb3068a0fbc749419d833a28144fe807f13920a0c4f3831f03990a0e00683d1079a021c189819105de25243098625068a0b844fa80db11e507366b182e111e5064604383d1079a06420cec07f13920f441e68da912920b644f3808703230c4c743819c80ff27f4006840f0322275c0e689f504ee279c1b1807e84ef0dbc194889e839b00341ae83450c4a17dc0e641918066003420782dd140a0b7c47980d104ee27d41ae83450c4a17dc15b8309032109de16f88f3001a0f341e581cd06320d8c2fb8635079205b406d894884eb0c74677419d879a0f2c1898e8882670f341e588e906263a6203fc30f1d16335c4db40758b7a18e2006ca0d12de003403a89cd00fe0b7c4ed407f924e003401583d1026627ac2ec807f0c2e01b474d4133801a01d44e682e3141210b45008329096e0b544c4836f03ca) (q (ReplayFast.packedGroup 6 0x1d9c23c8871034219ba122c49f10e202f410f824501061e9a122c7f300da21cc0d282c50b0d090e299853b092908be1b7822e803f059c1c8801e82a711141fe40fd8b4e0d9407e40cf8f2620441db881a80b325c43c740478a4634cc3b784d904421784023404f9796013c0678c9918ee1d2409281450296037c02c81031926014464d82dd190236dc1b783f70b260cc40a9405999321d240a78c5f03e2014464d404f8506014c5f980551902013c64c8749024a053c0948c5f03c60a1462f81e301be056c63b8d7d020616cc6498caf119a090c1228059097a1d5a142cd63063e0a0c06f8b1102da358c1848c8b010e1132141cb031931014624f805081ab035417d818684eb10345c44257944a0da4526422f85aa0b5c1fb8e90844b0a4c0f881ef143d0076203801c81b7265c374405180a2115206ac6790025031e0d280c68197032c06d400389c6000a01cc32b01a900ae01c802a83cf126421441e187de0cfa0eec2b107f1056608c8158839b117c0b18112836331c44bd8bc4830f20743ca83b7102504f63bb82750ee904e60b6802880fb055c6c682fa80c3153411a825680a3127c06883410686014409e81b080a3034424f805106860d04288850f0a9201f4030813906f63a8419a813d85ee01da09cc0d100fa127c1a083430b7e01e46c68d050cfa03de194832080a3034403e827f01ee127c02884d51a7a082c09c806109b504e611f805181a201f413f80f7093e335403c801711da146c347868b027204f4028818709b504e6068807d04fe03dc28d88ed0d1e1a2c03082171b1103de24f85bf01a201f40a285090a2a04e41a080f7091a07741998757039903de24f80f701a201f428a8509028a01e40f080e781ce09020f0c3811d421454280814b028a03443ee81e10416020c34041b18ab600ec66e8b031576293c025418b89c6112c21d402d805a21445208027158105ce64f832b01aa05e41548d9302e6363435a83ef1ac60c7c0c58381032337fc03b418b8e92327a0bccab1006a28aa0b9c4df193d03563a18ac1005e2c5a057c31f0499027e35f89f880f70e6417d404b80aa0642010c1a7032e1eaa009cb9b15d200c40d7801314ea00845fe80d1002e01ec62a849f0e92363403c820b08a216fc1f689a71cc630e45ee841d188205cc209804b18ae027c2d983d6813f11740428cc10b5e0db446d8225045e307a03dc01314ea03445fe8b9b087a101c03d8ae9002629d40108c57013e0c246d58ce6813f11745cd801314ea33a4751865718a633040298d97019e08244248e1080f72ba45fe848f0686111462b8b9b0062070403d818b1871004e031801280f70c7c03d4013815e315c04f80d5091e315462c840303ce29d41708c41002631245748027062a116c3b1806d02f1027e0f38ae914ea31541708c410026312404380271436001c0b68313013e16542dd8c791735035662b8c5518b2100c0f3828515d229d41708c410026035462440af94ea079c1428ae9004e36cc184831f1892315c22d849f0846295c2df8bdd17ce06c40578c5908120356297834106462322057c087054a286c003816d013e1634661836d05e602bc06a838d07e5079e53a8c3905be0a0c0f38c40850b2ba405e8a750042009c1428309063e315c62480870606116c2c685971986197c17980af01020e346278c59161e1b1a142ca75004e02f45cd8db318aa0b8463c8c410b76004c2ca8c490606315a141c02105be0b8c6208e6318a9020e1a08083068508e601c83a8813b14ac04e41e99b821922096c3811a0900a66aa8ce8801b00a455f81e9000e00a406889ed1b1a060c573835b025a364c00641e9800e00a406889ed1b26003457680650b72192c1b3852f099e134456d40299b2600340148d630612001c03285bb03760d9c35641bb82da001a014cb9f1b26003400386a706ce14bc3e2400d801a29ec0038d8d01a227b411c8ba1006a317c5778847180205b42c8400d9742001c014800d18ba105c577816d05b231341898db50b2e197c62f81bb00e633ac1438a6a801b001c20381f3001a004c6268aef02da0c4c1ca400d85c2311a003c00d05062d0c14281e9000e289c680832108d9001e0f4800d000e2c520f4c00d16822d2c0f482e3144d07a61418b43155200345a08319051607a45a4428b81a20a140068aac83d32c540f484b7092e12ea142c28316862aa40068b4106322c5424f8b4d16960b8c5138b49050a01cc25d8b4503d312dc0f44285893e0c3424b4283955200345a08319169a0b745a58b49044e1424141400d95522c545a6800d00e62d1418f8b4d162a2aa40068073168a004c5a18db316960a141708a26801b003424f828a801b2d2c142800c8517105c1058d8d15110a1e247820a83d30cbc02a832906fe0b5c0f48357168d0a165a68d63063e2d1406889ed092e01cc58a4007969a001c5a0828505070a0c599428586362aa2003c49f082a2d045548b33169a001c0f2820b16510a0e36880df162a2d0434f85f519ca14bc5144277838e196429e824e805b00cc016803914210426429810884eb0ed43b9423990de3172106c0531631062e18d8033081616ec2db85950bf2339467c818b0c3d080641d83011109026e05e805f013507b628c86b509ce19d20f3c30d022506761188d528323013c19a41799736242462b41738542) (ReplayFast.packedGroup 6 0x17e02484690132017c024409980ae1cdc09e8661067217ac1328778810f012402b8d6d04e2026404e87450ed61e046198443075e11dc23480870ef10276024809d0fee220c221805701a2087422a806f03590276024805704e235b404e812f0ce5027602b8d6d04e2383c23c809d043220e204ec05704e21f9204cc05704e2207c3e78885118a361c1074049843a220402b8d6d043a1f2c46180570efe033c1358df70bca177c2f485a9013201bc19d88b90092215413d8cdf116e217a04cc057043a1dfc067806f04d61f2c0ca80d11182115422384f914ee13040d44089888a0eba043c339027901963c18e230ee1009e068821900ca015c0138de51a92114c008838504b612fc0ec8a54804f015c6b686f106720874013825b010e02243e883b71185022622281350cde0802043c057043a0f0c1da87370f561f2c02fc1311885009e032821d010e15c4289850f09e62054378821d0eda009c18f830901a202f4060805f0bb611145e481b91771021e02b8d6d00ca1bc419c821d07160e14123876d03422e8c23c825d102a11140a9809880cb1bc40448065045203446d48339063e327c01380bd0342021c22783670a5e128c5b240998cde21c2044c089047a0192044c06501120264068801104f608640ec809c813303440d44089813232cc1f5806501a209ec04484b9013b22bc12d40898de20c7c0328d49196602242a283ef069e08ec0da408999660fac032824704120224686809980ca1bc412e831f043a02f4075408980ca034412e88af0e81021e6438bc505822c2a032c01300ca0864044801103b2021a044c06500ae193c1cc8386810f034405340658de20c7c19c821d091201940438417084610ac0c2817f031a01d4476839f011200fc05581a081130e64043c6f100ca0bec19c848919f60c7c06680d3023a25c4183807680cb087422a86f100ae0c7c10e80bd039604bc0c94027804e1bc419c8057043a033c0728e230e8a202c0cf8492804f009c12e80d1043a01942118e6080cb009c0688065153e07bc5e3406581a2009c0f881f51495009e01386f1043a033c19c8057010e01940728e5b1c1e11dc2f682691015021e3a285c90e7d01960cf80e4804f1bc418f830901a202f40448027153e28845258a91010e17ba013c0d10de2022419c8e491806009c2d08bc6804f1bc418f808903e6322404c8c9b004e026c18480bd0a6e16542dd806504762dda04dcacb03e62c32044c0d1043a108c0448acb1442079456a4089804e08746f980d11536009c378843d196a105c10e845104a60c7c18482190476027404d838d0b1a330c052816d16ce022459c40a580ae35b419c821d01aa01bc02b821d0e6a029439c40d58f621f442e487ce804f034410e80d518b6108c73086f101aa316c0688aed063e312c04c8309017a29e40138da902bd035606886f114f2026462f8339087a05bc06a82e1188a08bc62883590e8105be068819914f10266068816f14f201d462d8099033307cc5cf409982de01d462d8b9f0de22bb40688a79004e0c2405e8a1b000e05b418f8c4b010e02642ca85bb038105be10e81bd02dd05d65498b7682df015c6f280d117862a6c64a81f300ae1bc46f28229192a0c2458480bd1786389460e415f810e317c003816d013216542dd8649173d04d623b8479106504c623b8479106104be2208445030d04360ad80750d5503d621f8bc081c704d412840c395e21c5a060c225104502b603c80ad19aa05a2055c0e3036901d6113849f00e902962b0829f0bd619341808cb908ee1d3a03ac075043e114c06880a519fe08a4053c43504b502961148415041608dc12a4093948e2a6c5318a1c80eb141420a8451043210b4041809c80d3068c0cc871280cf11dc2be8d26808700dc58b401588a6004a002c8710e5221743df876d1a3a17942ef88b1051217b42d683c51122360c29185e30b3a057c0d186ef0de601a40028075008613041d885311152119c232801505ee024c0b780d70ad6030c69a80c1014a029c10280670b95024e0b68d1f0366190c58d40158eda15ac14687290dde1bcc00a4075847e1ad403b8da900e90016002876d0e5221c442e80690f7e34742f285df11620a246c182210bda0f1444885230bc615ac0d1828d0dde1bcc00b804309820ec429888a908ce11940498015913a11dc21280ab0c4e005404280bf8952353a049c4d309aa0bdc0ba839f1bfe118c080818503921b12034c7bf1a3a22c41e28891034601a403b40439a3a263c2f240058f7e22c403b83b10f7e1ca4438876d10ba34742f685ad02be068c07a816f012617942ef88b1051202141e2889100d235146c182210bc617a42d486ef0de6005c002877b1a2621ec4268043044615cc30880891a1e227417b82c6800b03d43df85df1b0608840af81a3000a337c0864005824a068c146884d04c6042c00280bf025d01a62f285890bda16742f480b704ba09ec13f880f109a1dec085806904ee19c41e0410d914e043409841a1848e015c0d0849f087a09143be89310cd614742b6877a848b068424f8245115a354413580ce848b06840cf824700ae10f449884790cd6198c61a86730cde178c2c4825d04c220240588325064e33f4376868d058a23342e08615048a02241c6826306c2229a122c3090499068624f843d10e6091438f8057048e)))) (q (q (ReplayFast.packedGroup 6 0x1f1a003c0630de20c2419b80068007030c02f8c030006127c2b786f10612123c013821b03da08fc0b9806b1b0a07640088d4908ad01ae11b8d130245009e24d825b0006097413f803f0ade017c068827b0a06030c60181c504360764093817b0022006414e810b00d6009c6a887c8807f01b4037803f1aa202c2035c06b016e354407f406b80d601ec6a886de80f7387449f829080d701ac3f785ab0521017e24f825b00f6023c03b838d1c92028406d86f514aa13cc3788309091e08c411d8173147602146748aeb0cae197432d880d198616543258d251b8e363c384806d063e017a047c07b0006126c2b787490036081c0a280dd01cd01ee001825b0936127c061856f0de2143408084ff14aa01ec04780fb031604ec080852901c9000e001849f0ade1bc419080af01660bf403b40af815e127c12d856f093608f467d868f0cd22f8a057c49f0006030c0578c030e0208f408940af893e2a1c001c49f0ade030c05780030a8a145c74a84e10321000e11e849f0936030c057856f05f633ec06c84190006047a066c74b019a35442b0880b0e8a238c05c40cd8fee1cfc03580cc81b71ba443380da81870cdc378409b891e2a6c50e8a8d148e116c242402d8d8200b421b4073818600fe066806f014d00ce045813680171d2400a4007807e00c41588015013600fc005803105621aac00380fd03ba17ec01986a700e612ea07ec365000d00ce00380150e92049407e8030801700c415886ab002a1d24092803300a6300c66e803b000e26840b6836503ba002c0ef409b80762c0c02d8e10806700cc3da403f80a20052018c00d00622b840dd803f002900c60068ae1001a1a4c5cc8031187a2fe44738d9e810314bc04d407382da060a006c015001a00fe5818012802b29e451f8a5b007e047453780151436001a00ac03f002a29dc08e8a6f142a01cc539831f156a16ec2db859519ca0202039c03f002a29dc50a8315156a16ec2ca802e807f285453d8133023a29bc53d8a15007e10340d78da914ee294455a85b3046a29a452d84a708ba190c1048849130229c201fca15081a047453780311c2601cc2d985bb0b6e330c2ca8ce5007e32dc09a81308103117408e8a6f063a02040178a7b1a2a001a01fce130b76165452d811d14de00fc003831d005d01ce08e8a6f063e01cc539413594f6047453783d30267297c003831d013504c61648a72825f0c54101409b86ce026a017c16d005e367a08eca79056228fc50a811d091e296c3218209010d04763e68a1514de28fc52d803315d5045e7118004818701b4061409981a6026418f88bc816f029405b83ab0161032e0a4804a802b08a400a408b8116032a035c06b06e5026e20683d702663482021c81f0136216445283e91075008606a81a700860082088c3530e0d043e0eb8086813f027c07240ab8d0635fa00bc48b002d01c66b685c9160a043c038876680bb0534025404d9a962e3a021c1a3015500ae11c802b0085005e00b804c804f009c02e4069804e01a2056c0270159030e01380c2800b009c002410f804e267205ac027016902ce00b80b28043009c0104083804e020a086c017021d042e00b82c28207005c1df40ff804e1c3a07dc02719a903ae00b814681d3005c27540e5802e11ca06ac027032d02ee01380ba81a7009c1a040d1804e06aa011c0170045033601387168193005c07f40bf804e1cb205ec0270e4502e60138718816f009c38e40b1804e1c32055c0270e21029e013870a814b009c390409b804e1cba03cc0270e49002e2fd800b01f5015610e809b039a058c1fb811306fa01541c18089024a33746378c9517da01e401d81eb178634145b981031919026e1c186e0806f123c12486cb0d821af436c803702710266013834280fb026c510407b86fa1e1419b81110702164a02ec8851076216439788a50f0609840b54057809604fc0a0807a8097012c6898057068601741a0407b943600fc03d404b846a012a02ec31f058d012e025805d04fe01f202ec2330131012e11b8393063e015c1a0804b04fa0b1a025c0a50726015c1a0804b063e0e04074815102fa39bc053805d03ce0cd2053c0570682045c108833505560fdc5b8404b863e0e040a782a91b1a08441f5833500960aaa052c057068202e40db409d882209d204cc4190552055a044c3830025021e013821e80cf28c453f405f84ae2902024ce210921009e12d8219004e015c033805f04d601243a983bd0e61012602f8049004e1114168405f80ae0124013808701120ef402f408980ae16143b84087804e1e641de882c80cf015c02480270b92017c1de83b710ed017e39a85850f3101260138057043a0e846a8826b0f0e1ce2013c05f004e0ce44fd402780be21ac02488850aba015c3b587f7010e0864414802704ba0424222806f0aea199433186070b1233d434680c910f1009e435882900ae1dac0688027099602c42ae80570ed6034405e844500de15d40338a150cca0b040ff402790d620a405884770aba1b9c02b876b0dc61eac6b6802704f60434421846109fa042c2e681c70b9e174c2c4845b130611a405b85e30cc605740b0824b049e02fc24a405f8432017c40f804900ae1e0c6b6826b02a620ea02fc25b0092015c6b6805f011209ac39b83c50131017e02480571ada11a404c826b00be0ce40a98219105d) (q (ReplayFast.packedGroup 6 0x6c07d821302c6028409440038e920114003801d10ae000c35f821700a602342a382371a6e15ec0218076807700ec0a286a1041a016c0018af5013d00fe104803e808b1d24020c27f003900fe63980ad15ed00ce01482b10e92018c0708007041200cc018807b003900ce12e8189031e190c0194037853218a402f4011801209ac008810919be1d8411083050e6d00ce026807d03e2078c5e940298082009e03080068047104404b8cd8803f1d7c3ad83bd0e6500763668009003a09b46a886cd0042001c00e800904da36fc00f8d870045007e004802104da36fc2f6859d1bf200cc03689af15c607f405181c50fbe085c013826f0f75007600480210d9a00cc027801d003e14f433786270f21007e0048033004237e414f85e90cee13da00ec6cd009e002401080330092388c297881e803301b4037808a8023388c004c011074a029c004806d014900260038011006e007c56181a50012029c1ec86410b36193406280a3003a1e942228587091a006416280290f35007e0088037000e0044053801f088a0084043867a8013004400483bd00f1002600880371586035405383d9077619043cd859b018a02a401f800910da20b417b88bd058a111433d403f877a0042014c0450059004600880050f560f0c4424019892211a448c401180221d2401f822700e606b2008c07f0042029401f80a700da00443d58029058a021413c885b003201b417286050c16181c2ef862b0b3e19940628e27048605dc29e834b10f2337c11081d0810b0b1400c803f014e210c3048084805300440538021014a37e400c81cf10d639dc41488bd01222912008c0a5014e1a8c16280ab003a004401480a9018d004602183a7002102ae05386a3058a01b40168021015638a40518475066a02441d240a581fe0292057c35f12f502b63218c06814f1fdc45a87fc81030c7404040a1808605a204dc02d01ee1bc204cc7df0059024601682f70de1022e04580b0811f0c24378408b9c46029a044ccfb00ea23b2043c2c50085021626e8267088613ea041ca3315020da4550407f9116220c1da887480bb01746cb407d96fa355c02640358a5e00d40f483e303a9017610480068003000402e407b8002032a035c001021d01a6000811680c3000404c40578002015a025c0010095017e000806880ab00043b6400580020012027c001019d011e00080b48087000404140418002295a01fc0010e8d00e600085be806f000469d402d8002034a014c0011055009e00088a28047000405f401f800202f200ec0010f59006600088808023000443e400980022222003c001010d000e26f82fa8003127c000800900060ad2000c00100060224004821b000e004400e825a8023126c25086f1066e00041908113096e076c0ec81210cea0fac1fa80110032007c086401d9ba62952004c0010046000c1c5852d061a0024003808906c213c41bc8cdf0456128424d816707ca007412d40238012000400186f101120cdc244400980461d2411686f10436009c00480e10fba153418f81908013008c10d802700021d240ac8119100a000c241801b01f61bc4184848f066e0c840458237046a00e40048169055a04a422c86c309de0152004c41b0de21284190800100060c2417e80e901f21a6471b80550d86290c0d8800916b9009e00087490232201407d86f110ca04ac65d80e100a610bc06180ef017601fa011c0230186009c0018001030e086c6fc870515f609c440587ed0f221f6c147847d008d009e01180c30006061c0e2821b004237e4382802710161fdc3ed868d0ba202e42f58e6a804f21fc71181148047000406182590de20c24247802d000601dc24d84a10de20c7c011801d8232000400e8105046a018466f8165060d008e1c586fc803b327c0008003024a05f41cd84d70d9a111c014400184761bc400180270502008c01f814f00020c7c3788309091e05e46428c1315d62eda000c2e90006009c140803f0292008c01e80ad071a36340a7823b046208f40928001009e05e40148b73006e2b7456580d706ce007201bc003004e0a04092803680031bc4184848f014233ac32b8cc3025e34940008040807f086c11d8231047a1bc40018027050204940118309091e327c19b831f093e00a43ae803f00be01ac0c08ceb0cae330c097838d07620e9c0218a4480d71d7464f86f10612123c0358b9102722c6a035c6f10612123c5758a61183207cc0e1405f8de20c242478041158a2bac56c40418de20c242478ceb08b6196c277864b157a2b342908aa4807f000c0138281024a08f411d8c9f0de2008c18f8029046200fc020803700fa2b745888acb06ce1a12020ca911916309c5dd81f306ce25fa01fc23b02ea096a01bc38f075a00ce223825a805300a464d8c89161a28e45bb40298de20c2424780a100662e4c2d18029159100ce3788309091e2bac277845b1829008e03b86f106421bc417f82fd0006009c140823b04620cdc11e821b093e128424d841b006e046c0f080eb020603241ff839106f20b4c01980f30082008a01bc49f04361bc419b823d004e0974001830907061ee40078a43088e1b32013c49f0de20cdc13c833d04ba000c184823d0476009c60180cd007e00dc18f838b0135009e19e823b193e000c378833704f208c411e849f0612123c0ce83890dfe22bc07a80910386) (ReplayFast.packedGroup 5 0xec013803300360164711802b0009001e01b815705f61afc0098237004a344c2bd803480070104001825b001210f412e8e1f053217a42e28023038a0264003403d8d66001a00bc017000d00ee1398006806f215c003400180021ae201ac0010d8500ce0008534805f00046a3402b80021fa2012c217000d008e00081f8804300040fd401580022842006c00102220902001c00d040e096c00382090012097411e80370bd217140208003038a392437a8a3b01b6365c66086571201000e000825d0005003e045813d012a1cec1dc8736801b01140114003807607da000c6f100020c2400180070412096c007802900ea21440ad8cd90b663304012897b001a001c104800f00ea090401c8029003a0024001802100760054135825f005625d46848cdf003d00ae004800300760054008c26b00ca00441c24021801a090400380031a2602642bd867d1a12038a007c00301820084019801480030004014822902b6000c4288797000e0824184823b0c5e336412d80190b6616ec0078cc10bf2077401540018002000c011c0070412007413f825b0032024a000c00704ba000c11d823d193e027466c85b319820004011827306de007413f825b037e00ba011c20900061b643608d970d790006001823b193e08f404e8cd90b6e33942dd8595000e0824184800104b60c7c011819b088a00d2000c01d000200ee00c825a806b33a46758a60804728840e98d9f14cd008600181f103de29943218a9e801b008c0148231000e0824010800d04b600ce00180c103e6316c3218bfe8043008c1188033004215ec01340218046001c11882370066085400e800900521ad434780210ab20a7c2f486070562096c0f881ef05cd00ce01180290006294412d402f80aa01c40024023846a08dc11880030046055c0ad825b01da001c2d98209198200bc00c800300ce023c4bd402f8006055c00c802b942e2a0c6cb8a5c8047008c0ad80ed0b6616ec66085f9004a1bc4184869f003a00ac00c81ef07020dc2015c0030612007434f8015145e07c407883530106143c19081710059009601281ef15c230f402e8bf8804b000c50b8a8300ba2972011c6f1000600ac0ad8ca30b7617e41848023004a1a7a011c309000600ac0ad8ca30b76165404d8033004600d4040802f181500d600180350da900ce5ac8af910c20a6a011c0030056037c5558023166900c60a1803b000d000e001825a802700f41c3814b0095000e02880450006004c00180450e92051403180310012007407e80550b920012001c01b000e0114019874903e2078c00e803b00060e0401f8059008605540574043800e000c00e87490702))) (q (ReplayFast.packedGroup 2 0x96c0048003003200440054001800e00740008051006100060038105003a041c023800d0072002403a8057000608d46898013025a388c00080048027146c017857b0049003600e800700ae026c0194007800600240038029044e01d40098381001a01a2009c007000601440ab40078012000c00e80070702) (q (ReplayFast.packedGroup 1 0x24000825b0e92000c00c800b04be09ac0028017011200546b6801f0d1e00f40078559038a01ac016829f05f217a407285c505f610f401040058002) (ReplayFast.packedGroup 0 0x3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19912 : (runProg 6 (evenMask 217) (s19912,get4 s19912 0) p19912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5281 u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,(R Z6687 u44 44),Z1037,Z1037⟩,⟨(R u49 Z2542 49),(R Z7433 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3649⟩,⟨⟨Z194,(R (R Z5747 u96 96) u112 112),Z194,Z194⟩,⟨(R (R Z1445 u84 84) u96 96),Z6845,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u127 Z2837 127),(R Z7796 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩,⟨⟨(R Z484 u26 26),(R Z6038 u70 70),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1912,(R (R Z7011 u44 44) u70 70),Z1912,Z1912⟩,Z3105,(R Z4714 u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z6274 u44 44),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2278,(R Z7176 u82 82),Z2278,Z2278⟩,Z3326,(R Z5052 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5310 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R (R Z6729 u70 70) u118 118),Z1235,Z1235⟩,⟨(R u49 Z2598 49),Z7577,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨(R Z273 u22 22),(R Z5828 u112 112),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6882,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u104 (R u88 Z2905 88) 104),(R Z4078 u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z6094 u70 70) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z7050 u82 82),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,Z3123,(R (R Z4855 u96 96) u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z6430 u44 44),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u46 Z2349 46),(R Z7237 u82 82),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3412,(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z5601 u96 96) u106 106),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z6754 u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u36 Z2664 36),(R Z7655 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3761⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5869 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6907 u70 70) u82 82),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2965,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨Z604,(R Z6151 u44 44),Z604,Z604⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z7108,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u63 Z3244 63),(R Z4928 u84 84)⟩,⟨⟨(R Z888 u26 26),(R Z6551 u44 44),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u46 Z2366 46),(R (R Z7284 u44 44) u82 82),(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3505,(R (R Z5175 u78 78) u106 106)⟩⟩,⟨⟨⟨Z139,(R (R Z5718 u96 96) u106 106),Z139,Z139⟩,⟨Z1400,(R Z6785 u85 85),Z1400,Z1400⟩,⟨(R u113 Z2743 113),(R Z7736 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3823⟩,⟨⟨(R u65 Z434 65),Z5982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1828 36),(R Z6972 u70 70),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3045 127),(R Z4530 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6211 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2146,(R Z7143 u118 118),Z2146,Z2146⟩,(R u63 Z3268 63),(R (R Z4998 u93 93) u112 112)⟩,⟨⟨Z969,(R Z6611 u44 44),Z969,Z969⟩,⟨(R u49 Z2515 49),(R Z7341 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591,(R Z5239 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5285 u84 84) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,Z6707,Z1129,Z1129⟩,⟨(R u49 Z2546 49),(R (R Z7451 u85 85) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3656⟩,⟨⟨(R u1 Z213 1),(R (R Z5751 u96 96) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1471 u30 30),Z6853,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 Z2849 127),(R Z7815 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3881⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z6062 u70 70),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1924,(R (R (R Z7029 u44 44) u70 70) u118 118),Z1924,Z1924⟩,Z3111,(R Z4733 u78 78)⟩,⟨⟨(R u79 Z749 79),Z6291,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7185 u82 82),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3352,(R (R Z5060 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5460 u96 96) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1259 u26 26),Z6738,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2621 113),Z7611,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3706⟩,⟨⟨(R u15 Z308 15),(R (R Z5843 u106 106) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6889 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2927 49),(R (R Z4122 u78 78) u84 84)⟩,⟨⟨Z576,(R Z6102 u82 82),Z576,Z576⟩,⟨(R u104 Z2004 104),Z7056,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u127 Z3164 127),(R (R Z4885 u106 106) u112 112)⟩,⟨⟨(R u79 Z789 79),Z6455,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u46 Z2353 46),(R Z7254 u82 82),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3434,(R (R Z5143 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5623,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1356,(R Z6761 u82 82),Z1356,Z1356⟩,⟨Z2669,(R Z7662 u44 44),Z2669,Z2669⟩,Z3769⟩,⟨⟨(R u88 Z385 88),(R Z5879 u70 70),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u36 Z1773 36),(R (R Z6914 u70 70) u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2987 u26 26),(R Z4326 u96 96)⟩,⟨⟨Z608,(R Z6163 u118 118),Z608,Z608⟩,⟨Z2107,(R Z7113 u44 44),Z2107,Z2107⟩,(R u127 Z3250 127),(R Z4935 u84 84)⟩,⟨⟨Z924,(R Z6563 u118 118),Z924,Z924⟩,⟨(R u46 Z2370 46),(R Z7291 u82 82),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3517,(R (R Z5186 u78 78) u126 126)⟩⟩,⟨⟨⟨Z158,(R (R Z5725 u96 96) u106 106),Z158,Z158⟩,⟨Z1404,Z6806,Z1404,Z1404⟩,⟨Z2767,Z7756,Z2767,Z2767⟩,Z3830⟩,⟨⟨(R u65 Z446 65),Z5999,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1871,(R (R Z6977 u44 44) u70 70),Z1871,Z1871⟩,(R u127 Z3056 127),(R Z4546 u96 96)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z6223 u82 82),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2156,Z7151,Z2156,Z2156⟩,(R u63 Z3272 63),(R Z5006 u96 96)⟩,⟨⟨Z978,Z6626,Z978,Z978⟩,⟨(R u49 Z2524 49),Z7385,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616,(R Z5245 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5295 u84 84) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),(R (R Z6714 u70 70) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2550 49),(R Z7462 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665⟩,⟨⟨Z256,(R (R Z5801 u106 106) u126 126),Z256,Z256⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6861 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7841,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R Z3947 u106 106)⟩,⟨⟨(R u15 Z530 15),(R Z6070 u70 70),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u46 Z1932 46),(R (R Z7036 u70 70) u118 118),(R u46 Z1932 46),(R u46 Z1932 46)⟩,Z3115,(R (R Z4764 u78 78) u112 112)⟩,⟨⟨(R u79 Z754 79),(R Z6311 u85 85),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2338,(R (R Z7194 u82 82) u85 85),Z2338,Z2338⟩,Z3375,(R (R (R Z5069 u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5484 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z6743 u44 44),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u113 Z2632 113),(R Z7632 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3742⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5849 u106 106) u112 112) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1712,(R (R Z6896 u44 44) u70 70),Z1712,Z1712⟩,(R u113 Z2946 113),(R (R Z4162 u78 78) u106 106)⟩,⟨⟨(R Z587 u44 44),Z6130,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 Z2010 104),Z7067,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3199 u30 30),(R Z4906 u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6482,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 Z2358 46),(R Z7262 u82 82),(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3465,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5637 u106 106) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1369,Z6767,Z1369,Z1369⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7676 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3794⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5955 u70 70),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1808,(R Z6920 u70 70),Z1808,Z1808⟩,(R Z2991 u26 26),(R Z4442 u106 106)⟩,⟨⟨Z612,(R Z6186 u82 82),Z612,Z612⟩,⟨(R Z2131 u106 106),Z7128,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3256 127),(R Z4959 u106 106)⟩,⟨⟨Z938,Z6579,Z938,Z938⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7299 u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3540,(R (R Z5191 u78 78) u126 126)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5734 u96 96) u106 106) u112 112),Z162,Z162⟩,⟨Z1414,Z6820,Z1414,Z1414⟩,⟨(R Z2778 u22 22),(R Z7762 u44 44),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3847⟩,⟨⟨(R u65 Z452 65),(R Z6022 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1894,(R Z6992 u70 70),Z1894,Z1894⟩,(R u127 Z3063 127),(R (R Z4658 u106 106) u112 112)⟩,⟨⟨(R u15 Z728 15),(R Z6234 u85 85),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2218,(R Z7164 u44 44),Z2218,Z2218⟩,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R Z5011 u96 96) u126 126)⟩,⟨⟨Z985,Z6663,Z985,Z985⟩,⟨(R u113 Z2528 113),Z7396,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3620,(R (R Z5260 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5303 u84 84) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6722 u70 70),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u113 Z2575 113),(R Z7467 u85 85),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3680⟩,⟨⟨Z269,(R (R Z5813 u112 112) u126 126),Z269,Z269⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6875 u44 44),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u104 Z2891 104),(R (R Z7848 u44 44) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4026⟩,⟨⟨(R u79 Z544 79),(R (R Z6082 u44 44) u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u46 Z1942 46),(R Z7044 u82 82),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3119,(R (R Z4780 u84 84) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6338 u85 85),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2342 u110 110),(R Z7228 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3392,(R (R Z5091 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5504 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1324 90),(R Z6748 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2636 113),(R Z7647 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3749⟩,⟨⟨(R u79 Z346 79),(R Z5857 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1757,(R (R Z6901 u70 70) u82 82),Z1757,Z1757⟩,(R u113 Z2955 113),(R Z4182 u78 78)⟩,⟨⟨Z600,Z6138,Z600,Z600⟩,⟨(R u104 Z2060 104),(R (R Z7080 u85 85) u118 118),(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u63 Z3235 63),(R Z4918 u78 78)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6535,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u46 Z2362 46),(R Z7269 u82 82),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3493,(R (R Z5164 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5649 u112 112) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1392,Z6778,Z1392,Z1392⟩,⟨Z2700,(R Z7681 u44 44),Z2700,Z2700⟩,Z3813⟩,⟨⟨(R u1 Z415 1),(R Z5963 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1814 u100 100),(R (R Z6938 u70 70) u85 85),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3018,(R (R Z4470 u93 93) u96 96)⟩,⟨⟨Z616,(R Z6199 u82 82),Z616,Z616⟩,⟨(R u46 Z2142 46),(R Z7135 u118 118),(R u46 Z2142 46),(R u46 Z2142 46)⟩,Z3264,(R Z4984 u106 106)⟩,⟨⟨(R Z964 u84 84),Z6598,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7331,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3561,(R (R Z5215 u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5739 u96 96) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u90 Z1423 90),(R Z6827 u118 118),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 Z2815 63),(R Z7788 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩,⟨⟨(R Z480 u26 26),(R Z6030 u70 70),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1900,(R (R Z6999 u70 70) u118 118),Z1900,Z1900⟩,(R Z3095 u44 44),(R (R Z4670 u106 106) u126 126)⟩,⟨⟨(R u15 Z739 15),Z6255,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2236,Z7171,Z2236,Z2236⟩,Z3321,(R Z5032 u112 112)⟩,⟨⟨(R Z992 u24 24),(R Z6678 u44 44),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u113 Z2533 113),(R Z7424 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3639,(R (R Z5265 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5282 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z6702 u118 118),Z1038,Z1038⟩,⟨(R u49 Z2543 49),(R Z7444 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3651⟩,⟨⟨(R u1 Z195 1),(R (R Z5748 u96 96) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1464,(R Z6846 u118 118),Z1464,Z1464⟩,⟨(R u127 Z2841 127),(R Z7809 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3875⟩,⟨⟨(R Z485 u26 26),(R (R Z6042 u70 70) u85 85),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1920,(R Z7013 u70 70),Z1920,Z1920⟩,Z3107,(R (R Z4720 u112 112) u126 126)⟩,⟨⟨(R u79 Z745 79),Z6282,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7178 u82 82),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3327,(R (R Z5053 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5312 u84 84) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1247,(R Z6730 u70 70),Z1247,Z1247⟩,⟨(R u49 Z2607 49),Z7596,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3701⟩,⟨⟨Z300,(R Z5832 u112 112),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6883 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2912,(R Z4094 u106 106)⟩,⟨⟨(R u79 Z557 79),(R (R Z6095 u70 70) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1977,(R (R Z7051 u82 82) u118 118),Z1977,Z1977⟩,(R u63 Z3128 63),(R Z4856 u96 96)⟩,⟨⟨(R u15 Z766 15),Z6438,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u46 Z2350 46),(R Z7248 u82 82),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3417,(R (R Z5139 u78 78) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5604 u96 96) u112 112),Z88,Z88⟩,⟨Z1341,(R Z6755 u82 82),Z1341,Z1341⟩,⟨Z2665,Z7657,Z2665,Z2665⟩,Z3762⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5870 u112 112) u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1763 u106 106),(R (R Z6908 u70 70) u82 82),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2966,(R Z4242 u84 84)⟩,⟨⟨Z605,Z6158,Z605,Z605⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),Z7109,(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,(R u63 Z3247 63),(R (R Z4930 u84 84) u106 106)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6558,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u46 Z2367 46),(R (R (R Z7285 u44 44) u82 82) u118 118),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3506,(R (R Z5176 u78 78) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5721 u96 96) u112 112),Z141,Z141⟩,⟨Z1401,(R (R Z6788 u44 44) u85 85),Z1401,Z1401⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7739 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3826⟩,⟨⟨(R u65 Z437 65),Z5990,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u36 Z1834 36),(R Z6973 u70 70),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3049 127),(R (R Z4537 u96 96) u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R Z6214 u44 44) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u46 Z2153 46),Z7144,(R u46 Z2153 46),(R u46 Z2153 46)⟩,(R u63 Z3269 63),(R Z5003 u96 96)⟩,⟨⟨Z972,Z6619,Z972,Z972⟩,⟨(R u49 Z2518 49),Z7342,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613,(R (R Z5240 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5288 u84 84) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1141,(R Z6710 u118 118),Z1141,Z1141⟩,⟨(R u49 Z2547 49),(R Z7452 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3660⟩,⟨⟨(R u65 Z233 65),(R (R Z5752 u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1553,(R Z6854 u118 118),Z1553,Z1553⟩,⟨(R u127 Z2850 127),(R Z7817 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3882⟩,⟨⟨(R u15 Z518 15),(R Z6063 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u46 Z1929 46),(R (R Z7030 u44 44) u70 70),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3112,(R Z4740 u96 96)⟩,⟨⟨(R u79 Z750 79),(R Z6298 u85 85),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R Z7186 u82 82) u118 118),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,Z3357,(R (R (R Z5062 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5461 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1264 90),Z6739,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2622 113),Z7622,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3716⟩,⟨⟨(R u15 Z309 15),(R (R Z5846 u106 106) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6891 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2932 49),(R (R Z4123 u78 78) u84 84)⟩,⟨⟨Z577,(R Z6103 u82 82),Z577,Z577⟩,⟨(R u104 Z2006 104),Z7060,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R (R Z3175 u93 93) u126 126),(R Z4894 u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6458,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u46 Z2354 46),(R (R Z7255 u82 82) u118 118),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3437,(R (R (R Z5144 u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5628 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1362,(R (R Z6762 u82 82) u118 118),Z1362,Z1362⟩,⟨Z2678,(R Z7665 u118 118),Z2678,Z2678⟩,Z3771⟩,⟨⟨(R u104 Z386 104),Z5915,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u36 Z1774 36),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R Z2988 u26 26),(R Z4354 u112 112)⟩,⟨⟨Z609,(R Z6170 u82 82),Z609,Z609⟩,⟨Z2108,Z7115,Z2108,Z2108⟩,(R u127 Z3252 127),(R (R Z4936 u84 84) u126 126)⟩,⟨⟨Z934,Z6566,Z934,Z934⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7292 u82 82) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3524,(R (R Z5187 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5728 u96 96) u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1411,Z6815,Z1411,Z1411⟩,⟨(R Z2775 u22 22),Z7758,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3831⟩,⟨⟨(R u65 Z447 65),Z6007,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1879,(R Z6979 u70 70),Z1879,Z1879⟩,(R u127 Z3057 127),(R (R Z4550 u96 96) u126 126)⟩,⟨⟨Z682,(R (R Z6226 u82 82) u118 118),Z682,Z682⟩,⟨Z2189,(R Z7158 u44 44),Z2189,Z2189⟩,(R u63 Z3273 63),(R (R Z5008 u96 96) u112 112)⟩,⟨⟨Z979,Z6627,Z979,Z979⟩,⟨(R u113 Z2525 113),(R Z7389 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3617,(R (R Z5246 u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5296 u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),(R Z6715 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u49 Z2551 49),(R (R Z7463 u44 44) u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3666⟩,⟨⟨Z258,(R Z5803 u112 112),Z258,Z258⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6869 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7842 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3974⟩,⟨⟨(R u15 Z531 15),(R Z6071 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u46 Z1933 46),(R Z7037 u82 82),(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3116,(R Z4765 u78 78)⟩,⟨⟨(R u79 Z757 79),(R Z6318 u85 85),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2339,(R (R Z7199 u82 82) u85 85),Z2339,Z2339⟩,Z3376,(R (R Z5070 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5487 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1318 90),Z6745,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2633 113),Z7643,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3745⟩,⟨⟨(R u79 Z331 79),(R Z5850 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u36 Z1723 36),(R Z6898 u70 70),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2947 113),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R Z590 u44 44),Z6131,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u104 Z2013 104),(R Z7070 u85 85),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3232 63),(R Z4908 u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6486 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 Z2359 46),(R (R Z7263 u82 82) u118 118),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3488,(R (R Z5158 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5639 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1388,(R Z6774 u44 44),Z1388,Z1388⟩,⟨(R (R Z2697 u84 84) u100 100),Z7677,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3795⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5958,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1811,(R Z6929 u70 70),Z1811,Z1811⟩,(R u90 Z2995 90),Z4458⟩,⟨⟨Z613,(R Z6194 u82 82),Z613,Z613⟩,⟨(R Z2133 u106 106),Z7131,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3257 127),(R Z4965 u126 126)⟩,⟨⟨Z940,Z6590,Z940,Z940⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7304 u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3542,(R (R Z5192 u78 78) u126 126)⟩⟩,⟨⟨⟨Z172,(R (R Z5735 u96 96) u106 106),Z172,Z172⟩,⟨(R Z1415 u26 26),Z6821,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2779 u22 22),(R Z7766 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3848⟩,⟨⟨Z455,(R Z6023 u118 118),Z455,Z455⟩,⟨Z1896,(R Z6993 u70 70),Z1896,Z1896⟩,Z3071,(R (R Z4659 u106 106) u112 112)⟩,⟨⟨(R u15 Z730 15),Z6242,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2223,(R (R Z7165 u44 44) u118 118),Z2223,Z2223⟩,Z3317,(R Z5022 u106 106)⟩,⟨⟨Z986,(R Z6666 u118 118),Z986,Z986⟩,⟨(R u113 Z2529 113),(R Z7397 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3632,(R (R (R Z5261 u84 84) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5307 u84 84) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6723 u70 70),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7480 u44 44) u85 85),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3683⟩,⟨⟨(R Z270 u22 22),Z5814,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6876 u44 44) u118 118),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7852 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z4042⟩,⟨⟨(R u79 Z545 79),(R (R Z6083 u44 44) u70 70),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1943,(R Z7045 u82 82),Z1943,Z1943⟩,Z3120,(R Z4782 u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z6346 u85 85),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2343 u110 110),(R (R Z7233 u44 44) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3395,(R (R Z5116 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5505 u112 112) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z6749 u82 82) u85 85),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2645,Z7649,Z2645,Z2645⟩,Z3756⟩,⟨⟨Z349,(R Z5863 u112 112),Z349,Z349⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z6902 u70 70) u82 82) u85 85),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u113 Z2956 113),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨Z601,Z6139,Z601,Z601⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R Z7081 u85 85),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,(R u63 Z3238 63),(R (R Z4920 u78 78) u126 126)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z6539,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u46 Z2363 46),(R (R Z7270 u82 82) u118 118),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3495,(R (R Z5168 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5659 u93 93) u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1393,(R Z6781 u85 85),Z1393,Z1393⟩,⟨(R u49 Z2706 49),(R Z7685 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3814⟩,⟨⟨(R u1 Z420 1),Z5966,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1815 u100 100),(R Z6959 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z3024 63),(R (R Z4486 u93 93) u106 106)⟩,⟨⟨Z617,(R Z6202 u82 82),Z617,Z617⟩,⟨(R u46 Z2143 46),Z7136,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u63 Z3265 63),(R Z4987 u112 112)⟩,⟨⟨(R Z965 u84 84),Z6599,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u49 Z2510 49),Z7333,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3575,(R (R Z5218 u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5742 u96 96) u126 126),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u90 Z1424 90),Z6828,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2824 63),(R (R Z7789 u44 44) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3862⟩,⟨⟨Z481,(R Z6031 u70 70),Z481,Z481⟩,⟨Z1901,(R Z7000 u70 70),Z1901,Z1901⟩,(R Z3096 u44 44),(R (R Z4672 u106 106) u126 126)⟩,⟨⟨(R u15 Z741 15),Z6262,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2238,(R Z7172 u118 118),Z2238,Z2238⟩,Z3322,(R (R Z5038 u106 106) u112 112)⟩,⟨⟨(R Z993 u24 24),(R (R Z6682 u44 44) u118 118),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u113 Z2538 113),(R Z7426 u85 85),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641,(R (R Z5266 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5283 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z6703 u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2544 49),(R Z7445 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3652⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5749 u96 96) u112 112) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1465,Z6847,Z1465,Z1465⟩,⟨(R u127 Z2846 127),(R (R Z7810 u44 44) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3879⟩,⟨⟨(R u90 Z488 90),(R Z6050 u70 70),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1922,(R (R Z7014 u70 70) u118 118),Z1922,Z1922⟩,Z3108,Z4722⟩,⟨⟨(R u79 Z747 79),(R Z6286 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R Z7180 u82 82),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3328,Z5054⟩⟩,⟨⟨⟨Z35,(R Z5436 u106 106),Z35,Z35⟩,⟨Z1254,(R Z6731 u82 82),Z1254,Z1254⟩,⟨(R u49 Z2609 49),Z7604,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3703⟩,⟨⟨(R u15 Z302 15),(R (R Z5834 u112 112) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6884 u70 70) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2920 49),Z4114⟩,⟨⟨Z565,(R Z6098 u70 70),Z565,Z565⟩,⟨(R Z2001 u40 40),(R Z7052 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3140 63),(R (R Z4858 u96 96) u126 126)⟩,⟨⟨(R u15 Z767 15),(R Z6442 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u46 Z2351 46),(R Z7251 u82 82),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3418,(R (R Z5140 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5606 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R Z6756 u82 82),Z1343,Z1343⟩,⟨(R u36 Z2666 36),(R Z7658 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3763⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5871 u112 112) u126 126),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1765,(R (R Z6909 u70 70) u82 82),Z1765,Z1765⟩,Z2976,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨Z606,Z6159,Z606,Z606⟩,⟨Z2104,Z7110,Z2104,Z2104⟩,(R u127 Z3248 127),(R (R Z4933 u84 84) u112 112)⟩,⟨⟨Z917,Z6559,Z917,Z917⟩,⟨(R u46 Z2368 46),(R (R Z7286 u44 44) u82 82),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3510,(R (R (R Z5177 u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z5723 u96 96),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1402,(R Z6790 u85 85),Z1402,Z1402⟩,⟨Z2755,(R Z7743 u44 44),Z2755,Z2755⟩,Z3828⟩,⟨⟨(R u65 Z440 65),Z5991,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6974 u70 70),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,(R u127 Z3050 127),(R (R Z4538 u96 96) u112 112)⟩,⟨⟨(R u79 Z657 79),(R (R Z6215 u44 44) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u46 Z2154 46),(R Z7147 u44 44),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u63 Z3270 63),(R Z5004 u96 96)⟩,⟨⟨Z973,(R Z6622 u118 118),Z973,Z973⟩,⟨(R u49 Z2521 49),Z7359,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3614,(R (R Z5243 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5292 u84 84) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1142,(R Z6711 u118 118),Z1142,Z1142⟩,⟨(R u49 Z2548 49),(R Z7453 u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3661⟩,⟨⟨(R u65 Z238 65),(R Z5797 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6858 u44 44),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),(R (R Z7835 u44 44) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3885⟩,⟨⟨(R u15 Z519 15),(R Z6066 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1930,(R (R Z7034 u70 70) u118 118),Z1930,Z1930⟩,Z3113,(R Z4747 u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6302 u85 85),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2295,(R Z7187 u82 82),Z2295,Z2295⟩,Z3372,(R (R Z5064 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5463 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1265 90),Z6740,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2623 113),(R Z7626 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3719⟩,⟨⟨(R u15 Z314 15),(R (R Z5847 u106 106) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6892 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2940 113),(R Z4138 u78 78)⟩,⟨⟨Z579,Z6106,Z579,Z579⟩,⟨(R u104 Z2007 104),Z7065,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3188,(R Z4898 u112 112)⟩,⟨⟨Z811,(R Z6474 u44 44),Z811,Z811⟩,⟨(R u46 Z2355 46),(R Z7256 u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,Z3456,(R (R Z5145 u78 78) u96 96)⟩⟩,⟨⟨⟨Z113,(R (R Z5634 u106 106) u112 112),Z113,Z113⟩,⟨Z1364,(R Z6763 u82 82),Z1364,Z1364⟩,⟨(R Z2694 u100 100),Z7666,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3773⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5935 u44 44),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1785,(R (R Z6916 u70 70) u82 82),Z1785,Z1785⟩,(R Z2989 u26 26),(R Z4422 u93 93)⟩,⟨⟨Z610,(R (R Z6174 u82 82) u85 85),Z610,Z610⟩,⟨Z2121,(R Z7116 u118 118),Z2121,Z2121⟩,(R u127 Z3253 127),(R Z4955 u96 96)⟩,⟨⟨Z935,Z6567,Z935,Z935⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7294 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3536,(R (R Z5188 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5731 u96 96) u126 126),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1412,Z6817,Z1412,Z1412⟩,⟨(R Z2776 u22 22),(R Z7760 u44 44),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3832⟩,⟨⟨(R u65 Z449 65),(R Z6010 u44 44),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1892,(R (R Z6980 u70 70) u118 118),Z1892,Z1892⟩,(R u127 Z3061 127),(R Z4593 u106 106)⟩,⟨⟨(R u46 Z689 46),(R Z6230 u82 82),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R Z2214 u44 44),Z7160,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3274 63),(R Z5009 u96 96)⟩,⟨⟨Z980,(R Z6654 u44 44),Z980,Z980⟩,⟨(R u113 Z2526 113),(R (R Z7390 u44 44) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3618,(R (R (R Z5254 u84 84) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5297 u84 84) u106 106) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),(R Z6719 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2569 113),(R Z7465 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3668⟩,⟨⟨Z262,(R Z5807 u112 112),Z262,Z262⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6871,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7846 u44 44) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3998⟩,⟨⟨(R u79 Z539 79),(R Z6078 u70 70),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1934,(R Z7041 u82 82),Z1934,Z1934⟩,Z3117,(R Z4771 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z6319 u85 85),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2340,(R Z7224 u82 82),Z2340,Z2340⟩,Z3378,(R (R Z5071 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5490 u106 106) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6746 u118 118),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2634 113),Z7644,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3746⟩,⟨⟨(R u79 Z340 79),(R (R Z5851 u106 106) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u36 Z1726 36),(R (R Z6899 u70 70) u118 118),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u113 Z2952 113),(R (R Z4174 u78 78) u112 112)⟩,⟨⟨Z595,Z6134,Z595,Z595⟩,⟨Z2029,(R Z7072 u85 85),Z2029,Z2029⟩,(R u63 Z3233 63),(R (R Z4910 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6491,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u46 Z2360 46),(R Z7264 u82 82),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3489,(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5647 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1389,Z6776,Z1389,Z1389⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7679 u44 44),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3800⟩,⟨⟨Z406,Z5959,Z406,Z406⟩,⟨(R Z1812 u100 100),(R (R Z6930 u70 70) u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u90 Z3006 90),Z4462⟩,⟨⟨Z614,(R Z6195 u82 82),Z614,Z614⟩,⟨(R Z2134 u106 106),(R Z7132 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3259 127),(R Z4980 u96 96)⟩,⟨⟨Z941,(R Z6594 u118 118),Z941,Z941⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7306 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3553,(R (R Z5211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5736 u96 96) u106 106),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1416 u26 26),(R Z6824 u44 44),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2806,Z7767,Z2806,Z2806⟩,Z3854⟩,⟨⟨Z459,Z6026,Z459,Z459⟩,⟨Z1897,(R (R Z6996 u44 44) u70 70),Z1897,Z1897⟩,Z3086,(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R u15 Z731 15),Z6246,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2229,(R Z7166 u44 44),Z2229,Z2229⟩,Z3318,(R Z5025 u112 112)⟩,⟨⟨Z990,(R Z6667 u118 118),Z990,Z990⟩,⟨(R u113 Z2530 113),(R Z7415 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3635,(R (R Z5262 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5308 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6726 u44 44) u70 70),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2594,(R (R (R Z7481 u44 44) u85 85) u118 118),Z2594,Z2594⟩,Z3684⟩,⟨⟨(R Z271 u22 22),(R (R Z5819 u106 106) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1629 u30 30),(R Z6877 u44 44),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u104 Z2902 104),(R Z4046 u126 126)⟩,⟨⟨(R u79 Z550 79),(R Z6090 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u46 Z1944 46),(R Z7047 u82 82),(R u46 Z1944 46),(R u46 Z1944 46)⟩,Z3121,(R Z4834 u112 112)⟩,⟨⟨(R u15 Z763 15),Z6410,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2344 u110 110),(R Z7235 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3397,(R (R Z5120 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5591 u93 93) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z6751 u82 82),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2647,(R Z7650 u118 118),Z2647,Z2647⟩,Z3758⟩,⟨⟨Z353,(R Z5864 u112 112),Z353,Z353⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z6904 u70 70) u82 82),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u113 Z2958 113),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨Z602,Z6147,Z602,Z602⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z7101,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,(R u63 Z3241 63),(R Z4924 u84 84)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z6546,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u46 Z2364 46),(R Z7271 u82 82),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3496,(R (R Z5173 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5689 u93 93) u106 106) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,(R Z6783 u85 85),Z1394,Z1394⟩,⟨(R u49 Z2707 49),Z7686,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3816⟩,⟨⟨(R u1 Z423 1),(R Z5970 u85 85),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u36 Z1821 36),(R (R Z6969 u70 70) u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z3025 63),(R Z4506 u93 93)⟩,⟨⟨(R u15 Z620 15),(R Z6203 u82 82),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2144,(R Z7140 u44 44),Z2144,Z2144⟩,(R u63 Z3266 63),Z4989⟩,⟨⟨(R Z966 u84 84),Z6606,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u49 Z2511 49),(R Z7338 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3585,(R (R Z5236 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5744 u96 96),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1430,Z6842,Z1430,Z1430⟩,⟨(R u63 Z2826 63),(R Z7790 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3864⟩,⟨⟨(R Z482 u26 26),(R (R Z6034 u70 70) u82 82),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1905,(R Z7006 u70 70),Z1905,Z1905⟩,(R Z3097 u44 44),Z4686⟩,⟨⟨(R u79 Z742 79),Z6263,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2240,(R (R Z7173 u82 82) u85 85),Z2240,Z2240⟩,Z3324,(R Z5039 u106 106)⟩,⟨⟨(R Z995 u24 24),(R (R Z6683 u44 44) u118 118),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u113 Z2540 113),(R (R Z7429 u44 44) u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3642,(R (R (R Z5267 u84 84) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5284 u84 84) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),Z6706,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2545 49),(R Z7450 u85 85),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3654⟩,⟨⟨(R u1 Z201 1),(R Z5750 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1470 u30 30),(R Z6851 u44 44),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 Z2847 127),(R Z7811 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3880⟩,⟨⟨(R u90 Z499 90),(R Z6054 u70 70),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1923,(R (R Z7028 u44 44) u70 70),Z1923,Z1923⟩,Z3109,(R Z4730 u126 126)⟩,⟨⟨(R u79 Z748 79),Z6290,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z7183 u44 44) u82 82),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3342,(R Z5055 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5457 u96 96) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1257 u26 26),Z6736,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2610 49),(R Z7610 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3704⟩,⟨⟨(R u15 Z305 15),(R (R Z5839 u106 106) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6885 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2921 49),(R Z4118 u126 126)⟩,⟨⟨Z567,(R Z6099 u70 70),Z567,Z567⟩,⟨(R Z2002 u40 40),(R Z7053 u85 85),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3162 127),(R Z4872 u112 112)⟩,⟨⟨(R u15 Z768 15),Z6454,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u46 Z2352 46),(R (R Z7252 u44 44) u82 82),(R u46 Z2352 46),(R u46 Z2352 46)⟩,Z3420,(R (R (R Z5141 u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5607 u96 96) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,(R (R Z6759 u44 44) u82 82),Z1355,Z1355⟩,⟨(R u36 Z2667 36),Z7659,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3765⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5875,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u36 Z1770 36),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2977,(R (R Z4251 u84 84) u126 126)⟩,⟨⟨Z607,(R Z6162 u118 118),Z607,Z607⟩,⟨Z2105,Z7112,Z2105,Z2105⟩,(R u127 Z3249 127),(R Z4934 u84 84)⟩,⟨⟨Z922,(R Z6562 u118 118),Z922,Z922⟩,⟨(R u46 Z2369 46),(R (R Z7290 u82 82) u118 118),(R u46 Z2369 46),(R u46 Z2369 46)⟩,Z3515,(R (R Z5183 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z5724 u96 96) u126 126),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1403,(R (R Z6791 u85 85) u118 118),Z1403,Z1403⟩,⟨Z2764,(R Z7746 u118 118),Z2764,Z2764⟩,Z3829⟩,⟨⟨(R u65 Z441 65),Z5994,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6976 u70 70),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,(R u127 Z3051 127),(R (R Z4539 u96 96) u112 112)⟩,⟨⟨(R u79 Z659 79),(R Z6222 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u46 Z2155 46),(R Z7150 u118 118),(R u46 Z2155 46),(R u46 Z2155 46)⟩,(R u63 Z3271 63),(R (R Z5005 u96 96) u106 106)⟩,⟨⟨Z974,(R Z6623 u118 118),Z974,Z974⟩,⟨(R u49 Z2522 49),(R Z7365 u44 44),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3615,(R Z5244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),(R Z6713 u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2549 49),(R Z7458 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3663⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5798 u106 106) u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6860,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2859,(R Z7836 u44 44),Z2859,Z2859⟩,Z3899⟩,⟨⟨(R u15 Z529 15),(R Z6067 u70 70),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1931,(R Z7035 u70 70),Z1931,Z1931⟩,Z3114,(R (R Z4757 u78 78) u96 96)⟩,⟨⟨(R u79 Z752 79),(R Z6310 u85 85),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u46 Z2300 46),(R (R Z7190 u82 82) u85 85),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3373,(R (R (R Z5066 u78 78) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5477 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u93 93),Z6742,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u113 Z2624 113),Z7631,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3721⟩,⟨⟨(R u15 Z317 15),(R (R Z5848 u106 106) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6893 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2943 113),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨Z586,Z6122,Z586,Z586⟩,⟨(R u104 Z2009 104),(R Z7066 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u46 Z3194 46),(R (R Z4900 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6476 u44 44),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u46 Z2357 46),(R (R Z7260 u44 44) u82 82),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3460,(R (R Z5146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5636 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,(R Z6764 u85 85),Z1366,Z1366⟩,⟨(R Z2695 u84 84),(R Z7673 u44 44),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3774⟩,⟨⟨(R u88 Z396 88),(R Z5954 u70 70),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1791,(R Z6919 u70 70),Z1791,Z1791⟩,(R Z2990 u26 26),(R Z4426 u96 96)⟩,⟨⟨Z611,(R Z6182 u82 82),Z611,Z611⟩,⟨(R Z2130 u106 106),Z7117,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3254 127),Z4958⟩,⟨⟨Z936,Z6571,Z936,Z936⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7295 u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3539,(R (R (R Z5189 u78 78) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5733 u96 96) u106 106),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1413,Z6819,Z1413,Z1413⟩,⟨(R Z2777 u22 22),(R (R Z7761 u44 44) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3842⟩,⟨⟨(R u65 Z450 65),Z6018,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1893,(R Z6981 u70 70),Z1893,Z1893⟩,(R u127 Z3062 127),(R (R Z4657 u106 106) u112 112)⟩,⟨⟨(R Z692 u30 30),(R Z6231 u82 82),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2217,Z7162,Z2217,Z2217⟩,(R u127 Z3295 127),(R Z5010 u96 96)⟩,⟨⟨Z984,Z6662,Z984,Z984⟩,⟨(R u113 Z2527 113),(R Z7395 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3619,(R (R Z5259 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5299 u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u85 85),(R Z6721 u70 70),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u113 Z2570 113),(R (R Z7466 u85 85) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3670⟩,⟨⟨(R Z268 u22 22),(R Z5811 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6873,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7847 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u79 Z543 79),(R Z6079 u70 70),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u46 Z1941 46),(R Z7043 u82 82),(R u46 Z1941 46),(R u46 Z1941 46)⟩,Z3118,(R (R Z4773 u84 84) u96 96)⟩,⟨⟨(R u15 Z760 15),(R (R Z6330 u44 44) u85 85),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2341,(R Z7226 u82 82),Z2341,Z2341⟩,Z3380,(R (R (R Z5072 u78 78) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5491 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6747,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2635 113),Z7646,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3747⟩,⟨⟨(R u79 Z343 79),(R (R Z5852 u106 106) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1737,(R Z6900 u70 70),Z1737,Z1737⟩,(R u113 Z2953 113),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨Z599,Z6135,Z599,Z599⟩,⟨(R u104 Z2059 104),(R Z7074 u85 85),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u63 Z3234 63),(R (R Z4917 u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6534,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u46 Z2361 46),(R (R Z7267 u44 44) u82 82),(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3491,(R (R Z5161 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5648 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1390,(R Z6777 u118 118),Z1390,Z1390⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7680 u44 44) u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3810⟩,⟨⟨(R u1 Z414 1),(R Z5962 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1813 u100 100),(R Z6931 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3012 u106 106) u126 126),(R Z4466 u126 126)⟩,⟨⟨Z615,(R Z6198 u82 82),Z615,Z615⟩,⟨(R u46 Z2141 46),Z7134,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u127 Z3263 127),Z4982⟩,⟨⟨Z961,(R Z6595 u118 118),Z961,Z961⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7330 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3560,(R Z5214 u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5737 u96 96) u106 106) u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1418 u26 26),Z6826,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 Z2814 63),(R Z7768 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩,⟨⟨Z472,Z6027,Z472,Z472⟩,⟨Z1899,(R Z6998 u70 70),Z1899,Z1899⟩,(R Z3092 u44 44),(R Z4666 u106 106)⟩,⟨⟨(R u15 Z735 15),Z6254,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2230,(R Z7170 u118 118),Z2230,Z2230⟩,Z3320,(R Z5028 u126 126)⟩,⟨⟨(R Z991 u24 24),Z6671,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u113 Z2531 113),(R Z7422 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637,(R (R (R Z5264 u84 84) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5309 u84 84) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z6728 u70 70),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u49 Z2597 49),(R Z7573 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3686⟩,⟨⟨(R Z272 u22 22),(R Z5824 u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6881 u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u104 (R u88 Z2904 88) 104),Z4070⟩,⟨⟨(R u79 Z551 79),(R Z6091 u70 70),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z1951 104),(R (R Z7048 u44 44) u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3122,(R (R Z4852 u96 96) u106 106)⟩,⟨⟨(R u15 Z764 15),Z6411,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2345 u110 110),(R (R Z7236 u82 82) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3399,(R (R Z5123 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5599 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z6752 u82 82),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2656,Z7651,Z2656,Z2656⟩,Z3760⟩,⟨⟨Z354,(R (R Z5865 u112 112) u126 126),Z354,Z354⟩,⟨(R Z1761 u100 100),(R (R Z6905 u70 70) u82 82),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2961,(R (R Z4211 u84 84) u96 96)⟩,⟨⟨Z603,(R Z6150 u44 44),Z603,Z603⟩,⟨(R u104 (R Z2079 u100 100) 104),Z7106,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,(R u63 Z3242 63),(R (R Z4926 u84 84) u96 96)⟩,⟨⟨(R Z887 u22 22),Z6547,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u46 Z2365 46),(R Z7282 u82 82),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3498,(R (R (R Z5174 u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5702 u93 93) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1399,(R Z6784 u85 85),Z1399,Z1399⟩,⟨(R u49 Z2719 49),(R Z7687 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3817⟩,⟨⟨(R u1 Z426 1),Z5978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1822 36),(R Z6970 u70 70),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3037 63),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u15 Z621 15),(R Z6210 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2145,Z7142,Z2145,Z2145⟩,(R u63 Z3267 63),(R Z4990 u126 126)⟩,⟨⟨(R Z967 u84 84),Z6607,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u49 Z2514 49),Z7340,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589,(R Z5238 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5746 u96 96) u126 126),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u90 Z1436 90),(R Z6843 u44 44),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 Z2834 127),(R Z7794 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩,⟨⟨(R Z483 u26 26),(R (R Z6035 u70 70) u82 82),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1906,(R Z7008 u70 70),Z1906,Z1906⟩,Z3100,(R Z4710 u112 112)⟩,⟨⟨(R u79 Z743 79),Z6270,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2241,(R Z7175 u82 82),Z2241,Z2241⟩,Z3325,(R Z5051 u112 112)⟩,⟨⟨(R Z996 u24 24),(R Z6686 u44 44),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2541,(R Z7431 u85 85),Z2541,Z2541⟩,Z3644,(R (R Z5278 u84 84) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19912 ok19912)
