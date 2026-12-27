import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s29466 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 702645109048705048) (lf 1564823) (lf 1564823)) (node (lf 14698504331) (lf 860285394489851912) (lf 14698504331) (lf 14698504331)) (node (lf 7986896947) (lf 7231952413996934955016) (lf 7986896947) (lf 7986896947))) (node (node (lf 9739988966106397196292) (lf 136350381572112) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1548429) (lf 900805692213280796) (lf 1548429) (lf 1548429)) (node (lf 1108007568553951430) (lf 882786895388991508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 8707908114877520871436) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 981886984287633466) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732695606) (lf 963883575726948398) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1135030266232520860) (lf 860285396771553322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 909828284765110308) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 1135043458626453624) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 963883575726948416) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1044943972181205062) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 8117414170323392626744) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 6863008534118911098904) (lf 15100813465) (lf 15100813465)) (node (lf 1810573) (lf 1004423672310235144) (lf 1810573) (lf 1810573)) (node (lf 16980582629) (lf 8707745983091911983112) (lf 16980582629) (lf 16980582629))) (node (node (lf 2885902347) (lf 1116999920173121560) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 9150422815860589019164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991329) (lf 1044916484390510612) (lf 991329) (lf 991329)) (node (lf 139105067049149) (lf 7231889370199221420052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312403) (lf 119859854393408) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232307) (lf 7379535399074901999670) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 1044940128856637490) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 1062957271447273508) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 85766202163216) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768226848834) (lf 9298086864632337252424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016101) (lf 1044957723190165586) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 8117450201319434911804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 927825091357048856) (lf 30239724199943) (lf 30239724199943)) (node (lf 1843401) (lf 860290892316508172) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 89620667564060) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1548473) (lf 8265105201110486532124) (lf 1548473) (lf 1548473)) (node (lf 104576584825607806998102042) (lf 108858027065380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 8560136008302017871892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 1135017065582231587) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1004410481660166204) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 8707709970787567370278) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730843) (lf 1116992771199516688) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899528773) (lf 8265105228598277226574) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 8559919828922833928200) (lf 16846250187) (lf 16846250187)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 89620666875920) (lf 9597689991) (lf 9597689991)) (node (lf 1908873) (lf 9150512885654113337368) (lf 1908873) (lf 1908873)) (node (lf 680005) (lf 1044912086343999500) (lf 680005) (lf 680005)) (node (lf 1153058410315186360) (lf 6936804511016068513804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239495) (lf 136350381572142) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 927843783054671918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 882796790993641510) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 8560235087493820203028) (lf 8658067577) (lf 8658067577))) (node (node (lf 88520954912905) (lf 1117010368419266646) (lf 88520954912905) (lf 88520954912905)) (node (lf 2072765) (lf 9150485882748046737466) (lf 2072765) (lf 2072765)) (node (lf 1941733) (lf 990899676537126980) (lf 1941733) (lf 1941733)) (node (lf 3326247) (lf 7231952437086679138354) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 113257214492688) (lf 778273) (lf 778273)) (node (lf 13490495625) (lf 1135030259722092640) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1044909887320260616) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 8707908153360427843666) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3309929) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 702645112269930520) (lf 2214830105) (lf 2214830105)) (node (lf 1663173) (lf 882810539452432392) (lf 1663173) (lf 1663173)) (node (lf 2023667) (lf 8560117987306438590472) (lf 2023667) (lf 2023667))) (node (node (lf 9740205143287027277828) (lf 837759151089598488) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 1116978477548290076) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 891794096455729172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019293) (lf 846758097832935444) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161191059) (lf 1116994973108994106) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 1135020364117164078) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 891806191083634730) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1062950674377408548) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 837753097467133968) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 1008923970718318656) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 945866978798223434) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 7748515317645549535288) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 8043600154838469885976) (lf 319523) (lf 319523)) (node (lf 15906414733) (lf 1062972116733624328) (lf 15906414733) (lf 15906414733)) (node (lf 138555110080740) (lf 8117477194329896861704) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11476770955) (lf 837759151358033948) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 85769423683612) (lf 12282388627) (lf 12282388627)) (node (lf 991257) (lf 1062972117538930708) (lf 991257) (lf 991257)) (node (lf 141304224522429) (lf 7231925398996240449556) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537312389) (lf 13087146048) (lf 10537312389) (lf 10537312389)) (node (lf 67623924949035) (lf 927841584031465526) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 882810542673657912) (lf 942183) (lf 942183)) (node (lf 3457297) (lf 1044956066809085988) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 1134992876326060048) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 9298122893429356281928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1062970471157170268) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 8117459208518689669180) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 10939293712) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 83570400428056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7718264915) (lf 891817738975625228) (lf 7718264915) (lf 7718264915)) (node (lf 16577781943) (lf 8707529812508821061644) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 100066497314862) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 1008892085954936860) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 122609640030244) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 7748515297854340235284) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 963883583041880142) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311901) (lf 9150566945342316298294) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 990895278490615868) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 6936777505910978658346) (lf 3490079) (lf 3490079))) (node (node (lf 121508719763613) (lf 1008908577555300368) (lf 121508719763613) (lf 121508719763613)) (node (lf 4899528713) (lf 9150593980134220103758) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 6936642379230459625480) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 8560235113882099269700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 102265520603152) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 9150548914451132366872) (lf 58827831894059) (lf 58827831894059)) (node (lf 5570600981) (lf 105013292859412) (lf 5570600981) (lf 5570600981)) (node (lf 8389615675) (lf 7305757406889440149516) (lf 8389615675) (lf 8389615675))) (node (node (lf 113259295359110) (lf 107214598045750) (lf 113259295359110) (lf 113259295359110)) (node (lf 135801968418967) (lf 1135009369000722478) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 891817740720455718) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 8707908119275567382548) (lf 8658034801) (lf 8658034801))) (node (node (lf 720660063086346376) (lf 1008926176385433690) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 9298086856935755857978) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 1044957722250641476) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 8707709977384637136946) (lf 3309867) (lf 3309867))) (node (node (lf 778255) (lf 1117010363385823248) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 105014501302310) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 7231889363602151653384) (lf 7449960495) (lf 7449960495)) (lf 3342685)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 837753097467314200) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 891787499385962504) (lf 14832722117) (lf 14832722117)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 107212584779800) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594852390) (lf 7379517370382741323804) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 712729) (lf 1004413777510744084) (lf 712729) (lf 712729)) (node (lf 14020102025499227553852) (lf 990873288056274964) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14161240211) (lf 109962102112320) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 1008926169741606958) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 828760194346844210) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 990895278289027108) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 963853888912556048) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1117015860944044096) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 1004423676739420234) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 7748524324844804292664) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 837753097870065688) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 105012755988492) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147447) (lf 8707809033486695284744) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 900809546141335580) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 8265042150715703230492) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120770585) (lf 105015306240036) (lf 8120770585) (lf 8120770585)) (node (lf 9445872513899808129212) (lf 7453313349478921994260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838675991) (lf 138551552344128) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 1116992771199598646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 945860937456959544) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 6936777503711955402790) (lf 3293461) (lf 3293461))) (node (node (lf 85837127537679366701088780) (lf 113254932529168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 9298140907827865796680) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 5460866824533992112136) (lf 8255266891) (lf 8255266891)) (node (lf 3195205) (lf 8560199080687033729084) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 10939293760) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 8043681219631762702360) (lf 15503515783) (lf 15503515783)) (node (lf 133605361377491) (lf 909804096918732812) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147497) (lf 891789696731217932) (lf 8121147497) (lf 8121147497))) (node (node (lf 1155205) (lf 13086752814) (lf 1155205) (lf 1155205)) (node (lf 31339772698647) (lf 1134992876326748188) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 127556167467044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 7453376399873705295892) (lf 2056415) (lf 2056415))) (node (node (lf 31338296188949) (lf 1135020366734786638) (lf 31338296188949) (lf 31338296188949)) (node (lf 1423205656265465884) (lf 9298276005921082507318) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707709972986590625834) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 136347495432208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 1008923971792142422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639371844329750628) (lf 8117233999950018412552) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 7748542346939895201862) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 109964249595920) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 1008889886931681304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241689621) (lf 1004393986301149204) (lf 6241689621) (lf 6241689621)) (node (lf 8255135803) (lf 7305793435686459179020) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 1008913531129298998) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 136347495432238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 945860936248999974) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 828755793682972708) (lf 8657969217) (lf 8657969217))) (node (node (lf 828750302635262088) (lf 123158389456992) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564859) (lf 9298276008120105762874) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 909835989198389318) (lf 7986798631) (lf 7986798631)) (node (lf 3440943) (lf 8560172053591711318066) (lf 3440943) (lf 3440943))) (node (node (lf 1319055) (lf 1117015860944044048) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 1004379691844468744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407344877774) (lf 8560054936911655288840) (lf 131407344877774) (lf 131407344877774)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 6509830161) (lf 1008889885857529880) (lf 6509830161) (lf 6509830161)) (node (lf 1810629) (lf 945860934235734024) (lf 1810629) (lf 1810629)) (node (lf 16309182643) (lf 7305793433487435923464) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 1008895936929988632) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 7379535384781250838556) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885321) (lf 990896931314827284) (lf 8120885321) (lf 8120885321)) (node (lf 14020102025498287898684) (lf 7231871355800711905300) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1946329107) (lf 113262784528448) (lf 1946329107) (lf 1946329107)) (node (lf 16711622809) (lf 136347495825454) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 891810589130145842) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 909834881834975268) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 1116976278524854288) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 1135043453861691456) (lf 13490495621) (lf 13490495621)) (node (lf 136904835915977) (lf 1062972121162809418) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 8117513249515194957880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 837753101091291160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 1004393985764278284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 666609713080860684) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 963877533110681628) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 7896134290838605381660) (lf 1515699) (lf 1515699)) (node (lf 67626206978123) (lf 107764957872164) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 7231970434992514236436) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 1008916278633300040) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 900819988549009462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1062954527768805432) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7231970444888118886438) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 138546786975760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 1117002666804641864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 7231754255613330292744) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 8560280145480326545468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 138549404860483) (lf 4764803079) (lf 4764803079)) (node (lf 1908903) (lf 9298059816646293913624) (lf 1908903) (lf 1908903)) (node (lf 1089988771729391762) (lf 990896930777956364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259417144) (lf 1062926485121433612) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 123151745138723) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 1008906378532012078) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 860285396503117862) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 8117477200926966628372) (lf 2023615) (lf 2023615))) (node (node (lf 31338296188937) (lf 1008923977362178134) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107357) (lf 102262098100282) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1004413780731969604) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 8560172049193664806954) (lf 3162407) (lf 3162407))) (node (node (lf 8117414155484147122316) (lf 109958679560208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012103) (lf 9150593986731289870426) (lf 15638012103) (lf 15638012103)) (node (lf 16980484331) (lf 846751500763168776) (lf 16980484331) (lf 16980484331)) (node (lf 3342681) (lf 8707854103567829532742) (lf 3342681) (lf 3342681)))) (node (node (node (lf 40133315338247) (lf 119857706909712) (lf 40133315338247) (lf 40133315338247)) (node (lf 1053944578863022218) (lf 1134990677303492632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5839052823) (lf 1004403881905946644) (lf 5839052823) (lf 5839052823)) (node (lf 16980598971) (lf 8560181039900245147660) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 107214866481210) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 1008916274136809518) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980386013) (lf 1044940128051331110) (lf 16980386013) (lf 16980386013)) (node (lf 17249018081) (lf 882803388063301668) (lf 17249018081) (lf 17249018081))) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1008916274136809536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 990900782491205702) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 8707908135768241799218) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 1135043453861691408) (lf 1269903) (lf 1269903)) (node (lf 14698537163) (lf 105012487553032) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723052) (lf 7305712368694143107080) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 7379400274593406222360) (lf 1826967) (lf 1826967)) (node (lf 15772246155) (lf 860288693024784392) (lf 15772246155) (lf 15772246155)) (node (lf 8255332435) (lf 7305739390291907379208) (lf 8255332435) (lf 8255332435))) (node (node (lf 9740205138888510980100) (lf 138549404860432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1941693) (lf 927827290380156956) (lf 1941693) (lf 1941693)) (node (lf 999917328870719638) (lf 882810540257738772) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 765693303332306964) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908952) (lf 981897974504865838) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1826911) (lf 860288695306485802) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 945857082320945188) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957988797898440714) (lf 702645106632753168) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 1008919572671742016) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1062958376529264710) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 8707709980683172020280) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 123156108116120) (lf 819738699360550936) (lf 123156108116120) (lf 123156108116120)) (node (lf 1941645) (lf 1044940126038065160) (lf 1941645) (lf 1941645)) (node (lf 2072825) (lf 8117459179931387346952) (lf 2072825) (lf 2072825))) (node (node (lf 5033517067) (lf 1134996726496591896) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 900805692213428252) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794649) (lf 1044957719029415956) (lf 794649) (lf 794649)) (node (lf 17249050861) (lf 7453250299084138692628) (lf 17249050861) (lf 17249050861))) (node (node (lf 86321931657349) (lf 123156241842240) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064422427) (lf 9150422830154240180278) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 1062972119552196658) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 990900775847247908) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477269) (lf 900805692213133328) (lf 33537319477269) (lf 33537319477269)) (node (lf 98530627489893313900199942) (lf 8265105225299742343240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1062972121699680338) (lf 15638241481) (lf 15638241481)) (node (lf 3408193) (lf 8560172059089269456956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 963853888912883736) (lf 56628540203047) (lf 56628540203047)) (node (lf 15034073288) (lf 882810539720867852) (lf 15034073288) (lf 15034073288)) (node (lf 16577880279) (lf 7453151215494289850380) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 1116982328255512604) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1515669) (lf 9150548916650155622428) (lf 1515669) (lf 1515669)) (node (lf 121510733439179) (lf 111063492804644) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 8707709960891962720276) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 1135017068199903304) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 9298086854736732602422) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 891816086688284732) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 7305793449980110340134) (lf 3408159) (lf 3408159))) (node (node (lf 88521223348365) (lf 102258876825616) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 9298122896727891165262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 8707493781512778776584) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 8707755023276515573828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10134560903) (lf 10939121680) (lf 10134560903) (lf 10134560903)) (node (lf 127555698213000) (lf 9298086838244058185752) (lf 127555698213000) (lf 127555698213000)) (node (lf 679957) (lf 1044957718492545036) (lf 679957) (lf 679957)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 138549404860462) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1008908577555300398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 882810541465698342) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 8707809040083765051412) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715631349909) (lf 1135024764781297750) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980091037) (lf 9298059835337991585850) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 1004423676336767044) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 7231970451485188653106) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 1117005965339246608) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1135043453861691504) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 7231871349203642138632) (lf 7584211047) (lf 7584211047)) (node (lf 3539291) (lf 8707908158857985982556) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 9150287705672744402968) (lf 2214830097) (lf 2214830097)) (node (lf 1810635) (lf 882780300131205128) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8707691939896383438856) (lf 2056435) (lf 2056435))) (node (node (lf 10268778631) (lf 83567178965016) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810471) (lf 1134992876326207516) (lf 61026049810471) (lf 61026049810471)) (node (lf 794711) (lf 1004411578487455764) (lf 794711) (lf 794711)) (node (lf 68727732019261) (lf 882786895388770324) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013723795) (lf 1116999922454822970) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1008923970718318638) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 1004423674591936554) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 882808885621522468) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 83567178874896) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1117010363385823296) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 1004418179181199434) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211577) (lf 8117450199120411656248) (lf 3211577) (lf 3211577)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 8264961083723387158552) (lf 352291) (lf 352291)) (node (lf 1062970471896088716) (lf 860268902083624972) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023543) (lf 8560199052099731406856) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 89620667170844) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1116978477548437532) (lf 16308953267) (lf 16308953267)) (node (lf 8120967241) (lf 105014500835364) (lf 8120967241) (lf 8120967241)) (node (lf 16980484317) (lf 7748434233061047418900) (lf 16980484317) (lf 16980484317))) (node (node (lf 702645114753925252) (lf 136350381572160) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 67623924883483) (lf 981884780365217846) (lf 67623924883483) (lf 67623924883483)) (node (lf 942187) (lf 882806688410271800) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 1062970465587003428) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 102258474074128) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 8265123239698251857992) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 1062970465587028060) (lf 8255283307) (lf 8255283307)) (node (lf 3522881) (lf 8560181066288524214332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 89620667195420) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1116976278525181976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 891789698409218060) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577650871) (lf 828739301008506892) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155211) (lf 102265520603182) (lf 1155211) (lf 1155211)) (node (lf 31339772796967) (lf 9150593952646429409308) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 8117450179329202356244) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 1008919577168183374) (lf 1253401) (lf 1253401)) (node (lf 1423172670715281436) (lf 1008906379606097974) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990819) (lf 1044940129527726140) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 6936804527508742930474) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 1135009369000722448) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 9298167932724164952142) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 7231790284410349322248) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342667) (lf 8707809066472044118084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 10939269136) (lf 13355835527) (lf 13355835527)) (node (lf 10994520702000933650442) (lf 9298122867041077215256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 761925) (lf 81370236092436) (lf 761925) (lf 761925)) (node (lf 8255332443) (lf 8117414146134136815628) (lf 8255332443) (lf 8255332443))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 109955995140142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861148) (lf 909832139229970470) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034785) (lf 828753594659684388) (lf 8658034785) (lf 8658034785))) (node (node (lf 828750302635278484) (lf 119857707090010) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516155) (lf 8265105217603160948794) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1062957277017636932) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 7305793456577180106802) (lf 3326251) (lf 3326251))) (node (node (lf 86441664369572614215221262) (lf 1135024762163740688) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979639883) (lf 107764958093380) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 7305676339897124077576) (lf 7449731119) (lf 7449731119)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 83567179055128) (lf 4362346521) (lf 4362346521)) (node (lf 13624713357) (lf 1004411577682149384) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 8117414143935113560072) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 7600878299267658596380) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510272585) (lf 945860935041040404) (lf 6510272585) (lf 6510272585)) (node (lf 14020102025499227422780) (lf 1044916484390027284) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161436819) (lf 109955995164736) (lf 14161436819) (lf 14161436819)) (node (lf 1515673) (lf 123152819290158) (lf 1515673) (lf 1515673)) (node (lf 1827023) (lf 882810542271004722) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 1044938474622779428) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 981868287690473488) (lf 14698111115) (lf 14698111115)) (node (lf 6778593349) (lf 1135030259721961536) (lf 6778593349) (lf 6778593349)) (node (lf 13282196222757368004680) (lf 1044946177043005514) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 8560181064089500958776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 76972189581324) (lf 13893198023) (lf 13893198023)) (node (lf 7986896983) (lf 8560280116893024223240) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624369291) (lf 900827138327379996) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 900805694897848348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449786056728) (lf 105015708942372) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1056891) (lf 8117396136133673811988) (lf 1056891) (lf 1056891))) (node (node (lf 3691175955) (lf 927851487487967304) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 1135007169977516086) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 6936804525309719674918) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 123151745138704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 1008916275210747976) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 630578717038575624) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 8117513251714218213436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 113260637044803) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410953375891) (lf 945860934504169484) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 909804095509135372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286285) (lf 109955994992675) (lf 1286285) (lf 1286285)) (node (lf 65424767508519) (lf 9298275991627431346204) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 129755190755364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8117459186528457113620) (lf 2056383) (lf 2056383))) (node (node (lf 31337759285257) (lf 981902377450422358) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548475) (lf 900822184887844922) (lf 1548475) (lf 1548475)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 7305793452179133595690) (lf 3260709) (lf 3260709))) (node (node (lf 8117288054694580748428) (lf 138546787123216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047028745) (lf 9150593984532266614870) (lf 7047028745) (lf 7047028745)) (node (lf 1639378441600868458) (lf 8559955857719852957704) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539279) (lf 8117477228414757322822) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 113260637044752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 9150593950447406153752) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 860280997248581652) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 8560172032700990390284) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 100066497790006) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 138546787123246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1004418176765280294) (lf 16980353243) (lf 16980353243)) (node (lf 8657838145) (lf 846770192460890148) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 927851479636181056) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 909835982755938374) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 8707746006181656166450) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 1135030259721961488) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 860268901815189512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 8707628889501600137224) (lf 62129856946281) (lf 62129856946281)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 6510092321) (lf 83570400280600) (lf 6510092321) (lf 6510092321)) (node (lf 1941701) (lf 1004418174752014344) (lf 1941701) (lf 1941701)) (node (lf 16980582643) (lf 7453367386077380771848) (lf 16980582643) (lf 16980582643))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 1006739467) (lf 1006739467)) (node (lf 63225878470707) (lf 7600896313666168111132) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839069209) (lf 990873288258060308) (lf 5839069209) (lf 5839069209)) (node (lf 16980599021) (lf 7453232284685629177876) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946361877) (lf 117658683621440) (lf 1946361877) (lf 1946361877)) (node (lf 1531963) (lf 138546787516462) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 909832140035276850) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 945863679390810148) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1134990677302771728) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 7896134315027861192776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016103) (lf 990907373118521426) (lf 16712016103) (lf 16712016103)) (node (lf 3178813) (lf 8707908139066776682552) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 9150422813661565763608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695945) (lf 860280996711710732) (lf 1695945) (lf 1695945)) (node (lf 16712130803) (lf 6789068428839538032652) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548467) (lf 8265069172313467502620) (lf 1548467) (lf 1548467)) (node (lf 51133398212635) (lf 107758515421220) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007711) (lf 7453331363877431509012) (lf 1007711) (lf 1007711))) (node (node (lf 12282175639) (lf 1008916280780783688) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 9150485880549023481910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1062972119954849848) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 7453331373773036159014) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 100059853537296) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 1135017065582559304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 7305541231908302716936) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 8707854098070271393852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 83565232717840) (lf 2617368583) (lf 2617368583)) (node (lf 15637733513) (lf 7896134288639582126104) (lf 15637733513) (lf 15637733513)) (node (lf 1089990970752647314) (lf 990868890211549196) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130793) (lf 7231871351402665394188) (lf 16712130793) (lf 16712130793))) (node (node (lf 5301739535) (lf 123151745310766) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258007) (lf 1116992771199516718) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 1004400584578973734) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 8560199058696801173524) (lf 1958079) (lf 1958079))) (node (node (lf 3825410057) (lf 117658683834454) (lf 3825410057) (lf 3825410057)) (node (lf 16980091067) (lf 1116994970222854202) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 945863686705791044) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 8560181056392919564330) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 1117002666804314128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512009) (lf 9298167939321234718810) (lf 13490512009) (lf 13490512009)) (node (lf 1941739) (lf 882780298319003656) (lf 1941739) (lf 1941739)) (node (lf 3359067) (lf 8707908146763358076998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13745036271621) (lf 123156241842192) (lf 13745036271621) (lf 13745036271621)) (node (lf 1548459) (lf 9298275989428408090648) (lf 1548459) (lf 1548459)) (node (lf 65426780905495) (lf 860290892853379092) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 900822190994817082) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 109958679560238) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101304989) (lf 1044926379995160614) (lf 15101304989) (lf 15101304989)) (node (lf 141304157634784) (lf 846777889042399268) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6107144219) (lf 136350381572208) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 109958679560256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 990900776048754758) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 7231970454783723536440) (lf 3195187) (lf 3195187))) (node (node (lf 1564827) (lf 702645107840745496) (lf 1564827) (lf 1564827)) (node (lf 15772278987) (lf 122604673597448) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723048) (lf 8117369107938839773192) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 8191210140627507527822) (lf 7600761203478323494936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 860290892048072712) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 7453313342881852227592) (lf 8255332403) (lf 8255332403))) (node (node (lf 9740205143286557491204) (lf 89620398587928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1941645) (lf 1008892084880785436) (lf 1941645) (lf 1941645)) (node (lf 1108007568553951382) (lf 882786897200971796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 801722100888141844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 1008913531397734458) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695576) (lf 1008919572671741998) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 990893079265738788) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 83565970915344) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1117005965339246656) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1062972120894373958) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 7379517368183718068248) (lf 1335331) (lf 1335331)) (node (lf 15906611397) (lf 1044909887320743944) (lf 15906611397) (lf 15906611397)) (node (lf 2040037) (lf 8560181037701221892104) (lf 2040037) (lf 2040037))) (node (node (lf 9597722763) (lf 89620667023388) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319406406267060242) (lf 927827290380304412) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 991305) (lf 1062954525352886292) (lf 991305) (lf 991305)) (node (lf 17249050845) (lf 8117333085738890510356) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537345173) (lf 123158389325888) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232299) (lf 9297996782744185028662) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 860290895269298232) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 1044943972181000228) (lf 3375377) (lf 3375377))) (node (node (lf 33537319477261) (lf 1008892084880637968) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217785703672605851654) (lf 963880278936961096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1044956072647655516) (lf 16712016073) (lf 16712016073)) (node (lf 3440961) (lf 8707746011679214305340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 981868287690801176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 882782499154460684) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 8117234002149041668108) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1548437) (lf 8265123215508996046876) (lf 1548437) (lf 1548437)) (node (lf 138003542139091) (lf 111057050353700) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 7305793440084505690132) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 1135017065582231619) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 8265105215404137693238) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 909830485197799484) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8117450189224807006246) (lf 3440927) (lf 3440927))) (node (node (lf 103914654638229) (lf 900822184887795728) (lf 103914654638229) (lf 103914654638229)) (node (lf 40136939708425) (lf 8265123242996786741326) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 666607514057605128) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 8117477227315245695044) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208302727) (lf 4496670736) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 6241804357) (lf 1062954524816015372) (lf 6241804357) (lf 6241804357)) (node (lf 8389615731) (lf 8117396131735627300876) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 837769597188259894) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 102262098051118) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 882796792805621798) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 8560280123490093989908) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094446217) (lf 1135024766928781398) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 7896134307331279798330) (lf 16980091037) (lf 16980091037)) (node (lf 1876165) (lf 1044942878508122180) (lf 1876165) (lf 1876165)) (node (lf 3195179) (lf 7748479285549995622450) (lf 3195179) (lf 3195179))) (node (node (lf 221199) (lf 1135020364117164048) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 122605479125012) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 6789167505832317108232) (lf 7584211023) (lf 7584211023)) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 9297861658262689251352) (lf 4362346525) (lf 4362346525)) (node (lf 1941707) (lf 1004410478170505224) (lf 1941707) (lf 1941707)) (node (lf 1990867) (lf 7231970428395444469768) (lf 1990867) (lf 1990867))) (node (node (lf 110511187370119) (lf 89620398735384) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810447) (lf 6863008536317934354460) (lf 61026049810447) (lf 61026049810447)) (node (lf 712777) (lf 909832138022010900) (lf 712777) (lf 712777)) (node (lf 70926889492541) (lf 909808493555646484) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 1135009371618508858) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 117655261069358) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 891816085010481188) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 900803493189845008) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1117012562409111616) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 990902981514461258) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 8560172056890246201400) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 819738702581776408) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 666609717040283660) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 8707773004689676255240) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 85766403784732) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1134992876326354972) (lf 12550824083) (lf 12550824083)) (node (lf 6510157849) (lf 122606686879780) (lf 6510157849) (lf 6510157849)) (node (lf 16980484285) (lf 6936804515414115024916) (lf 16980484285) (lf 16980484285))) (node (node (lf 1237015) (lf 136352529055808) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1008906378532094006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 1004410481391730744) (lf 942147) (lf 942147)) (node (lf 3522833) (lf 1062977062656868388) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569869) (lf 4295344144) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 981894677446475848) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 8707755018878469062716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 10939293742) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 1134990677303099416) (lf 12282290311) (lf 12282290311)) (node (lf 63228026183699) (lf 1004411577950584844) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 846753699786424332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537246853) (lf 10939269166) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796951) (lf 9298167905236374257692) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 8560172037099036901396) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 1008919579315667022) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423205656265465914) (lf 9150593966940080570422) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8929278100447367282850) (lf 1062952873400983612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7231952432688632627242) (lf 3178789) (lf 3178789))) (node (node (lf 121506572181645) (lf 109955995140112) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 8265123247394833252438) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930661) (lf 7305577260705321746440) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 8560280149878373056580) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 13086752784) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 8265123213309972791320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 761877) (lf 122605478903828) (lf 761877) (lf 761877)) (node (lf 8255332411) (lf 8560136003903971360780) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143082815497) (lf 927841589735833654) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 117653516058670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 909818390569893926) (lf 15101305051) (lf 15101305051)) (node (lf 8658034753) (lf 846767993437601828) (lf 8658034753) (lf 8658034753))) (node (node (lf 828746454143238280) (lf 1135026963804553306) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 9298167921729048674362) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1062957271447494724) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 7748515314347014651954) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 1135026961187029008) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 127556167467103) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 7453250292487068925960) (lf 16040943823) (lf 16040943823)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 6509830169) (lf 900803493190025240) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 909832137216704520) (lf 15906611403) (lf 15906611403)) (node (lf 16846315731) (lf 8560136001704948105224) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490135177) (lf 963859940656201752) (lf 13490135177) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 9150404801462079504412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120967255) (lf 945837291984273428) (lf 8120967255) (lf 8120967255)) (node (lf 114852675792889672121417788) (lf 1062930883167944724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7748434236364146507923) (lf 109964249595968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 1117015860944044078) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 882803389875388466) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1062952873400696868) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 1008889885857349648) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 136347495825472) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 1044946171204460618) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473723) (lf 8707755016679445807160) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 160531180961796) (lf 7896044216647034552344) (lf 160531180961796) (lf 160531180961796)) (node (lf 13893197967) (lf 122604942032908) (lf 13893197967) (lf 13893197967)) (node (lf 7986896951) (lf 8707854069482969071624) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 9150485866255372320796) (lf 12685090995) (lf 12685090995)) (node (lf 1794139) (lf 105015977410596) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 8560117993903508357140) (lf 1056879) (lf 1056879))) (node (node (lf 5838921751) (lf 963880284506996808) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 8043681236124437119030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 990896933730746424) (lf 1990885) (lf 1990885)) (node (lf 3277083) (lf 7231952430489609371686) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280076) (lf 7516569616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489772093634) (lf 9150593976835685220424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 6789032397843495747592) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 8560235109484052758588) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 123156241842243) (lf 1543577607) (lf 1543577607)) (node (lf 1515687) (lf 900803495874592792) (lf 1515687) (lf 1515687)) (node (lf 1089990970954113218) (lf 945832893937762316) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926621024313) (lf 990868890009763852) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1140973579) (lf 109955995164718) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508503) (lf 100059853537326) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 129757338239012) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 8560181044298291658772) (lf 2023663) (lf 2023663))) (node (node (lf 1677893641) (lf 981902379597906006) (lf 1677893641) (lf 1677893641)) (node (lf 12685107357) (lf 927843783054721082) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 909834889686761540) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7453367404769078444074) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939732) (lf 927851479636181008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512069) (lf 9298167937122211463254) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399517284) (lf 8707529810309797806088) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227987) (lf 8117513257211776352326) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 117658683621392) (lf 1122313) (lf 1122313)) (node (lf 15772115115) (lf 9298167903037351002136) (lf 15772115115) (lf 15772115115)) (node (lf 5839151175) (lf 1004396185324437524) (lf 5839151175) (lf 5839151175)) (node (lf 16980599019) (lf 8707745985290935238668) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 1135007172595253302) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 927851479636181038) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 990896932522786854) (lf 14832853149) (lf 14832853149)) (node (lf 17249050873) (lf 882798990016725028) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946378259) (lf 1117015865977405536) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 963880277192015936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 1004418178912763974) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 8560181060790966075442) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 136347495825424) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 666607518017028104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 6936777487219280986120) (lf 70926084186217) (lf 70926084186217)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 10805813401) (lf 1116976278525034520) (lf 10805813401) (lf 10805813401)) (node (lf 1613965) (lf 990896930509520904) (lf 1613965) (lf 1613965)) (node (lf 2040051) (lf 8117450172732132589576) (lf 2040051) (lf 2040051))) (node (node (lf 2885787659) (lf 89620399128600) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 8264979100320919928860) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120885273) (lf 1004423673115541524) (lf 8120885273) (lf 8120885273)) (node (lf 16980599005) (lf 8117315071340380995604) (lf 16980599005) (lf 16980599005))) (node (node (lf 10182728842672787832836) (lf 117660831105088) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 1135043453861691438) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 990896933328093234) (lf 15101304993) (lf 15101304993)) (node (lf 3195149) (lf 990899676335603748) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025429) (lf 85764994203664) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 8043708267617806041160) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1004423677276291154) (lf 15638257865) (lf 15638257865)) (node (lf 3277117) (lf 7305793462074738245692) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 9297996766251510611992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1843407) (lf 860285394758287372) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559941) (lf 1008895937198424092) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466517) (lf 9150512887853136592924) (lf 1466517) (lf 1466517)) (node (lf 104576584825608357357961242) (lf 122608700391460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 7748479269057321205780) (lf 974959) (lf 974959))) (node (node (lf 14429659287) (lf 109962102440008) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150619963546) (lf 9298059833138968330294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 882810542942093372) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7748479278952925855782) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186389) (lf 900819985864507408) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466157489704943750) (lf 9298276015816687157320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 7453115184498247565320) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 8707908141265799938108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 89620398407696) (lf 2617434119) (lf 2617434119)) (node (lf 1515657) (lf 8043708241229526974488) (lf 1515657) (lf 1515657)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 8117315066942334484492) (lf 17249018089) (lf 17249018089))) (node (node (lf 3154239499) (lf 123158389325870) (lf 3154239499) (lf 3154239499)) (node (lf 65424633159703) (lf 102258876825646) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369947) (lf 860288695038050342) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 8707773011286746021908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 117660831318102) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 1135009369000771642) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908965) (lf 945863680263340100) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 8117477213021594533930) (lf 3227943) (lf 3227943))) (node (node (lf 270363) (lf 1135017065582231568) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 9298276025712291807322) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 891787497707962376) (lf 1941733) (lf 1941733)) (node (lf 3391835) (lf 8560280153176907939914) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40133315338245) (lf 123158389325840) (lf 40133315338245) (lf 40133315338245)) (node (lf 1400973) (lf 837755296490569756) (lf 1400973) (lf 1400973)) (node (lf 135804116164807) (lf 846758100181942292) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 8560280119092047478796) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 927843788759089210) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 1117002666804314158) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 1062954526560845862) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162371) (lf 882806686598234148) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 138549404860528) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 1117002666804314176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 1004423676470984774) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 7305757431078695960632) (lf 3227955) (lf 3227955))) (node (node (lf 1826971) (lf 6715317487938654404632) (lf 1826971) (lf 1826971)) (node (lf 13893197963) (lf 860278797419986952) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200706664) (lf 8560090965708674318344) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3228003))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8264843990133075312664) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 846751503112175624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 9740205143287027277830) (lf 819744752580083736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129754989936780) (lf 85769423536156) (lf 129754989936780) (lf 129754989936780)) (node (lf 1108007568553853078) (lf 1004410478975811604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 828743699055018004) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 102265521045562) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 1117005965339246638) (lf 1515703) (lf 1515703)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1044936275599491108) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 819738698689216528) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 1135020364117164096) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 945866985240674378) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522871) (lf 7453367412465659838520) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7600878297068635340824) (lf 303139) (lf 303139)) (node (lf 14832672909) (lf 1062954524547579912) (lf 14832672909) (lf 14832672909)) (node (lf 2072805) (lf 8707754990291166740488) (lf 2072805) (lf 2072805))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1008892084880932892) (lf 12550856883) (lf 12550856883)) (node (lf 598041) (lf 1062930883168428052) (lf 598041) (lf 598041)) (node (lf 17249050813) (lf 6936777493816350752788) (lf 17249050813) (lf 17249050813))) (node (node (lf 10268876933) (lf 10939662400) (lf 10268876933) (lf 10268876933)) (node (lf 32439015923739) (lf 900819985864589366) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 882806686598291512) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 990907372917112868) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 1116978477548142608) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821732469624815622) (lf 9150548940839411433544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 1044957723861254236) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473729) (lf 7453376421863937851452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 1008889885857677336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6107619411) (lf 1004410478438940684) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8559955859918876213260) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 1134996726765027356) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 103366442500244) (lf 9298140883638609985564) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510733439131) (lf 115461539381284) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 7453367392674450538516) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 1135017070347386952) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 8265123229802647207990) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1004418178241675324) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 8707745999584586399782) (lf 3473695) (lf 3473695))) (node (node (lf 121506840682645) (lf 981886979388424208) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028807) (lf 1008919573745631310) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 6789068426640514777096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 8117513256112264724548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355786375) (lf 100066497314832) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 963853890657894424) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241804309) (lf 1062926485121916940) (lf 6241804309) (lf 6241804309)) (node (lf 8389615707) (lf 8707691942095406694412) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 100066497396790) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 1116994970222805038) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 8707854076080038838292) (lf 8658067521) (lf 8658067521))) (node (node (lf 6789122479188201341064) (lf 1008926174237950042) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 8265069188806141919290) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1044942872669577284) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8560136024794692288562) (lf 3244331) (lf 3244331))) (node (node (lf 778267) (lf 1008923970718318608) (lf 778267) (lf 778267)) (node (lf 1044945627757707400) (lf 105013293342740) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 6936741458422261956616) (lf 7584210991) (lf 7584210991)) (lf 3293533)))) (node (node (node (node (lf 548871) (lf 3195245) (lf 548871) (lf 548871)) (node (lf 6509830173) (lf 819738698689396760) (lf 6509830173) (lf 6509830173)) (node (lf 1663117) (lf 891817738707189768) (lf 1663117) (lf 1663117)) (node (lf 1990835) (lf 7305757404690416893960) (lf 1990835) (lf 1990835))) (node (node (lf 13490004103) (lf 83567380529176) (lf 13490004103) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 819740898383806492) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 991319) (lf 909808494965243924) (lf 991319) (lf 991319)) (node (lf 68726792364093) (lf 945837291111481364) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 109955995140131) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1135024762163740718) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 860288695843356722) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 945859281344233508) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 927825091356721168) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 123152819290176) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 990902975072010314) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326265) (lf 8707746009480191049784) (lf 3326265) (lf 3326265)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 9297978751853001097240) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 1004384090159480844) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147479) (lf 8117513223126915891208) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 107212853215260) (lf 13624270987) (lf 13624270987)) (node (lf 16308986035) (lf 7600959364060951412764) (lf 16308986035) (lf 16308986035)) (node (lf 8120967193) (lf 105014769303588) (lf 8120967193) (lf 8120967193)) (node (lf 16980353213) (lf 7231952420594004721684) (lf 16980353213) (lf 16980353213))) (node (node (lf 3691192343) (lf 138549404860480) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 100063074844726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 909832140437930040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 6936741474914936373286) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 109955994992656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118210990497927) (lf 9150566955237920948296) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 1062977068226936936) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 8117477222917199183932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 882786900221427845) (lf 13086752803) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15503646887) (lf 7896107267041817853976) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222074355730) (lf 909832137485139980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 882782497342259212) (lf 2039929) (lf 2039929))) (node (node (lf 10537246853) (lf 4496818222) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508531) (lf 1116978477548830748) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 8707745989688981749780) (lf 2056431) (lf 2056431))) (node (node (lf 31337759301641) (lf 113260637323342) (lf 31337759301641) (lf 31337759301641)) (node (lf 1423205656064114716) (lf 1116992771199991862) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 891820491177246788) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 8560136020396645777450) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730837) (lf 123151745286160) (lf 121508719730837) (lf 121508719730837)) (node (lf 4899512329) (lf 9150566962934502342742) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594314408036) (lf 7453151213295266594824) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 8707908145663846449220) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 109962102112272) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 981868289167409176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 565269) (lf 860278798225293332) (lf 565269) (lf 565269)) (node (lf 8255266875) (lf 8707709956493916209164) (lf 8255266875) (lf 8255266875))) (node (node (lf 1224988445433233416) (lf 963870386754863158) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 123151745286190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1004413778718703654) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 882796790993436708) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635278472) (lf 123156241973344) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516143) (lf 1135009369001164858) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1062972120760156228) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 8117450195821876772914) (lf 3408175) (lf 3408175))) (node (node (lf 1319063) (lf 123152819290128) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 860264503768612872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 8117333079141820743688) (lf 16040911055) (lf 16040911055)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 927825091356901400) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 909801897895477256) (lf 14832722061) (lf 14832722061)) (node (lf 16846315699) (lf 8707709954294892953608) (lf 16846315699) (lf 16846315699))) (node (node (lf 900803497552822404) (lf 963877532842246168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 837755296893321244) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 1004418175557320724) (lf 6510272537) (lf 6510272537)) (node (lf 14020088513050138345532) (lf 6936723450620822208532) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 113260637044800) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1135030259721961518) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 1004410480989077554) (lf 8657838173) (lf 8657838173)) (node (lf 3293449) (lf 891820483057057828) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 83570400100368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 138546787516480) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 1062960575552520266) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506491) (lf 8707773031077955321912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 160535408844834) (lf 8264979098121896673304) (lf 160535408844834) (lf 160535408844834)) (node (lf 16040714439) (lf 860278797688422412) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 8707908112678497615880) (lf 7986798647) (lf 7986798647))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606357) (lf 9298059818845317169180) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278219) (lf 103360468844580) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 8707691946493453205524) (lf 1056863) (lf 1056863))) (node (node (lf 10268893331) (lf 981894683016511560) (lf 10268893331) (lf 10268893331)) (node (lf 7010609527555859234970) (lf 8265042165009354391606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1044940129259290680) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7748461264554416341030) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 136347495284752) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7896134315035445444742) (lf 9298167929425630068808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 6936606350433440595976) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 8707809062073997606972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 10939662403) (lf 2617319431) (lf 2617319431)) (node (lf 1368201) (lf 9150485864056349065240) (lf 1368201) (lf 1368201)) (node (lf 981902380672499858) (lf 1004418175020449804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121032761) (lf 1044912086343516172) (lf 8121032761) (lf 8121032761))) (node (node (lf 1140973575) (lf 119857706909742) (lf 1140973575) (lf 1140973575)) (node (lf 30239992635415) (lf 900819985864507438) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 860280998456541222) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 8707754996888236507156) (lf 2023647) (lf 2023647))) (node (node (lf 3825410069) (lf 1008923975214694486) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 1008908577555349562) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 909834883244310596) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 8117450191423830261802) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939724) (lf 1008916274136809488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 9298276023513268551766) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441600868452) (lf 828737101985251336) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293529) (lf 8560280150977884684358) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13745036271623) (lf 117660831105040) (lf 13745036271623) (lf 13745036271623)) (node (lf 15771984011) (lf 1116976278525575192) (lf 15771984011) (lf 15771984011)) (node (lf 7986667591) (lf 860285395295158292) (lf 7986667591) (lf 7986667591)) (node (lf 16980599003) (lf 8117459182130410602508) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 102265520652346) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 963880277192015918) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 1004423674323501094) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 846774590507466788) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378251) (lf 1135030262339436640) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601592) (lf 981894675969933376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 990900775847247935) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 8560280139982768406578) (lf 3522863) (lf 3522863))) (node (node (lf 1269911) (lf 138546787516432) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 1004384089891045384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 7231925392399170682888) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 1134990677302951960) (lf 15100813469) (lf 15100813469)) (node (lf 1941725) (lf 990866691188293640) (lf 1941725) (lf 1941725)) (node (lf 2072819) (lf 8560172030501967134728) (lf 2072819) (lf 2072819))) (node (node (lf 5033271307) (lf 1116982327987077144) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227327522) (lf 837755300114546716) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 794697) (lf 1044940126843371540) (lf 794697) (lf 794697)) (node (lf 16980598973) (lf 6936741465019331723284) (lf 16980598973) (lf 16980598973))) (node (node (lf 10268876947) (lf 119857706909760) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487963) (lf 837769590544482358) (lf 33539064487963) (lf 33539064487963)) (node (lf 1153045214564941984) (lf 1004423675128807474) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 1044942872669356068) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569883) (lf 837755296490422288) (lf 51131384569883) (lf 51131384569883)) (node (lf 47834058006599) (lf 8265069196502723313736) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 1044950575089516626) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 7748515319844572790844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 900803493190172696) (lf 1368103) (lf 1368103)) (node (lf 15101190345) (lf 860288693293219852) (lf 15101190345) (lf 15101190345)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 1008913529384468508) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685090965) (lf 9298086840443081441308) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357895706) (lf 108864469516324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 8117414150532183326740) (lf 909407) (lf 909407))) (node (node (lf 12282159251) (lf 1117002671837872200) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 8265069186607118663734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 882808887433527356) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 8117414160427787976742) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 1008906378532012048) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 8043744299713359953998) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8117197971152999383048) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 8117459212916736180292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 83567380201488) (lf 4765048839) (lf 4765048839)) (node (lf 1908921) (lf 8265069170114444247064) (lf 1908921) (lf 1908921)) (node (lf 761939) (lf 1044940126306500620) (lf 761939) (lf 761939)) (node (lf 16712016057) (lf 8707664920497642422284) (lf 16712016057) (lf 16712016057))) (node (node (lf 5301723147) (lf 10939662382) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855654) (lf 900822184887795758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869853) (lf 860290894061338662) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 84122774184073) (lf 1117010366271782998) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548445) (lf 900822187572265018) (lf 1548445) (lf 1548445)) (node (lf 15638241477) (lf 1004418178778546244) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 6936804531906789441586) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 1008919572671741968) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 1117015860944175200) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 990866690986508296) (lf 2072813) (lf 2072813)) (node (lf 3473755) (lf 8560280157574954451026) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40133852274697) (lf 10939662352) (lf 40133852274697) (lf 40133852274697)) (node (lf 1941675) (lf 85766202310684) (lf 1941675) (lf 1941675)) (node (lf 118211661586583) (lf 1004406080929234964) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 8707854071681992327180) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 963877535123947578) (lf 3422773267) (lf 3422773267)) (node (lf 1405158271937331224) (lf 1135017065582231598) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353181) (lf 1062972118746890278) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 891813885987192868) (lf 3187075) (lf 3187075))) (node (node (lf 3959644171) (lf 1135043456478969976) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 1135017065582231616) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1044943978019749958) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 7748479288848530505784) (lf 3277107) (lf 3277107))) (node (node (lf 1237135) (lf 6862891440528599253016) (lf 1237135) (lf 1237135)) (node (lf 15772377291) (lf 860280996443275272) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 6936804508817045258248) (lf 1990771) (lf 1990771)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p29466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c6285843087e30e141f843f5870a0fd21f7c38507dd3b7e2378edea15f0dc4857439b87120e6a838c51120e1428e11890a2a11b0dc48465099871e426285ec21920c941063799040a0d716cc835505b8c32416a85dc5570479076e1b581daa07f0e0c81f410586e2041221cc5130871132e28784ca880f0e3420342ed86e60bb2178c37305e10bce1b982f288ab0e3c22a433f86e20cfa19cc37106710cde1b8833684a708bc129445d871e117222bc38f08ad0eee1c583ba8913144424444878a22121a242c51109090bae1b982ea85df0dcc17742b384660aca13cc23104f10ef61c583bc87730e2c1dc43b587160ed21dbc38b076d116e1c7845a8903144424044838a22120a28fc50d0a3d134e28784d2899f143c26744cd8a1e1332268c50f09a142e61c590baa12b0c4485c5027871e42527fec5111ff920ae1b990268e6720ac39947438e8607aa3c2c82b0f090196032807107cd42ee0388585077942e61b9864102760bba036c19100d911661c78458a16f04f485250b582f206ca859c20f0fee06cc39fc7ad0e7d42c60c08671088e12f2857c67906713c9e7938f1b1d16119c78e439b808e0e6a856c4a90942123c53250ab86e604ec1754829905620a2854ce151b82069c6e9490b921642a40d581ad1b6142a66e881a71b7d242e6e48db70352384a22cc61908b1231648588c4a14f061c06481d0a14b144432383ad090d11660898458921724b41a1890aa1470e342e2854ca143143411086f70a3d0cee1b8833aa13f07b40fb8166a13b16bc04e852f04de20043b5c79f0ed5426e848821d03ee075284cc10908b5425e667845f19914256287851108a9424e2c1857f0db90a8611682a0a12308740b3508f871e042422c508d8cf20cea793cf271d1e11947484f2788e211a4793508b871e1162844c56d00b2164c04288090e2f1fac38b50218bf61db6810876ca10f036414a470f8ae2180416c852f04961c3c400433d86e20cf2842c3710cf20cf2841c18903ad42063708692a0ff15442c9507d84560274138507b9fd60f9a83cc4b11745126e24e849709362ed283bc15b02aa38ea83ac6cd0d861982839c6e30d2541c609e8484a02b0e142d9901520d541be0f681f702d141b61b8860b0c1e0ce2835c22b014609c23dac7eb0f691d9e0f681f702dd1cc63f587308ebb14ec29e86848e53086437785050bce0dbc06c831b0fda1fc441f88210e821db441e8729103e41a414a80f101e617e42fd82650ade015c04e802f0b5e153c13887690ece1fac41387090ffa1d74009852f049604cc31a81eb0d8205cc331833ca0d3179c1b780d90525419e2fc881b906a20dc40d43798dce0de2832c5050dde1462831c5570b5e08ac04e823d04de407c3a65061a0921bd436e505f8716144c28883bca0bb056c0aa8eae8ef3028c1374171905e1de20b6c16d03de05c282dc11308b90b861b682e0a0b31c4c3d8504186d2410282bc035072941563d09053907e1db2828c5050a3206c4827c7ef0e7320dc39c504d827a05ba825c5fb20421f32824c6750ce6153225fc17b097d411e2f385faa08b141410d90410a32410e3d487f38fea1fca820c21b06f9076e3388181065907660ec81ed03b540d629790350ba908ee2a9823aa07f15cc02f83a6a07b08e481dc08320731d3c389c8310e2540de4088750a06b203441787f8846f089c11b423d844e00e411e50338b5a1742818c5af0ba140be10e816aa05b0e542ea902b8f66204641388108e171ed438590298eaa08e2813c64b028e0bba807c0a7201d40963a682388f871f0c41787aea03b1f0c417874ca01f007c00b80a5012e40260b0815f04093ff6325814709093bd641a88370e4d1cbe3a988170e5d394606287c98f8620bc38d45d78cb6197436e45d38bae148c2e947618b5a1752082c6810671040e293859080fb041408182048013002403e841d00fa00d4019901c80fb00d4019802f2011002606c80db00fa107401a80330012000c77a85af000e1da438587c9081e3ff2387c70f0ec11efe3f587be80fb01f406d8035006600bc0168009000600048018e4f071215947284763a01e1d8a811c6c10bf620f4810c83f10311ee641787c28dff1bfc3dc501f905e1d8a80ec2851e41394e34785d49ca30e6c20483d51ca639442d683f30ada0e9480dc7bb0f89405e2d79016800f001c00185af04dd3d5609e82048f1f1c3c3c748058b5e16b47aa477f8b261c0e38188048e0f1c1c3bf47bb8e061eea77ac27d1de940663e388270fa91dee1c4839a8eb71d6c418877aa02f20342ea501587e6401c3b45003806a00cc017802d2006393c72b901387120f7c1cd50118baa1f0c807c82f1019403637185faa01720c43ad4ffd87e63ff2804ce4f08363962803c70b0f9140163ad88310ec9400e727855f1cad1d6641787588f131d644178788a0031df47ffc8270ecd3ff620e8f189ff71fc47fcc8210e513fde0a0814500553fd60a1813f00553fce09c813700553fc606c80f286f70da41bd4fef894612842458a689fdb117c2358f889fd70eec21d83bc9fd307bc0fb81d69fcf07c40fc81d68473089c11c406d8d961b0c139833c80d301a40368204979f2f3c250848f17992f3e5ec848b179d3b7e230846b1dbd3f967f28fe7005e00cc71c4fe79fca371401c8db09fcb00c401b803d1b65) (ReplayFast.packedGroup 6 0x2d467551c3863a47062d7907ca37f1c7c3a84ce9877e164c2b683d519d146f61e5856d00b20e9a8ddc565073546e636586d90cc146de1e1856d20fd46d62bc83baa367338c8d8c3e30abe0e6a8d7c60d213146b62f385f8a3570dac33487faa1f31bc430bc21721f1184e30b8612a35300f411a51a7844204f428f91a58d8a121a899c0e32265468e04291a1a07208e28cfc1950d06133a8cec6f92329435686a837ca33705e4334832ca33313e437b85df06b61ac28cbc6e509b214628cac21f0a3d451e10c9146a3273fd401582a905dd4646156833aa0f317942fc473b903e1cea24dc63105f6196224cc49b14e6294c24c8a648937126c83c8bd2a317128424f8a568927124c8c5518f895a12ac5054493895a124a8c6c147091141163339044a317462c5d384af149d462e24a849714ad124e255849314d10436088810d0409462627083f4a30f06241aa81d0a30b199c26e9072a307062419e518183160ffc26850e181ca43828bfc32f22fb1e4c3d15157a2ae0e52869c21b21a545ee0c4908ca2f3085c83486f120a61e841be513d8ff644f27fdcffb01e144fe89f80f0a2ef015c125511f841e447a8bac045012d45ce3e787f0a2e3034c1ac9082a2df051c243476f902e1dba8b6c13d090d1e1e1708787100141163729044a2d70e3c1c684cca2d310040c984d0a2871794392872b0f9a208c8a15167826a18e47f5516580ea03ca858d0b101e5421e07990870365458e02b856f2029458639f8692a2bf05ec25e51298e061fe2217c431085e15b489483f4a2bb030439187b6a2b709c402b91598e121da28abc59322ab1c0c3d8515383ba12f2898c37122614546022902d005543a633b90e8a29f04ec0b5514d831613c40eb514b86f606d48a4c73d0f51451e06d80f0a28b06140c3802aa28710c41e385faa2831834847513f9ff21d1289ec8190bf144ee36286cd0d6144e63918814a26f09e414351358c861b72899c5eb085d44c633e833b0c27184c36e512f8bd60a4a896c59322571c0c3a75129a00e1d1a893c6810679449633b84ef0d61409637e9024a24703642f38846a1e70d248795101868e4402890c0d901e1447e27386e50a3144161a49104a23b082c2729042a23715943bd4f558a223d5288cc6e706f61a5488bc8170f45445603f80f28e3b03142c987030e39444e10d9042a223086c1a09042a21f179c87bc6f121ed44368298724a217088428f51099fea0bc2883c0e30861441610684e72085440e34184d2a20319a427386e50fde205c34950ff82760bba31bc1710e960a8431b85e30ff5433e2f290cea1fb036c21883cb0bf543ee06c90f986f6435407850f7a1b2431c2fc473f8e7e20ea87ac13b05e141168228518a1e71b9c1bd50f183161342877c5e5085d43b62c283baa1d71e7c41c50e987f21342873c55721cb42ec871d0370ba9413e107904ea1c30ff405b50df904617ea86ec1950d06134286dc11b036517f636a84868bef17f435a85f6a1b3083486bc6f106f5435639587a8a1a71bcc1bd50d181720fa4215504fa17a413c0da50438de60dec8218518a19f036c21750cd903e17ea865c67709a143262f2839f0861431e3d58824a18b05ec33384470979430e28c90c18fe6208a85fc84501e542c63e68724a13b17ac14a5089908a17ea843cff90e75415e33384bca0a307fc0b750458d2a205c3f7503da17a3fec079476b8ed61d22816c06100c6081280ac7090e8d3fae0f587fc908f03c42fc88458e5a2092421c3ab090d210606d80f28e530dc4394483f8456427241ec38120591c3e114870e906f0f2c8444835841e4142418c033207920be1b49044904f141c8584821814640523fac36f210d0de61b483788fd70e0482b47798b661de225fc507097d08ee113823a853b08b414e4235844e08d21bec36906f90a4e1b7829284db08ac1364271845609c2137c22b04dd0fde1c283f68fc3085c7f845198a0a14621d0c38307410e9e1c183a685c70db4171424b8452092a123c229048d09261148248848b08a4122429586de0a52147c36f051d0fce1c283f285bf0db416f429186de0a42135c22b04d50a9611682a4854708b4151429f845a0a7a1bbc36906ed0dd61b483748f5b0e2c7f5439587020e521d1c38307450e961c183a487530e0c1d4444f870e113a217c50b085d1d063d687408f571eb43d547998f5a1e623c3c7ad0f0d1dde3d687768e5b1eb439641eb8fea07aa39ec7f50e791f463fa87d08f3f1fd43f0472b8fea1caa009c79f00251d5e3cf87568e471e7c39147198f3e1c623c1c79f0f051c263f587088fcf1fac3f347d78fd61f5a390c7eb0e41207e410881e8f9f20843e7477390421dca40bc83710691f7641b87dc8f2720dc3c947fb907e1fea386c83f0e191f6e41f87da8f9b20fc3e64791907e1e420c1c81703051e7640b879c8f1b205c3c647c7904e1f1a38fc8270e3d1e2e418878a8e9720bc3a546fd905e1bf2360c8430d81200642386c08fff210436047fd908a1b023fdc83d0d8114be3fe852e8ff31fec297474b8ff214ba3a4c8010a5d1d1e3ff852e83d71d240f547458e8e07aa3a0c74b03d51cd63a281ea8e1b1d040f541838e6a060a009c70d00251c2638480128e0b1c1400947018e02004a37ec6fd00250cb61b5832c865f0dac19744c18a0e130225ec5070979)) (q (ReplayFast.packedGroup 6 0xc7446751efa3de03dc8ff920ea36f46dc01a802f188546de604803b17dd03de07b91b7241f107465c4c3b9876472c627520b8ada164207bd20b1862334c8db8cb92366334418f8ce3197e483c65785af0812330c0fd86d308321344665809d0456153c2b6837304ae09545fc8cb300b20f2c07b87110e36200c40691e9238e164c3b082fd05f6138459540f787061bfc3a586fd074e17fc22580f708e61174663520fa36633442a791b71972472c661809f0832332c13d8cb5035a1a3c89cc0c522721d82906cc0900b2353a905d1b7083632e2904cc090796353a8f9c7690e42471a8dbd1b319a2154418f8ce304ae47cc1ca87b10e06095465f8cb30cae46da6bfd1b3063e338c1e883c51afd481e81c91a8a40b00f477a8bf2a407183484552018d1e30da8ffc041006a2fe28fecb2705f62df28fdc54304f147e607d80fd23ef32c48ea8cc6a3eb027404f8d052396355283fc0350f6e1ec438c8703010a0bec83f51f387860f4460751f1a3e2154c2a88cb8a3e335942ac8cd08e6b1e1439a46ad8d5a202a8f7c257063d041e1b88373020e0aca8f6d1ad0eda1fd28f5c5610d5618a28f4c0590109479e01e81532345479630782b2a3b70f0c1e891da9b3f475415e8d9f08d2327a8f1c0a904f1478604e80c0a3bf095c60451db84ae303a385c70b0729476629d8252a3af00cc3a6823aa3970dc48e2c5c5016a09e2894d1290b2546ce12c831ea25b16cc1f94ef5806600c46344cfd862a198267cc553225a08ea67ac50b01c607aa4c3c98705f2262a675c7090ea9338e1b98cab8b0a01c41294c378aae08e481b8760863f33e4671831f19ea32ac77a8c37007246cc3a687550ea21ee439088110836102467e8ceb0aae47143b09189813e462406251b399563bd461b8cf919c642ec20d8cfc9deb33e420e8ce299f30c7c2358cf499e31d5c11c4ce98ba22054356c757046d0c7e26a86ad063e32ac20c841f0842102c6718cfd186e33ac2ac8041238a42ec04f874d0eaa1d443dc872110220fd406285d502f608341a490f319bf45240d94cdd82b6021266cc09f17d31d5439080c4952f15b41d046ada3ae32ac01e8a9717d233d42388ce30d5a1d54398811d0352107461b4cd780ce0eea637c0a30b660fd25f4c46f23652a5e655803d023611b42378cf519c61ab42138755186e10443908ceb115b027c06246ada35232aa190c56507c20e6a18fc31f0642476218fc8ad19c60c8466f8cab063e33e42a98c6f007a08e43a787030582159466e86ad0736195c67448ad986e0c84655831f19f2154c637803d04721d4440887550f6a1c843a6901f23ae089c1c088ad19ae02743848a9719fa4714831907d01c211c42ea91c70ba20e54060866903420f440798ef520e52a5e190828319bd22b6190827b19bd0c86637811706e207cc0fd834119e233648ed8c3703a2069c54b831d19ae09fc6788cd918de045c0f981fb0682476c0e88371186e069c54b831d06420dcc547829b19560c7c67c8553007a08e43a9879d06a222b453f874d044e2fa41b38cfd238a1a343a585690ad6472a8edccf119b2476c18e91dea3b731bc08b834119e20b1c655831f19f2154c01e82390ea61e741b8834b023646e61898a3099e3475467891db2371477e13e8cd6a37332ac18f8cf9057233741a0855318de00f411c87550e62475c08b81f303f60dcc61b81d1034e2a3c08e82fb23722aaa8edcc6f08d2119c671842719e931be63782c319ba0c7c67c865723b52b5656a82fb1425476e8f091db23be2bc28f0c37123be2d6a8edc2bd19b23374655831f19f2154c11b87530f1a0c0416782c519be0c8418e91db23bf0c7c8dc51db99ae0c7c67c8be906ce09fc5ca8cfd0bea4732356c263063f1ab418f4bfd83a2109c0ea46ad9956155c67e85590836338a18fccab063e00f411c87530f3a476c5fe86ad06a20d8466f46ad995600f411c875110221ab466f81ab19ea1aac8ef46ad8d5a477e67e91c50ba9476e3438bfd99560c7c01e82390ea61e343aa873123ae11bc671846d17fa33d408e842723b547763068628a36710646714bfd82aa11bc8d98bfca3b730dc2ae831f0236069c66f82c119ba118c678860d0c52193c18251d98502337a8ebc0fd01f633c466c91d586e20dcc8e9c1130c320aca18fcc6f058a0c7c15e8cd8a38b16bc8e28cd6a3a320442e751cf846a47268df80c0863f098418f48cf80060014138900105450c7e6558bfd0066337c18f827d050a335c67e831d0aae08e43a68753203e1e74835834d19d61a3c20b8cf4863f2ff466f8cab17d20dc41b38373186e0c7c58f8add239233f414390bb238a09943a988cf0f3a0d34345868d239a0b0c1678cdca3930dc456e85890b922d642f389c30fea1db42fb48cf995618de85d87511022155c2e8431f995600cc66f858904be08d466e87530f1a0c7c327815b06090c7e6558033046a1d4440887530f1a1d3418e8cd706420c7c1b98637119e2cbe5ca82fb165d233e655827f149233f40928557238a173c1a38aa88c6f335c655822717d20d9c13f8cfd0aae47148e4830505fe18c4374829b05324734467874b0c6e178c40c85faa39b179c8e5c2910eee20028e4c367029e05648e582fb15e247244e851cb86ce0dcc56a89bb2393036483487730e89471e04e80c4a38b0dc42d485ad04f2) (ReplayFast.packedGroup 6 0xdf291bc6ef217a430686085faa46b1c7c38252338de20dda918d0cd0f4d48be2868513010a0efc221522da22e1a4a912d1a10111488e288850f244d318e912922318c548ae3069026a4531d543da8394a44f042422b505b871e416a911d2230aa20e543db8757047230d2626cc4d217230e2912c0411869488e2888513077e0f441e18bf1189a488603383b6a43f1bdc27e9194a43b1a0c0ca833ca4370d241a38a30a433181433482a2a1db01c48765217861a0bc28aad1550b211e1e1e68551236517a6124824b0bd218c43c346038c06181c19652158af20ee2814c7212051483633b84ca817f01dc05f5209813e03028efc56f00ae09221f9c09f0b5a0fca1d2c56d079601641d251d78ade45da8dcc56d0796164a8c6d00b0e01452e1e08394a023192c8c64c93813e16b480883f298ef00e40198db8988309cc0c88336919f04041518c9304711c1e3838525046e1d3480f817118ed1c1e14f88cf0e0e1d4c11a4c3b987a30ec1628c409ae3402c3a74c3b858601042ac82390e9a407c0b88d7118761ee43ac80f7187e0b2c8dc82a10a5614a42ff86070496314c005914aa37303dc008800d0202092c62985270c1a452e84c84b507e935c607b831d18ee0b2c1618c3e9acb1834657c4c3213131de14f829d0a560044138426b89622b2a0c1c18304d631da649c1710e99091e649874d0472149429082a10eb6091a649c75902e2475a63bc281188509ae0c1828104d52f9e0118278964b43cc38687a0938f08348a547498eae13062ac80410471060e0c18d3d08de31ea136ccf50ff9060e0c18c4304d711bc61541838b76356c135818283470b2c1814183990600f46898beb058e0a146b5855704721d343aa87530ea2407c0b88731102235c43ce82f501f603dc1b3831d0b5e068c151829d04da09c4346868b0c020b5c145828901421ff459281eb0412060a1a5c1550109068e07d80f706ce0c742d7826d04e20a8c1a6834f053a173c14582890142180430286f103460b5c7f5426b84d631dc23884211a3909ae020855904721d4440887530f3a1d340b8901f0eae11bc135827d18e509ae18e834b04da09ac295841780220a8a1a5c31d07020a1465285af069609c4008829c869703dc12182d905ae0a24145831d17ce08a41b385af04e21d2405086050696173c1a6834f0de208347f5434b863a41ac646841706961b9c07b824305b20b5c144828b063a41ac6468be704520dc41b385af0d1e1a2c138874919321ff405086070f3e07ac64984c1042e130c4e3441789d2105c64c4183863a1e741a582130dce0df43d487a103d61fec07f80a10cce060a592c371023a0d248dc482d8f5620b22ddcd5b197216ec659846f058631a23c1c2a30f061d223bec6ed06f916ee61882810b7632c407b82cb05ea0dc41b98cb5058e09f4657831d164a2a340e68ccb050a1a3c66945bb8efa32c407b82cb05ea0dc41b98281196a0b1c2dd8623198e2c8c59884650686332c0e68a948b7732d4658837106e60b1c3118b2324120c742dd8cae8efb193c8ef8285196203dc1658cd32412331c303810108ca0a84665877d039a204490682c5196a2a3418e8caf1aca484e29985430c512a361b88373163e2c941a48a8ca41b1554343920d195e483e2d785d4a41b15546b285a90ba9482666986d30d9607ec084860d08b6108466584d1239632bc90482c50d6148261b88373058a32d4347831d1649478e35782c6a3bf0bd414082c6a3af091c29482a0a06f0f642d34d7f8eb209226adc2bd1ab611bc6bf50218a7a14d42d34d7fa3aa11846494d798ab6169a6adc2bd190647542318d5a9ae309f46824a0f85f20bf45074d6586e2478a6a7c057010933c600c8021012d16ee1b885bb23c5338e04f84b707e9312681b85d088530f2c8f440f79a9e107407b431f99e2205207bcd7f1a9e359407b84290aa60c7c6718409083208e4810874d0eaa1d446248d711af21ee4390918990224622810c31f04ae35fc6b280f70852154c11c902117de1d4440887550e421d343dc8d4f083210246b280f70852154c60e8c1523131d842d69188a04303dc6b284290aa608e43a787030eaa1c5c3a686ff1b0715b41e5805923bd35fe6bf8d6501ee10a42a9831f19c6360c2b68257184e0f2c02c91d704721bfc3aa874f074e1c5c38191db23d135fe20d8d4f9aca03dc2148553063e338c810807504721d343aa874f0dfe1c5c3da87031afe353c90692090ada477e8f483a723b712742c950219aca03dc21485530472359407b84290aa60c7c67187550f6a40848ef831ea367195c2c95021a3b60e526b2c31f04ae03dc01980390082302420e8bee88530c7c12b91b31846408421492131aca35fc3db8757241e03da909c41d204110a607b91b323e2155c2148daea04346cc8108daf242646cc20d91f0a42746cc8108daf01ee308c019823923661d543da8d7f08363592908c09f07e535fe07b80331afd40868d98c5f01ee308c019855723de40846c9809f24221d343aa87510f721c843da881107ea03142ea84e11b4a10646b28d7f9afe0e52908c0f70aae483e0198238a04346cc8f780f718be155c61180332396343411c809d0e9a1d543a8901f0e42204413780c10ba217542f386e320421fd28f7c5af0b5a34348e58d9281ef0c7c12b91ef01ee2fe40178c30a3ff))) (q (q (ReplayFast.packedGroup 6 0x7bc0e944518316114427a84ce8ab716d42ad854c9b4715f41dc46db8db61b542888145090e368603582049b3309341784d8b893e128c4c64d85893e128c52c4c3b81ee34dc6868d21063a0b2c3834081a342020244bcc3b1885225644a88970a9935be10682170426260a4afc95f092e25ca6accfef14e63fbc2488bd299ff179406d87a90f4e1cac3e8881f21fa03ca67bc5ed0a9933ce06c8ffb217920be379882e99b7036c2f28430995b183c3144c4d8bca48da61cc31702d5306e231846f18711e0e10781b48b230be417b8a72880f1e0c60d84070b12164408b82b7083231722c8c5890b211e0e22f878318371074203cc1b04ae101a60dcc4d073a16241f38c1a987348ac6af4591992216423c1d22b19ee315a203cc4d0706201c2c48c91056e164461c8cad2446089c2a98cf3057a336c3038d5919ce35bc3c1823919fe1d34203874a9adf01046564d5999ee107461c4cf78b120adc648c46f245632442318d5e99df33bc9158cc899df32442348cbc992310646484cd58f7e1d52648d22b08da118c6ce44078b5216b42038cee989b33546264c7f8a22144c63f4c4d8b120adc62685910a22144c9118c9119ee42e46ac8d5308ca10846be4d598b120adc20e8c4c99ef16242c8922319220adc6268d5919ce11942108cf69ab3109c22f8cf69a7700cc11d4cd588c63352691c03d0471338e1ed8c7499ab48ac64848078ada15bc91588071922118467148078ada15bc2c4922b1922118c22f82b7100e109c6264c918a22144c67990b91ae931362888513189931d62888513244130be38c87c08f070adc211878297cb00cc02b91a28b2331b415b8c2f19462f942c88553008248a411d470b80821c2a2c8c59118ea159464344078a1e144c055840698eb0efc2c88c8718c7012c3bd4be5883a321a3c1cc630836311a2d8c1010c0e1e0a15bc2b7081a16c23d8c1ad018916c615b8ca30f622f94648924d18ea153c2088c87007616442d8839499232f9415b8c9d192248ac2328c968b6316bc04e803b0b6132a61e69156991700bc41b47b199aa0adc65187b11916154c654803904721d543da8395081235ba654c3bf24860f1c6c2483180ae20c2645cbe5056e328c6458c918812321a645c0390aa632441ca85918b220f0c6454c918f6e31c63ab90ba97cb0adc3d8924d01721ece16282868f63103415b471582e20a7a2d8c50d0a1e1eca1ebc20b210d0ade38a83d70b620adc63887b1013e16b4651854f1a461a1c2ea88130f6a2f946488ca89a471c541eb85b1056e328c2a787b118e2027c2d68be51922143428785010332031439187b7195310642268cbc97cb143428787550ea21c845f24c9199460adc3d8854f047131c69118d8b08c210646ac4bf787a21faa3d9c7b70f661c8c5f2c811018a17540cc92468f6300e401d85e9883232f215bcd99013e0e149118da3194617a415b8cd51a46089c01c8d6902021d3437e825d04aa30a402b8cfe8bd3488c6d18ca30a22144c69d82bd19aa348c11380391ad20404303874d0dfa05c415082cb19fe42e46c2805904ae30a22d8c41f0e29140e1658ce6889b0f341ca43d78e2a32441eb8419190e00ec651855107860e5420f8ca9013e1ecc408850d0a1e11340cc85010d0e1d82226cc870076328c2a883c30893493c1ca43d799221c546518c8b0a06112464383d7084a32a21ebc5130a2242e463883d717ee015c0179251192e08a404f83851b42153c2d6844d0e9a08e4636444d8dfa11343a544498e2a324428185130a22322c85c8c7104520e146518da10aa200ec2c883950f6a107c65485ad0e8e17fc8138449192d16462888513077e0f441db806717ed140e64581f503fa02e46d381d10832321c65186c90dae140c5fb806720be14c429e86af0c520b043304503807615442898511191642e46388229013e0e146d08be50a06015c1e883950f5e1ec491587590f721bf43818c9704960fd409981010b26164483f85b10dd217a26d3cda70832321a6d3cca3013e154401d83cd072a1ebc3dc83f50b5a32a4286850f0d5614026d0c5110a2615bc2b68c712172322a671c5110a2615bc2b68c7f99ce42e46a94c1b8a1a144c22148078a22144c2b7856d0e3f33dc85c8d7c8e2b328c9158c7f0e2a1c7c6ce84611ac51c7e22f922b08d6357a38ad22b19461594026877b077e106c1f083d50e2a362c22f8d908e2b48ac671845f1b46306c6ba854f005e01642b6871f0f7a1c541d3471f8f8e1c7a38ac715100e476c917471f8e3e4622671c09f070a48ac6ce8dad184235f42a785ad00b215b423a83a70f7a1eec3e383f51b3a11243fc8227212d31fe91580b903ea07f464e8c9103a6325c25b8c7f1952153c2d68ce30f961d5c11e8c6c98ff36840d6828318fd3686286850f158a138c2ef8ac69ad3154c11e4ca3994635a420c8da724563682928c5110a1e115c81380210a7a417a728ce5107e9493e3db872301890f5e288851300ce0f5c1db41cf839e1abc286850f0a0149362878513249702d42e28406a4931abc28052478d0e140288bd1170d214916288850f20b5490e288850f0a260ed41db853b003e101a920c2ef05e20aac91fc24f0a99368622f8da0a25f038c8974ca3a47e328c91184611b4143068608518a47f11a49158da0a47b1c7c38a523b8de2179410b9239a462) (ReplayFast.packedGroup 6 0x441a8e7c64524f113de33b84f6a2f7192c92c51738cfe45ca1aec35d22f502fe01780bea39b0dbc8e6507b953a41ea5d3d2d5176a122c5d34da3886e368a4afc039239d227e978895f113d4bc69788899093a255a978c4af092a225296ac4a125a94bbe0588333021e065a976c56307354bae0c892b094cf2e148998af08ef3122c533476b8b661dac3bc50c38dde430c2fc52e9a56242bc15e909ea5bf4b7c96652e7854e42ba2f8c57f0be14b962be84370be14b8e96f90d6a5c336ec1e18dc0a5bf431c5b6512d814644b296ed03904693cb62aa85511e594b6e2a985570ab23f3a96cc04925454b5e1618168a5ab123c5d152d3974612445294b2986862ca2860c6ef2181289e17c8a26a5a33fcc0b752ab8c324aaa8e7c09d239d4b3e01e8dca95a7155c11c4a6994d22b4a918c6f12462436259ccbb905f22ce2594c179138d2a5617d8b2893fb27f454a52c984be0b1a927d24f09524b2294ec10d08ad27f617e89fca317163c2fd4ad3a53a12a42488ba69457086c10988988b23164456982fd145529ce8c58a3114a6129453952cd8de20df2965c5590e154b262508a46a58f121c24942df8c620b7a962c3c51cf14b0e518918b148d4b060aa8eaca57f15bc67c52afa18e435a920c01b004e08cc957523f860e4a1c9204b71860e4a1c0a39259055648fa5b6c6f10bf12d3655884af14052a761c5838907cd1cfe39f834506922a7239fcb6d06862b3234ac66902f21cfc34a4a95952a0bdc5054ad38b222d3251dca3b05ee2c8a550cad3068a0d245504ad395a60d0c5b852bd94f60bdc5a852bb933e274a95cc1f703fe02dc7f950db83c60cb24e1c05f0495268627490da933f267c4d0834713854ade0f7851ea56b42942a652a98dda4aa24cfc3450692267a959c21304122682958c35306794abe09582c6a55b06241ac833aa557044c22d5297824a42424e0c2a7252e0cea1d4c05f075126ee0218096930f27044c382fd05f626ea4e0c9d113320bdc4e052958dca3fba518c4a9252927f650082f913f9288651882f914414aa63708b92a54f0d4c1538c40a54b09cc05b4b57954e2d5c1a38b9296d30d0c5b452a3821204aa54cc34515314a8618e8820969f1bac3768b8e945b28b417c8a48965f2d3c597529f9b32464a946c5092519385670a83cd07a6383270acfa3079e385294eca4f091e295a534c4a7094a12345344b978aba15d25acc531253912665cb8aa9068e2d62249c493093149de93e9276a50b1bb43788bb897172e2c2479284a53b14cc2f8529b9fae0f147e65299814e02941025285891a2df25c5cb8b094a2dd284dc9311232247445788f90dc2142c3179284830b0874092831321360754048808b030a061c0158233058d4a5e0fb82eea52b128c2538bb4a527008c0955247846208cc48f924711ed49e61849278a52314f42a185f0a51f1e5c196526f89d249ba946c62f235516c611685b0a51706241aa9289854e0cea943c22f04660bb2942d1ab0cd20d1c4198692a507142486286670fba1ffa2bac5750b4d33de2f78cf6855f0abc19d4ee39dc611847675281809204aa93fc485090205141dc527d871e0e2c240527b84660e3c30c854c8107014c04142ab85560bba93cc2ab21fd49de7fb8486a4eb062c0e95273841e2682931c48724c61202938c66702f649be349873f8e7e06ca936c11b036d49ae0c584f509a113de27b90f0a46b48d40625269804600840745267828e0bca859d0b30a3130be02c91bd185e020a932c4a9094e2ee2256c4ad176612c45ef4b4f85fa0bdc5a752638282116a813c1f705e51c4e09790268e031c4c380526189a2132c0c7908aa4bf15b467c5225806648921d4c573075149760ca818d08b5496e22d8484a07700cc69d83cb00b240ea92cc14705e135fe6bf874ca4af00cc01c8dc2a4ab38dc7e783c51fb547468e88750800f203440a901f0eae001c11c51e18fba1e8a814c4090832134280ec03920524782061c0392052030a0eec1dd1c4e0f0471041dd879e0f247e141b9a03a0fd20dbc1b703ba06e2929cb7b16720bdc52a5251808e025a921d24314ee128c5ef524f9496128c5c85247832a0cfa921c4a9094229c2256c4ad095e2ee28c5c4a3231548be318812f1fd540168028248a4531d7c3df903ea42f485c6ed83c11bb9485e1e483cf1e2d476e00b91daa3db00c46ed40c787960f447e140c3818e000c0615059806a41621eec3dd00ce485282cc083105341643f5481d905220728edc01f012d468603383b8a2ab45541ca4081806602022d8c3870b6132a62a88ca899d3155c67448cf8c0e233a41ec5551079225e6ad8896a33702743d8444d807611328a5c03b2295411626c9044a1f7179c8f650ad842e43ea2adc5750ab535668568d5899e7086467947878ade1e1a67ac36f19e9448610b9120a087086482150c589be431287ec55921f936660a18d98a33304ec90b4c77808231da8c4c3472335460633c9198a2e713d48c050f3841a43ca8a6c21f229943a627990e8a2df0884826477984561de287ec0410729425e84b90fd121a0d0c46350fd868a0d24454509791ee24bc1a388aa97ef15445fb5087813a16bc13740bf870a027c05f86fca0ff192c8b7505f8aea15dc36e50278c620b827f7c51922e610c26d6c18b099d114633d84509b4f01bc1db45b583ee)) (q (ReplayFast.packedGroup 6 0xb1a8fac03f072947ce0649292882f0c7420b8270a38704f48dcc63f0909457e335915ea31b083c26d8518a2ff192c933515d89864aaa89ad1f3238143962b791b2a163056c8f44cdd80ae3372225c059070e1bfc37e844b2379418e2c282551056094a809c4331b4d3f2e2198f529dc74c7c22d4d9d88660ee26c8c64126291cd6272882e8e2704bc39a87129afb0d0c86c4d6b85ee4b7a3b1c5d50ec641aa18fc31f241d358e06981d68f63027c3d84d5b8b4a1dea6aacccf238534f6288913494ef2cbc53b40f5808a4cba077c0ef03be03d2694c36d025e1d0268fc1f70675344e373817b09c2271a682c0db2162336a65cc34321b205e48bf42af8cfa0aba641c6410cc131d608093269887154c11b45a18b3616842a64c098d9a0cea44bc89718612fae1188286951b15642a98f8c8e2b123c2548a6a8e0f14ec29985a68b9f1904177452d85520baa1b3d14503a1092604a816c82a346341244005800a34f413d8d05050635ac2d78281188647d465c90bb0e9a407c138875110221d4c3c6817101ee418c144828b0aae00e41b0822917d60d9c1b982bb058a0b046898c831a520c9c19480fb05960a8429686010dfa01742e781a102a21cba2e7c1eb0f521ff43838b3321ae173a383c6e70dc20c02002ccb901ee0dc40028d05238a09fc13e8d551ad6310c2d68557217647d401c90e50eaa1a1c3908c9d018a320c0cc834705860af45468c751a510016002831d0e0d001600287079ab6344a002ccb901ee001438a8d29059608dc29187068e2b001465c87150066302238ac2351971001665c80f70e9a05c40028d1f1a5100161658715000a0a7268fc74d1a3e407c83e82c30305347e3a681710a560a8c07d82c31905342e8e08ccfa03e1d3485d4c0984ba302264ec037034e031263ac2cb1a253176771846f08c63f2a610c213042e2652385c70b199d1c7e115809d0df91c2e3858d63083a1c7a385cc5d0e16308262ec5590082317465182390eaa1ed41ca83bf078631d46be4c5d8a1a144c1f284428e3f317438f8c21193a358c64891b1056d327691584611b391fae8ae87ea8e3f3274288851300ae016438f4c9d98ba404c6c8924d1a1602743858d63245636741c392452372040468f8c9ca02731741c2809f0e16358c92291b92025347e15e8d1ea48b00e4113850d0a261c243aa8d3b19460f7c22150138aca317464e82b7009a404a385c5590e160efc288851307a20f14651934f1af946e607e80fb1a3e49146ce50058ab20f3c385418f831e04526bfcd7f0a461484802826e9aff08e46bf874d0a4e407c137512b8aa634ec89591b89aff35fc11c536b8316087c27881d4a2bf137c8af536981b244fa9b3c63f09014d9616282c102d54d8e15d882aa69f15e41da4d4989e645a20c9c193269d05a610e81689657352469f847118f916e69a485b909a128a659582fd05f228a2595ca4505f62caa9b0c27d24394d7e9a4854d080a13426d6c60b0c1a36b29adc195220611649ad535d832a4d6e341833aa6b320ec3d5837aa6af0d248b048438c7e210a9aac5390a9618a28b0c4e922c226829a9c5650ef6006c2a653518a0e14246ab8d5d188a0404227901926614d2e1c685650ef6006c9a545b9871a15842dc534f831e00aa9a6c31702d94d2e1fd854ca207065488153498cf619fc2a65347809a1dea9a2c01b004e04aa949c01725254d0e2bb86430a994cd6285850726691f663ab87d88b7316e42a653418f762a5a99fc50b0a0e028c2d983f6a67b142c28385090a0a2f341d58bc4a6770a0c69f5339804204aa99bc5070a0a13d427d8baaa66b1ef437f87c70f5e0fc40018394a663142c2839330a667142c28385ad07dd2a5e2858509152d4cc604f83f0a65f042401552b587120e5c95a532d8dfe46f2995c05907454ca680f80a104e205f437e53278c0e0a82992c65707a6165a22bc4c708b6115c321916c87eb16b41fa4715859608d4383874d0a561c523b5c22b0ed5188630d862119ed4c8e1b986410db93d4e038932280d301a41294de99ea63d641e58de8a64716141dc53218c8e121a98fc6150c221b7298ec6430dba1854244531b8c16182436e509d81c6427231dc63d0c76153298cc6f10fc2211482353178bce1fd286ac21721a90c4609d8221212a0c4415e816aa62b0c4487a5313a4121f241f950d5a1aa03ca044c63f090d021e0448001010d460e1aa9182a623012c986c55f0ef5150e29d854326194c3e09480cf03b14c3622d802107714c2e2c086dca613417c2d3506fa0de074a983c5e50bce2bd22b1c5630ef54c1637c851ea607085c9715301842e0dea8dfd0bb237e471a97fc0d309f60d7c09281d8a5fb085c3788cff06f51db62f382950eda462a97dc5e70bf21db414a518b8dd2462a97cd0d501e11cbe01e82390e5e04727e4cfcd08ce3f2297bc60d08a94bd629e85a6a5e7179497150db81b643e2170c7a50f421e143c890db05c143fe18690fea5e30c4c16352eba25e44cc96cc7d10ee9101e2038ca299d7089c02b8ceb0469464605a91c5232200aa5aacaa516aa0d1c5c34b57868a2b4239fc73f16ad4b565db8b7906922ac2226c5510899452e2aa914aa56709cc97545f18b7e17c2796c5591e594aa60e692d8a4f31bac954525984224aca5a7c6e9169d0aae32282aa8e270bec38951078bd6) (ReplayFast.packedGroup 6 0x22ce2f388dc90e3122c43b47e3888221dc449838d052e123428484f909f613b44a388b312324314247817b0fc624fc84a88eb087a0db409a88711266082c06d874091671234459489388821244246889290ef234443b48a18942228243bc8c512b221dc27d88b890ef23144ac8441126a257427c843d12ca21dc4a486e3041633fc47fd0f306fd23162a485370a8a14fc25184a1093e22544b089351053025454e438d91a20e3441488b9118a25942a485370a8a14fc482837f068a23fc490891d11292416482837e9243128c27d8958920b135427d8959208621da462d21f12b21284311896090530e344148921125a249448288c4925b122c494c4ff117d2416482889b8916124444d4925891625e2482c37f068a122c45f8905123b087448e492189f6123422088b2923b04948c34919891a24da1c6c38d091e0e3446889190942256248cc4a5088224d21c6c8d110520e344b088c5123a0dfa462c389123224847b182bd1d710e361c6892506fe23141a4848d0c4611044a348c586fe0d240cc898123022312492c829122a24861c78924871b2344414838f071a248448a8925923211847b282bd1d792486245897506fe0d243118978871b13544b0895906fe0e3448ec3490c4625921c6c37f0de624641c6895502f64c9a1c6c20f071a0e3c88188ff02f242ca48cc389071e118c2378f9e922b0e241c5838f1f3e11d47ce48f999be4c02474c4a9113523469bb85490a6e18a49be937711a2228425084f9113523469bb84a9094613e44ba48af841a05ec0d948918cce1b9c349486d813e16cc138484fa2fa4622414c38f1052118423782c505763aaa414c389071e0b1415d8ea908c63db2410c64105d91ffe080831d0546400483547df83120cda227c5090a0e113a3e7c2270072027c812479386920dfa393c2a705da0bac3668d1e8ae7094c13144fd9052021225fc573138511ee279938686ff11ec49888d106de21b406c892906fe02e425f93871242141c27e89250e4e22bc105817b087a1104078913f1232245439288210f9a4322393c0d306fd13f623d8931097e4e1c490837f017224a4468886d19e6136c06988ae897f0dfc05c892910da234426a84bf19e624921bfc47b12620dfc49284f9271a11ec2ef8930897f11ec498938f1242141c49488d110da03641b784d509fa22bc105817b01e244fc39287271042414c3ed8739123a41a40da8827026a09941a088f925ce23a21bfc92910da23443c984d519e611ec498837f09e624821bfc86d1252086446885e709aa430c3e790bd08f648dc2a78c930fda414c3fa856f20d216bc3ed8931109e0dfc27f9035115e19ac25f4793925211ec4989387271a24842e484d70f251f3e436821912521bbc46885e701b211ec498884f06fe135486190bd246e3fbc3f687f10a9e15b482987cd0fb63fe483490ef01e602742d9802f206a175427f84f3101a22bc490844b22bd1d0e06c821901e111ee3e78743124a11ec45784d509b24e023e7c743124a1b94468886d01b2086428c87f11ff21f3c05c80f08f9f1d0c49286e50fbe21b410c85190fde205c34983410fda414c46887cf0b9224a48348265050d1f3e3e789288fbb08647fd85188f9f1d0c49287cf09aa1e4a3e7c743124a11ec4579371124213643c9c8d10bce4e2c436474388f622bc468879325fe1d0c44889290dc61f3c2e4886d235a208c220872b222a24523e7c47b115e13ec069938c8f2711ec45792ff11220844436447b88f6082c436447b9fa211ec49686e10fbe1f74468836f20221f3c49293750ffe1e4c8c48297100205e43a1838d071e1d04410891d026204d444888e92136248427684cb0d9a43fa84dc8d106de11ec49690110dc21f7c3ee87cf124a4dd44008fd102f21d0c3a0938310420c6c0cc868709c2426a9c1c7cf087a24929bac50b087a24627e8cfd1041222449ba937d12394dd623d892d0dc21f74468836f20220e3c1c688f922064a0c4904fd18fbe0e3c1c688f9220624840bd847b125a1b8480888d106de1f7428388010e861d0441092831239208609693888fbf0e341c7866926e91f3e23d87cf12591f7646885e712511f3e24a84af123a4df4448474391a20364436447b88f624942459377123911ee4949377123a1d0c490847b10d91d0e276916b03da4c1223dc4e10cce05ec283820b11a203642f386e306de0e2c1c6838f218a111c94187df0fba4e0c3a187730f9e0d1c23d906919b620847e8538f89de4e1a9c6c389071a10aa9c5c21921852a762d28a9ca7130e2c1c78482a70f0e341c7920ca203440488f538589d2138c45f53838fb620cc839501187160e3c318862f11d2404448e5381a6e224829bfcfb51f7211947d1537d87160e3c9bdc13d09054de61109304a193432448e53778c7e49f29bac8f90cce440c49041d583ee07bc0ea4fdf9fbe11a47725373871e127c25384a5091a226c4ba91c312b14dc60c5916a9f7f0f2c7df536fa28e443489745cf861e173a93ac21d24e930e609e8c38a6db0bc4997c5810c96335a952c19125494c9e10784db21654c562c0863f19ad2d5e2ee85db0a992a7e1af81d88987130c280449989322d5c54f834916dd2d5e1a18b56a5b7128c5e85191a38a0d4c8c852678c1a116a926c6d50d8e1982796d2db1e5a3c842a78f1e828305042425245995a)))) (q (q (q (ReplayFast.packedGroup 6 0x21a4483888926aa085c41088e505ee04bc96687a50e66057403a807f04c6169447d41b784ce08cc16381b701aa04944449355094624d448141b784ce08cc1638117036e25f4441890d118e1bc4980833f0f5225b439e84df115d06de49987a90f461cf440b893709d208c434b8829036d24de45488c1067e461445d49338dce4c04879886084cf08cc1638117001208c4499892f12fa220c2f386f1042e24dc98087a90e7a099c4638179035e02e414385c925c5099e0048933110625f449786f104660b1c49b93010f42414c83482670bce036414a87a50e66085c42c8117045e04944519355104223d409782f71ebe3bec0ae8299126124de49782170012036418d836f046608bc84b812511464d5441088f5025e0bdc8bc92cd063a0c8c3d48d1103d524ce18d8233058e0024118893310d6249c2f38937212e049444693550422034c14385c9126a1f7e3ef8922926f24cc49386e30cd208cc1638117126e22ac46e817924dd24de11982c7024a22349aa84a3124624d627d919c926708cc16381170dce0d14499893510761eac980837b10c2084c092885c926b08cc163811712660d14373866904621a442e4828701a602e400483450dce42b4430470f865a1c3c1974933868a1b9c3348231041a43cc0bc87a90f461cf440b81af10521a42498c03319d5235e11988f5058e049446b4929846608bc187882091c728ac49182151119238601d91c691bf181c8ff88ce91af239c1a488a6919b08cc117823106720cdc3669026913f172414348298b9220a2387c2690e1d15062a582330a72151c117854122fe2334184830b113d2336119822f22fe152c29c85470a8242ac410889e919704f404448c98dde17948449146914b207c7fc822f0bca21042fd807510f9221619482d705b23faa431c8bd0686240a426c86b10d20d0c43047df89c6430a359c4e322250e2e10b92cc848b085c97940d7868a4c02004c8cd0012238c06b8349068a229406a88ca81af237c00488e3119a1bc406b88a501aa0d7c46586b30cd21a4441d87ab24662334119822f05ea0b1c092888526aa0bdc41088c881af002447188cd048a235c07780d6848b233446f800911c61bc419f88cb0cd213a41c540ef90761eac87940d789c2224206ac23304620d643ef400986c224b446f8863114a233447086f126021ea4395873d046608c485788cb02f20834343884d045e177c5f580b9165206bc26a811b227622148cc88c921f203bc06a80d7001224a40188233045e08c406a80d7048a3cbc7a48ef301f633aa122c233044a16bc13782450ed22034384920f0532155c77b492d86ca1bf62ef80d317d509161198225045e08c480f87590dfa09bc7978f4905320912494c22f04623d0478a8d7f1ea12386466823304620d0485788cb0686229431188e10952221409292f0924b0d8414346b38462172434cc0d3050d0cfe0ca833e86af08cc1188357215d1a5e34c86b30d2d248610d85e5117d247699790f4923315bc2a98592922b18f42c343778dce48b41bb4905806a20f247fc4df09d213945ed48eb841e083410589ce867f08cc1188683067d2376106820b10d5231600e81ff01ca039c0b780f502d522fe378923891730f2c7c248b39c060f0c7044895878a0f447c948938bf608fc43ec58904c521de21c844290e30994414c0b9050d1e4e2f387928f171e2c3a747e387a23d6a3c9c23f05291c061b4817b1649152632082f089fb00d427e454586860dea09ac50b026914de380808488f70be4820438f9c3a388c1e18e32871748b4879438986a60a9c163426d868e42d209ac5eb04d900a60698a9e803b00a400e937d26ee21f2014c38b071e007424181ef026a49f4362851f08f5007609a801d00524de42a283890f2625e49c28971116614dc37181ed0a9245ac4b447938c4600a229bc135003a00a49bc854511660e2445f8537071e4e143c986e30a9225a48b581f726ca24542308fb28a93151409a801d00524de446e8389117e14dc1c5838f088e4a0c23b8fd48a8b122c29bc01d026a152429b88c512b2088428f93050dee18a229fc4631f8d0e26014801d026a46744388135233a122c2468829127500a600e8389091604d42a48537091e00a44ba4389803a04d42a4853710ee2564014d0a10c51007609a85490a6e151429f87e3112622544ac801d233a23aa00ec8931172151429f85370a92225409a8029071200741c7812b02363b7c765889b88be3b22449c893113523c61a48d1291d712a44b04135884204d23ffc6070ffd21c6414887091d308740e888a183ee05aa43ec4a3114121de250896090e34dcc49a47e38a2a152429b85450a7e226c251889488f74ddc9be88e912e90e3618c824886ff1b9c86a41358fc621c409a9373127504d63f188eb06fe21c446e88770a120e3414b838907160f9c21d807510fa253406d88ff12f224a423d820b113625a4247817b12ea425407988f10e4a04d438648ff81b61f8c46e88b310ee14241c6829709aa1b8c47f88bf09ea226c4b4848f088e199c4ba909511e218e43fd87fd0e4a1e7c8a980f291ff082c06d80f31ff21e9c47f48dd86de2372475c7e310ee122c4b8437f8b121f8c43888dd083e23ac40c882520a61eac1bf890510f90e7e1cf9106920b1bc4834930104ca0d0414348eb91660dfc468c6f10bf5) (ReplayFast.packedGroup 6 0x229a06ac23304620284857808106861504472408182e6078c04088e70de6028400482310bbe0a1c05c90ad10cd02060f1820f01aa08cc11880a1215e0204454824311ee002407082890de608cc11880a1215e177c14380b90c2e21a2070c00921a609043d481e501b2038406e873d0c5d090e1198231014242bc00485e7120d02060f1820f0a0a0354004836f046608bc0408f31064e090c2f3828d124e434c3d481eb025e0b34134cf3306262272121c233045e020479880d506520c9c004826903c6083c282836f04860a5415287750ee607ac16d86c0848702842ef822f001203540718eed01421a1c11882871e82155c2ea880d102a1ee43ab912d09823cec2098f388483434c82a829481030354004826903c6083c28280a10d0e0dbc119822505160a24121866f1dee1a5c37990d30f4202040bc832b0bbe212c3fd8f690c6a155c81a4081a1a61ea411980090482083c28280a106de07ac09782d11ebe177c1198ef71ed2155c118828701721bcc12e8df50c2e020234bc2330462028485788ab0c7221ac49385df050e02e4272904e8cdf0024144828b0a0a0dbc19382a51109083e10d820f11550a9637986ef124d078e0f18009124621ec4b780d921f1078e0508231017206d62ef828682e705cc49188bd046608bc8bf89570a12083411880a1215e240c0bc80090bbe0a1c05c887b01b206d43d4930106ea1bb417a882112e506d6050800906de08cc117873d03d606d409681e282e708cc11880a1215e0a940b986390bbe0a1c05c90d30f521cac33788a910c206048a388bb21d222d2337c173046608c405090af02f205ec4348901228e43a447e463991ee05e445542a580120a9406c886b00120a9406c88610012035415290d30f521cf414480dd01c203640ef862f845e3bb41198f3101421a1c11282310bbe0a1c7a080b90b5e155c0d788490baa03ec01e88110e090a9605085df12521414119822f22fe0284004836f04620a1c05c82a509aa44ec1799199025a238c38687a121a6246c24a892a854b0a9431788ab20862182317c505046608bc8bf800906de083c0da870d0e7204b43d182eb21a60c3448d813111190a9639b87a10f060a92197c5e725c50a9686988aa83c70bcc26a913a81ab078c06a8923117a002443d896f20d241546be40d583c6002411880d510d622ac49380d904161bbc834877520a61cac40c80f1105246b206ac0090462086c06a8861118203642f390690eea414c395881901e220a45b640d581420024119822f04620d0c0bc8f2f1e92434c3d090530f220cbc35c86710cde19b414980d901c20374424887901aa3d2c16585df09e6219c89d82ec83c708cc11880a1215e0024454890311ee083c43480d9120e179c834877504ce1fcc39590d3217a06b40784135858e42ac09540d584623bcc1198f49045e3cbc112825f04ba3d3c6f3856f0aa600cc3a387f90e12402c14c91768143002406a82f5014224bc4be88830bce1bc410b82a48143035409a80a1042e084c189885c814304d437380d505ea08cc118837d0142198c35c86690672241c13388688143035418980a081ff179c13340a1826a1b9c06a82f506fa1e8400480a101fe078c2f382f5054b099c1be41e3860e23ca07fc009046608bc43f88670bce45fc466892910ea21a49468880814304d437380d505ea0df405087a9001203fc0bf885d025e33d44398315110212c443784af087e21ea0bfc37d04ce05f600480d906fa1ea41b7889d025e07ac67a8505129e25bc86a843f00fe24f207fc00906de1afc2f3887f113a036409781ea81431e943c2813501aa097417a8009046608c40f18173066e028435e85e7120e215c1a2817d02fe0c1c47982e305163bcc4988de6814308cc1188173066e079c0f287a120a604d437380d504be0974004836f052a0a4c3fd857101421a5c31c862f0c660a9407f875b064e37d48bb8d710fbd1d6e4728929121103fe1198dd91dee45dc3ad80fe854b0d1418388e481ff0c9c07f82a48fbf00cc11a469790ea099c4ad40a18f42414c0f280090526028414a8233046205cc19b8697109221a41a2817d064e3bdc4988df48d2f08cc117917f0f42414c0f28009052a0dbc37381e70ff615c41188173066e099c4798907113a18c416c83451dee37d47b3803300fe33e2133c7a7103e1ea4395800904622db44149120826b035400482330462249c2f38267026a05cc19b88f702f20604455891f01a60a1c8a685c90fbd04d606a8267124e1b8c00485e710d603640db836f046608bc09a88e722fe24a4186891b12562234284862f02623faa09ac0d504ce249c37180090bce21ac06c81b706de0c4c18a888d125604bc318922f026a141448b8923087e12c4488426790d60844189888c836f198c3338669248d0356004836f0466009c118801b058e099c0db892f10d6249c47b80d90bce1b8c19f8339066e233406a891f235e198c0b988e71156141c46e9167123604ac8e19354836f099c11982c7001206dc34b893b0bce1bc41198231212e0cdc0b983390cc60b1c19f91af119a00241b78027003604ac9aa88d7238623ec49f820d0692220c4b180d922cd24fe004836f10c222dc06c821722cd24ee460834912f924de3d090530f520dbc06c82170fea0b740f548fb8a12141c4a94697822e08cc11780d5024a)) (q (ReplayFast.packedGroup 6 0xdbc11280e101fe036414d82991296215449189770a161bc498190f9042e4c0497e85cb0f521e8439587d120a61f848678cdb20d20a54414802f00ae027c42c80c505b607aa14cc0ff067e038400d834111020a6445a42dba6521c6a14dc0e100360b6c14d836511690b6e00d836511790a6e07f833f01c2006c1a0892d053322ac97e8441116103fe070888110c10386004833f0bce22a4070887310d2229c44186e302f20024071850b00360d04119822f11ba21ac1bd87a90f4233d482991ab025a0a5431582dd05e6219a070c01b06c20cfc4548199053223dc49789170c72142c37186690416002406c85e706de03fc4468313114a03843ca87450d820b6c8c440ff8a16002406c85e706de0a6c47380ff025e24ac3a2831511490a6e285800901b20dbc119822f22fe0c1c48d88a502621d1214cc01b067e0d0400480d90bce089411792310de24c0c87c93010b12153c05d80bd0f521e8439590530f221f84834829500ea015c2d7856f04c60c5418383130cda1c0442988fd11da462414c829b20291c0600480d90bce1bc400d834126021e8482982950f521cac3f0805720d21f4487c80bd01764c0c10582250a164bf48678cdb070a1c040bc817522b24702380c00901b2006c1a093010f42414c14a87a906de07ac42c88890e02221a42cc12f0262165a336c20b00120364112890d12a2216481a897f11ea228c0bc850b0cda03fa454c353003521fe00d835311ed1c0649b91aa892f44cc883912f213a0f2463787cb0f8a1c643dd91e9092e40fa2a3c3410d6514e62739113124d0cfe440894f114e25f446080090bd6142c29c896b067e241c3348179124e21fc460820b001217ac285801b06820dbc119822f0dce24cc3d487a119ea1fec096862b126e0bcc479453990fe2304105800901b2006c1a0836f0a72151c0bd8667124e1b9c49987010f4204b43fd862b126e18bc47948a786c2006a44ec3c11cf122061af801a90f30fa4975487580de36822cfc59f0b3209a2437c1950d060d4c9444863843a427c0e8485d847e424c2bd840681cf039c01543098612453a42bc2750c4e09a2426d25d2119212e10c903c909301cc015482981e603c402c802f013e021491e80c4902b084403f87f9a17e462a3efc36503b1165e91484be8b2b165c2908594869700c41a5457d8afa4c2a00ec01d23211e0e00e8b5681eb007407a45a1803a16823adc01d26a516e600e85b88e8f00749af4737803a4d22382c01d2685064e00e819286cf00741b346fd803a451231dc01d0c751a5e00e91088c4300743104695803a4b42337c01d257118be00e923e8ab700745b8454d803a4a7a0c2c01d0309152e00e8cf68a8300742ad452d803a464a23dc01d22a10dd600e90608657007482442e1803a3fd2152c01d1fe50a3600e8ff6805700740154269803a1532070c233045e03844734267846608bc18490aa8487085c1be40d78dce035a107c5e711a1078e0389062835f154c691417f843630820bec13f0a5903fe1b6922e81ab0d1c34a40a189c249c2040c2091341009e1e58c2e800f155c003401b80361bf4050401b81420204013801b04be0984920916f0c4622dc24788c28037009c430801b001223042f388ab042e05f200dc2330462028485780271152002443088ab1182006c45380d500ea097492080950c4622c4461858f2631035637880090bce085c117826305ea0c4c8bc832302fd009e004802710fe179c06a823304620284857886902f2213443588dd0de235f43d487a10e7a03fc08b81af01720a1c2e4910e81ff08cc11880a1215e21a40bc8849058e097418980ff0236217207fc79100120dbc119822f04623a7c63e8ea71d2e3a247608dc90652154c02b870f0ff5035606a8009004e21fc2f38589246221aa06ac027046608c405090af1099009e004802701aa082c06c80a1046608c4857836f045e03fc8bf820f120e256c0bc850903c61c343d0824283c708cc117917f03c6256a121d30106ea1bb417a882112f5078e096813105d60c3444e40ff8012009c06a820b01b208cc11880a1215e0dbc11781e301fe141c0bd820f120e23cc4bd86710dda0be431893010f520b840f5812f05ae09a20bec26721ad03fe0f1802701aa082c04080ff0416028437b8233046242bc48388f312f625ac0bc86ed05f213bc28f822102f9083e10580fe83c7188c05041b58dee449207fd0d701fe0022013c20b0012036405080810dee08cc11890af0c72249c0da828509f21ac489d86630cee078c47380270c4624aa013c91f0a0e00242f3836f0a96009c374863122ce3fac48d812d24b5078e119822f22fe24a48cc891b1256127444641b5814208c40da40d58142020437b80d5044204d627c851e81ab03541a1888d24820c54254892a803708cc013822f003604d206ac233046202848578027045e006c06a88e5026b0c1c09a40d5841600241198231014242bc47b89070bce188c48482f904ce4b32040c0d5010222ac1198231014242bc49189270012177c14380b9109a139467940d5846608c405090af0102218c06a800903c60d0c48385e7109a099c23d86231211078e04082330462028485780091182179c43180d5109a099c23d8623118503560f180d51245078e06a88e702e708cc117917f1236125c18380e1a156223206ac0d50a82) (ReplayFast.packedGroup 6 0x101c24a84bd0a724b2c60644078a06165c25e840705ea080c0fa816f07d61c2c915850d0a2207f42878d590c461404965857106be2ff22b8cd5f08c6321a281c597097a101c0ad85030aba00cc965857125ba33748588c7e8ae3101c17a820303ea05bc1f5870b0a1e14342888d590c4614040948d5a897b0fac3858cef0cd611842f44479a45635d2212c3eb08421c2a203c57107d61c2c25e840708f2106460644078c6a2fec327865f1946101c403891919f2202c0208757084a303231ac2030a1a14440fa92d71ab1125629c8494884b2fec1f5870b084e10945f890bb185111e61c883c108f112f62b88635097a1434288866d86263562335ccc9244631b225ec5a50c9e165c6518807245618e46648463097918e60198cf88c6b165c2b8850d0a222e9c18b862da5a618ae24584a3149d165e1f5870b0792106423c45718ae248ac2318d328ae315c463c45039946101c2818d3a8ae3488c699853908c234b225cc59d04d1125625c8479877e11e4651849518260f3c6a9453987d610643854479877e0f3423c4503a07213660198d4e897b0fac385922b056e332461a842708c232f225dcd2d1a2e096c2818c7489730f241e08c0c892f0c7446f44958a22144c9a74479878e14442898d5307a64884606444b88ea40fa16dc2db156d0fae22f86d107d61b2426a844b0d6248ac23c8d5f08e20b1464b4479a45615942368c97009a1dec1ef841d08ef0adc62b444b8bbe0fae1f5850d0a1e23fc22584d709ba2b32225c50f0a1a23fc56384e315890fb602a853687d70d7c26a81f503fa358a19fc4e90d250bce06981d885bb17bc2f6817285b72a645514299a43627fc1a28a00844b0b049b141738c4a187413440e18942128c50e407f8952128c5e44009803601fc00483611105002603f80e100360d7c1b08173118e25f400d834121b200242f3801b068210f44bb9043260610ec112417380360d84497407f81c210ec070801b068210f403f887b10d6444c273835f10c101fe03f821705b60a6203fc07f12de006c1a0835f0a72230203fc00901b21b8c0b987f30e5603cc03f84e30a3101fe03a80090bce006c1a0822f12720d7c03f88bd12462264918831310f905ce00d83410f52435c491801b06821ea486b800901b2179c3ba829520d21e5c3718505001203641b7801b06be0d4c45588f70c7205cc8c4888511cd0b6e10c821112464bfc44642998432082c45e42419dbe3b2a112c0090f4e207c10787a90e561f841e9894309ce0a620dbc6ef0bf503fe06c884a81c3006c1a0800906de0cfc2f380e10a0a1bbc0db80ff01b2086416d8225260643e486982410f521e843d3872b20a6207c3f09069041e00bc02b85af0a9e15bc1e985d5101a204c407901f0eb21c5c39087032382475c04291c70b2605e4442871285b7086406c86ef0a0a179c3e987cd0eee1cb440c9069052a03cc07891ad0bf6015c01785af0a9e0f4c2ea880d1026407c3ac87170e4247048eb8085238e05e46944225867e06dc07f891701c2086400486ef0a0a179c8678cdb05b6089486184b909760bca112c009092e0fac1f6838501b2089416e90bd109633cc62687ed005e01642a7856d0fb6175481a880d0cd64ca422584bc85bb002424b84db097212ec23c8219001203641ce86ef0a0a00242f3836f046608bc24a85fb2046208c40c862b08ee33d4829812d05ba0a5224ac54f0ada0f1c3b0880d1026203c37f87210e06471c2c98001092a0e9a24bc3ed0432036437785e720d24dbc3ba90530fe61cac40c918d01e646b42fd802f0a9e44e2179c39d0012179c1b78233045e43ec2fc913d104618ac23b8cf5025a0b7616e82f3090e23ba23cc2190012036437785050bce0dbc8a3913f0e4a450c23c90530ff60a5416e859685b703fc19f81b7122e433c07080090dde179c16d8775104641a48d685fb0a9e0a6a16dc009122e086406c872b01e203cc37790cf19b6027c1e4848b01b2179c16d881920a641a414a8c6f203640fa16dc5e7235a17ec1fa901b23790a6e63787b9202d06de070801b068206dc359886a836f0cfc07086ef0012179c00d834101b2086414d81b70bf2448c822882310321cac3e8905301e600bc0048497122d06de48b800901b20b6c273884b0bce447c3f69053052a015c3c882190dde1fcc2e6850500360d041b78fef070606dc3fe887f02f21c3a16dc0090bce0364377891705b6437c00480d90bce086416d8775052a41a42e585cd0dde141426c87d30e5a03cc078805710a215c226cc00901b2179c16d8775052a41a42e585cd0dde14141b78225219e336c1c280a300be18b41e58571228e33cc39284d90d121fec21786350c66165a316c0090eea41a486780a3070a336c06c85e7052a15bc2e585cd0dde14141b7822510960f1c26c868918de10bc3fe87c50c5a1dfa2b8c79700360d04004836f044a00bc89a91c70cd21c6c3fe93290e1d0b6e2e582190fe61cac3e8919701e603c401790cf013e394214cc5cd0bce086406c86ef0a0a0dbc3d487a10fe61cac829851901e603c483482950d1200bc1e9809d0ade0a643fd429b80120cfc2f380e101b21bbc282801b06820dbc882930321f2444c86982410b9a1a243d487a10f4e1fec3959053103e15c43f09069041e00bc1e9809d0533194438e40e180120cfc2f3801b0682))) (q (q (ReplayFast.packedGroup 6 0x23fc27183bc8a7f25a45ad83471731090676f824108da226a120cedf0a7e09024bbc68721cd1d763ae83ba89af135c2718bb0856b0ad4143497592de2d524b9c48b094629aa4b8cbd5092229d24b7c34916d125b62f385e5150525ae40b907292d32a84555494392aa08e23aec75d0ae107260fb8942838307240e0820292cb064c26948b78daa22da48dc02b0217042c48d45c18df2320a2dec5bd0b8117f693391b88a2317f428849558082255235cc6b92231258e0f8843892c3335481f495d8666256e8fd82b292b31904296477992b21de4538495989224b6a4abc4e509c62ada472c03b11c9255601c803d1c7d24260c4890892a747149ae924a92a30d245a9494f8462044c8e9894d84e600aa4a4c1f303a1035627480d4928f03ec3e7494383de074249fc3c9216123160f888c48ed7084c3b5436780360d9a325c557241d156e325855a927b0f84976493b8a6a116a49bc093011e24ce004802a90bb08fc42e48f9841623e20a8c22902a124c61049160925f1b9c9ab47eb806a1faa3e7c3850f9d1dae2f38d6a88af0e143b541118222115a496c21d20dd14b6943852c85630634158492ba3a6487482d462b893e18aa446c88d045e0baa493c2eb05e208cc3224697a50e1a5a491cbbd14b20bf45bf491f87923e12440c2fd05f228ba2c8c59111010cf659b8a5305ee2de2158c01b05620cf248dc10f0405246608f816a922f0ab419b43798dce445c1bc42b184ea0ac419d4907920e384a488c28d090924361a18b62921302c413c49079f723c448958fa887bb232c09e83dd02dd22a6454820492071b3c3584901824204a401548fd9bb24b2c70647058d9a1c1247dc127023e00aa47bd1d10471217607b885c91eb07dc05b82e091e715843144897912e060a477c56110e5101e03e812a8293101c0a448ed854e43fa439c4bd0c511446288932104d1214e429887311cf010472548e5807e38e22c3c6470b0d229632388a4877b135c563406f80de04f41de48e38a6214f431448df854a00ac03e816a91bb0a6450648d791ae295c51282f9147d235e8fe82f705fa2cea468ca59147e280c4788a50911b19141774889911a2222466c3fb0b8d143e2ae869f0a1d231e17c8ad69187192c2a648c18cfa1a042d048bd8db2080424347058b8e1c1245bc6cd116d22ee36c8201258d22de2e38644916b18f412946a9839e0eea350c6a10d5122c69308454915722ac97083d1258922ae7388e73079636e2454cd3d0c8e09a244ec89d1ce20f1c739489d879a2272453c8a71e2e0f1c78f48a7879a0f04792486990d22e62452c3ad0b0d07d60fa84a309222e22440cb2d11022e4210ac2151315228e34082689133056c0ab8dd4911b41dc0ab8db08d531aa41024889a0ee36d2443c8871d9a374c1e28ed4910f221c1e883c31b99221e6e583cb1d891916324864504d122160c984d08b831704102488387a60f1c6dd488185f6291a433c15b10cd21fe6ff8f7b078a3df243ec0ad01d121ee1e68f7a90eb2b6c17b8a1c90e700ec429486b90d63e8c1e38f9c90d70f041e68faa818f49540638e210786389a3f1cde910d61f8c6f5486b87860f146f8486996660bec526486782ae3722430d2c11bfd216636a85c690ab0ab401541498292080a158c2b104d1214e2a8915490a31bf41014829854a40ba409c9bd13b60be44e6480f806e06a404f880797d208d23edcb2f145a29da3dfcb8505ee2d023cac54905e215dc2d34781a33e47123bfcb7905f22cda3b1c28d09051cb631f927e88f716b431b41b98b5a06e2059c0b3015e11ea198c33106660a1a38ec68f0ba51c6e2d787628e271cdc268470f813e12ea385c193080202da0c8c1910e03063401546dd86e604ec10146d781ca110a368d21d255513be37b84ef0a3d1b2696b816e898b11f426284c7040a073c6d141358dee04d2344c4e9210119ae110813d02d5197e21990b88c6b45ec22c461399560c3c41545e98162080a2a6c3070a99175e2eb815b02aa3a1a2ebcdd702ae37122cbd2f50c5115f62ab8236839f073c43a4571839e15f229cc1cf1dc5144e0e7929c8a23073c98e450f839e4c22286c1cf2531140e0e7931e897b073c98d4069839e01a224ac1cf264511ee0e7900888f3073c82f4477839e184a086c1cf021911d60e7847a884b073c8984407839e40b21bac1cf06e90fae0e785d6856f073c807407d839e01f2102c1cf0db9080e0e7820483fb08742da816a83eb291c2458a42839f0adc0fe83c1039e11d40fa922b080e0f9428685111922325c2458491174e125452941f5884a07d20fec1fd19c6101a0fec2b708c211e20e7c50d0a22073c6ac81cf056e0f042868511174e025420341f5856e0e442308c1b245611da0e7c1f5056e0e441f5870b0d921b5c2308c1b2456325c0e782c31a8e07f433041f587d61c2c101850d03ea143c31183170a0204940b544bba17600e48e442b78a720adc2128c46856f48ac29c8d5f080e080c28685110dae144c6488c87056e0f746a98475097a356415e816509760bbc68b8d2d0f02096c3df8ce708960b2c24f8b44897b14e41f5870b2456357c289840707ba354c23a81cf1a8207f424ac3eb0e1614342878623024a14020fec3eb0e16073c368851103fa125452182bd0c460cec5358345146912562868511094e128c2d28ba2880f) (ReplayFast.packedGroup 6 0x37e42378a949bf33c6c2318e8a9beb42ec6eb481581b2179c40a4df187b248526f7c2830035112601d844891cb2554472484f909e43ca6f5d2af041d37a610790c721a5379e0d4880692073fb47c584611f311b1e36389029b3b110c21c91b51a652f4e2bc83d91b392e9e5d3849f17a5378601991a28c6b18d43684ddd89fe07626d8c06101d1369e1d884869b430f3c6d04da386da0da45934da187823892467cdfb119e38ba2e1caaf01c62a0210ac2150b8637825a6cb4d156935fe88392d9225d35d65018349147d35c66f081551d25170e1e48f2488ef11dc2e182049adf1d64326c56f0495184623e85810c2219326b5c277050d246609b89188223469c088937a9abf15c41dd4d5b879e0f346f04bf197e23e826a9c531268d353e04f83f49a8f2ef45bf82f916793506131822f845e01c40154d3d8aca4d1a696c5e521ed12265178488820b041469645739bb60f4c78f453d916e43fa29ac53d0a6a169c2b94d33a1da098a696d06d04d134a64178b7e842b0f4c1e38ddc82ff05fc10a4d2382fe348c10889ce9837306c4f84d2382fe291c10ac2190429347e05280e89a2f35bc5004a27944e290266fc767149e02da5e0c5050a12142c5e0455b8506156a65ec1ff055531065fe808890bb21741294bfb8c8223d25b5c11503da05aa158c023056209e2560c65719512a562308e8e946f2dac2488a368e03474c127927a866f0cdc62087008ab7156c51ec41b181927fe5fe8482909312842478ac08ab7106c2ad48258532128c39f455b850a09fc54a85df0bb6107c2ad8095012615843148cad23ba1824163800913fe31fc2fbc4411ab1156e2b083bf001218a465691dd11c6182483682c70ab6337c1318589104a17dc51e89ff17f520965278767109117de2e489870fb617dc41287ab13fe27f45fd820b21ae28b6220924e93ff3fa42208a2c8ab727fc2ad8d9904b241ea54ac0090b4a493454a82570c3a1e0c5b4c3db12292c9678584611e1d1ab62a986ad0b252a562d2800904c60f9c2c2861d0f052126093811f081a0f64424407da52601f4095495d813a027c7ae4959a11e0b1a494c92902e51efe54a87be816302c44ae492f861625622f7c6471979161e2f7858681cf145407348b38df222ca42bc68116490076118801c8e0b1b54382450f8d4e143a2cbc55d0b2d0d5e1ab88568b7315842dc4213842624ba1dec3bd16d1344e1ec80729a23034c9404a9585fa2a5243ac87515e12ff60fb81ff17f933de67a81ad035638ea403c039100d1bf637e81d699eb3ab47c081a91cc133be27d81d886cf087c1b34ceb81a2013a47ac8f505dd28be3628a2e99cf0f6421c4ce3843249ca66fc25900ca094a322c13b0c5f19143174cd585da0bac36292b6999739dc73e8e55225636fa664c59d049e098a65ec3ad0901267e95d899f13960d0c4d44ca394f228241a48a48821708840854c9787aa41fa3b1c1090ec5324631f9276990f332c0d48c689907019c1ed8da298ff4a4c9518910926f09cc156893696af1b145ab85810f5931f61e18df898f30d0c5704c7580d603a2636c5e513bd315e10f84fb22e1312627d8028988f00d401f8dc4986b071c5154c2f819203340154c29a1da3ff46554951a11e489c29e8712921b07e40f881d085b70b6c486895106360d1c16d4c2196f62eec1a48ab292db17942f38b5512da0d2458447fd8bce1ff260dc4e713f1039e93c86e50dde2f8a072c0e501cd304e0d38e92981b0c54161841f0ac2177c8ee824097a712942468bd28b0f0ec42c341c7838e06fc1014b2396a20d1c5914bfd816e0a321bbc34506ed282e5258a7b0692282a5fdc299095214fa3ffce2f1bf6384c6f787ff1c512fc67b78f571f8e1ffc7e2490d921a2dfa5f5cf1125963e825f4c13d090a2f6e3628b5697ab3ff46ac4b99a43a4aac19c83370c2a49725b8c18b09992da656684dd158921de206887696af1b3436a88a8968b0dbc9b44b3b883e4de2548c011193928be36686d50db222a2368c6d123a525fe7888e89035239324bdc2a711da1b3419c45d196761742431ca2f10c5134e39b84d28eff1dfc5da475d8eba007c010897e91732a4417c8ab488a345cc2288268884b10944bd88b89683191487a4a2f819a032415290908bd302b42f448b9884a28ba459c63f0cc10bee17d8b1e912b22e444a88b295572dfc52c82f71679170e19a85c2951f276c17e898c93fb27f45478a0105f62aaa45ccf8d1172380259dd02b072923d60ff88f4966f3e2c599d2cb1e09215695988550671050615991d302812cbe2ab8c49047127a64f489e7091e27c2592c27525612b6e39f84a10a7d25ee13a8268923f25ec48f8e0095432a14571834315dd27a6250848b13d1212605b866f109128f67bd92cb1df501f6074807c91bb1cfc14c84af0a7d0a6614c88dd149a0d0c51e453f954214fa342c3050f1608e22e1c5c30d090bc67a982f0958f0f4c70c4a9d8aca477254cd23d0f6129de2bc843894d708c44e1817283e707cc100816e94af16bc31b4a4f83e24142521c3af00e50ed623c826885e345ec1da8da70b020bc2517d12704d128b62428d589457005499c49ff8c8a0bb24e1c5bf0b860faa4d0c63523a5260608582b292ff065c0e7497d809a4c324bdc3cf0782380a4bcce59034e3a524b4d2cd06fa226e5a78bde877b)) (q (ReplayFast.packedGroup 6 0x2382002c1070b6200140c1849718bd0016083823b0b6247c466880050076091c260874d0eaa1d4480f8721102214ac6d7827b1a1a407452b91c6848f08ec1418005007616c4083823b19a22fb41a080f71b5e394415d8d2101f61304597847121ce1d3437181710582486469b9073059620cc12382a1053a179c30091aa8b6316c4160823a8a570a0c11d44698cae33e21b9c8e3122d0a7e2a8915684770014083837304fe0a7c606828504fe32cc69b8d031a4a30fc020823b0e9a407c23491d51a62119420f8d3488d3343c18e886d081a34ba14fc10723e200142348d4b19a2010411c874d02e20a7c0838d9f00090a7e68682f501ee348461d82cb063a14ac14f4469800a11a407b856f00762b020d1c78b03450dce08383730e22308c002900519a11c461b9810701ee08fc131800506e611a405c8371050e4714161855107020f445fb92cb0f6e32d46348cc30e46027c64e438197f230145f9838118290dce12e8005020e47c4234837101720a1c8e283730b6233446a58d930702327a2d8c00508d200ec07b856f079a2b049658cb28703069c66c4373807603dc12e83731a720e046d7437384ba00ec07b83731a9634941c0c56f15810dce15e825d007603dc1b9856f07022b0468743738d961b6433080f706e20dcc8f78cd11b2634dc69090e7259633641658687094a2c8a1c0c0f70ade00ec1c082290c96330c04f85ad079a0e5441e84490f5e0d1c3dc874b0b620fd42ff8cc7096a4262325c3cd259511a672c8896820f097c083800501ee0dcc659826117f211a40f988a9079e1c4446b86ff0eb20f6465f84bf08960b2c8fb446988d21694083826117f2097c659864b196a00141b8862302b60f3c5198a3f068a2962234c26104be07ca083c25f0aba309c00280f704c2300c260874d0ea61d643c68d9d25960efc81085a70af2303c25f82cb180247540838c1908d22fca6cec0050c9e4b2c07b8d9d094e2fcc0d182bd180131ce07d811c984f40140024a57841640c484391c111c2483c27486e304da1cec823464b858a192c130825f000a03dc6348bf91966015c0a982830b76334a325c283000a060c7308261236e0d042c4864b04f631ca325c559047a1d4440887550e421d3480f838101ee23843258c27194a015c08c871e8c97295c84391c10c96179c33486e309d239962fd881b20e531ce6ce8c729cc302e472cc497030511e623c8660835706ac7618e49035a3b9a729c1a91c690d2e1e9834a9c4f155438d41ab9c4e06ac0d38e7e9c4f39bc0d48fba802702ec03b80129b4f2d5455f83451535367623780048a930c7438d42958bce0a52185c30b0a91348e2b683c70b2522f60a9811c8e170d4c45e4025804a1c2a671c01b1b3906e62ab81b8915300d4454464584ce191215bc497056d245e1ed8e2691cb191c6d3418d872223920bfc18d122d043e691851502fd02c608780b08437086c6714969a08225a247ad28711e931fe9a28c7e8ba315542e844258036109245ec01b10a91c2e00f870a8a2322f428846fd80361bf267bc1950d064ac245ac6f90cc2170445a46e1860e0e222d1c36d0dc218c436044b98b4612e2104c209041608344c54cf599ee33d473281a71d65160624284830b020ee25dac6250ef521160798845036d1bce0aa8be48dd71bcc37586ed16f11bce5da86f316f938e647d91749c5f41d492685c69c531ee428084b507e9389e21991a08fd70f442a887ea896f12dc14d41b9813e42ec0dc85ad19b213848734a77879629da6f0c65702b620da3f5d05900161faa53bc0590066378411c912b0e9a1274996484782b6378232ac655108d1b6e2ba8a770b4d14e601581cf051a1b6c29c4d1182860baa2ddc3cf0aaa13f224bc2c31c4e34f400280b90b7613043a78703057a03dc6888e29011638bc140827d050a38e424b8e5108c21e1c6984e51a3de36ba24bc55901ee125c3c38c3b1a9538e600480cb01e938be1308e2983e634462108e271a7a38a46788d109c5302e42dd8005200a11ac60e4e27883a0efc00280b9259616ea24bcd031a4a343c24b8d308a53476413c452587a614a429291b2869b1b8c378834c9c4b093c5a04e038aaa394a6ffc26102d90d6610e8125063205ac10e800906b2461c85380cd0549377600484750d29246e11991cb016a246a6cec19121092f6e5ed848083e307c40ff816a9abf003403b872e99bb078c87648a9879e33723efc553079601646f044ff8796482a1b2c8a91abd0d7627f8dff01a6177c27f82bd06ba0d943ef82871293471421548bb8c4e187c13447df8bbe034c1b28ddd009a034c27f85650ef60f541b2913b1fd2121c90f8623024a356237ac995148e28648bc8a7080e713fc06985df06ca006c13080730b3a157430f828704d209dc12c87df1fce3fa409081291a2600aa2bdc02b049a0aca039c0730dea177c1b2855d0036166c19584ff0d6101ce2ae836501a622ec7f38fe90fbe169c2bc857b0aee2e5c2ef921f057a0b0c143835d090e09848e280731b3922ee2ae85a70af22e5c383801b243e0ed44a481251175186e30d85a0929307ec4a443b58d4a1a7425e83b48cb31bb432c48f78aae23da6ffc36505e537ee21e924a99b300e466c823c800f001c3254d3399ae34ca29cc48709061b1436684d10a711b5636a932f087137e6094804e952b) (ReplayFast.packedGroup 6 0x302c2848505058634ac65d865702b634ec3ec84b297df0f5469e4be997d2354469e840907be0f846b98d8118224cc43e587571a763302275c5070a0a06b434784ea97d32fbc6018b570f821d5c6028be91ad92d5e1d48bf316ad30165f78bec98072fbc6018bff97fe35b2601cbef1ace2a5c5f4cbe9180310346ab4be98f7a1f1c3e087570a16141c04f83f70a462fa25ffcd67152e1f043ab854f17d12fe669d8cba97df34f420483df07c2181c3e087bd0eae1f1c9988d95182e34ec6624607952e2fcc612444f97f230b42278c45083634f46338409077e0f541ef8c51189631845f79332889f11ac62d846118aa181c22787ca8c0f2fe4616860d195e3144999841f18cd113e3ab84c1186504063038101089d2fe65fc846d18b52fe62378419188916de2db83ea97e7142c284932a97b702ac0548bda97df4d043e24beda17632ea1d4c50b0a120ea25f4c23d19750f661ea83d91acd2f9620693311aad2f6e6838bd7a67e355a5abcce504b6302a5a6c3c3152d2c8e01d8ac78aaa0e5202cc50b0a1201641e283a29583142c1f98c710f951316838916d04421be426293789213156c13a828683a309ec13e890903a129ae10b92f88b633b141e38ecc82470024091815f0b6129960048091011616c252bca57079a368252bca5707920f1c70f4a57958e3f02513c12502d9270e09289c1862605b24c0c5a120e925ee20e83e686af0d848e7835712f525f605980f4929b15ac17148e1883a177c27c86f706c21ac48c0856508821dec00b88e091ff09ec71748ef8aae438c11c48e18cea1a7c89b48df9baa394c6e1432d82f20cb245ec5ab197111e672b8c131e2500160028478915300144c04539800a14e2203c005080d228e0028ddc8167001405945e9800a17a21dac00507690d960028364912f00145ed4477800a11da439c00511dd01f6002807c90db00145ab4851800a30d20e3c005038d20ce0028be88ebb00143ae480f800a29aa3fec0051385070600281c08b7b00142de47bf800a21ca0a4c00502911e6e00288de8d430014350450f800a143a354c0050d51131600284c48ae300142b84513800a144a286c0050a1912f600284bc80d30014034478b800a3d52086c005021911d6002847486eb00141ba43eb800a0faa102c0050409080e00282028e2318b4253848d14c9073e00281bb1202070c0e746d99ef611847bf43bd91fe0ef2369c05909f91b2e8458503800a4a44281467d84224452229c005008a11d40b0812a831f114c0c745b1800a0874428455f800a05b404888de8a571b8495388fa892f0bdc1bc43e5862a0d4c0fd43dd81b603645418c7916a909c607d81a7023908c6118894c80070c742ab868f0b5e0d3c3cd879d203e1d4c138800304710dc66558ffd21710a8615083c907823832150cf9d079e383a114ce8904523ae41b88ec3083a102420c8e3d1d7606e475f422984520a846e483cd04c23b02158c01b04d209e433e82b087031b8c866437186e23b0474483811b9234ec3aa87b508362fdc75c438186e23b047448553050a38f401c825d04ae08e47568e970e9e1c0c49e87871d710dc6130841b1d723724150c3cf04534b2c74441fb8036190439389c1049e189430e88a282cf022c0b341f386de1ff208cc3dd1165042e002810b19e103de0458091032102fe1f28d12800b02fc08c81f3000a03dc11f91bb04c502fe0f98005057202fc65891bb000a07ec20d8cd283f70a84618800503e634f45fc8ef518d247e408c8cd10aca03dc11486d303f6153c20c84090ef6330c2688019070a027c2d6926722c6181c66342a1883a001205fc0bf000a07cc69e856502320dc48dd8c63184648145f7855304721d5439082a117fe471413d8380854300140f98d3d17e6027464e82c1180902fe15c8005083200142b281f318c602fc69d87550e4200cc69e84971856326436c8c8d05421ec4652828318f5125e002856503e6318c05f8d3b0eaa1c842a9803306e2125c68e8c3d0352471c66c8d01238a346a24bc005092e1024002856503e6318c62c877b00321b4c0fd84d124ce119c629449781f6154c00281f30aca1dec00c80f700ae1b4c0fd87cf0db23634268926708ce361a05fc03301ee00140f98d3d023208a41b88c9f1a42317c07d82350e9a1d5439887210d9636940d491c7023a02fc68691c51b250a863c58c2a84d72d348c7826b140d046612f852b0abe155c24b86cb054242ec3aa87310e4216c436c871102321e2e64c81b9191904662ab849701ee06a460e8d8d00ae04643e747118072031466c80111a5e323445e8c148db3102400242a18d9614ac2af82a103e6001462c8c3f0db225f461546d9892e0a845f780330aae00140a986d90e5e13a42048c37189d1b6607d80fd187a475462946cb883200122d8c1f312fa00122afc52b054200142af81f30b6231949a38409083232946cb880f1b5116c620d80048a57125c150858917f2400c07b849717f2015c1508c31000a157c0f98229268e102420c8c69190e330c8fc8385013e48d224bd1b100090a86002855f03e6318a14ec7bf144e2982100c55717c907ce0f986d9000a0f54100848707be1b2c2208cfd1ab1091e2488bd683e700141f0831303e508ee10492591a2d060e04580910055041e2ac803b04721d543a888110e421d3480f901d14ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1adc28284c903661ce439e87a310721a4c5f090d9172513261d584f509e60dcc282873e87570dcc283850509922eac1d584a714d91326283850506e61316285843b17890eae1b985050a0e14245e691af23862f642858bc526f60eac2528baa88a7406408043738a16141c2848373044210f422991af177e04f49bd90710c8e11048d086c888a71104229445f857a4d72229c373087a002497f822108be18348478109027a100427788e311e60b1436491a10222114c23ac5e9050d117e1098373087a045c276910325fe483426584750d9a41c2200c63f09890dce2858507088210f41b984ed08010dce162843d0882142c2838373080329742538b9c86e7084c0918391085610f428590dd229a0ee41b985df1b4d0ee6091844f1a8a32dc99887490f950dce2ef89748427117c21e845f081a102c15e811705860b1420081b5229a4d7423a821307724de41b9916e877328ac5e988b311c611041dc4213822e103422f82c5080206d48a682bd26ba11d42058213234e28aa23ac6bb0a16079c0f086b70a122ae45e181d316c910066fd828684270af4162935d081a117c0da840b0802045c35d850b03ce078435b847504262a945c38b5524dd11d635d850b03ce078435b8a0514c60a649374213857a0b0c22f82c50816103420081b508ea20ac9ae81230722142c1098abf168611044b782f709922e82109c2bd0586117c162840b081a10040da847510564d7409183910d76142c0f38213155e2a6c5498441068a0bdc264d17510fd11d635d850b03ce142455c8b8114b6084c5e14401858a006c28585070a12469c47d8401177d117e34f845f0a0a15c42858507178a10044a582bf075e23ec28585710a0a117c15f83ad0a0e2f141ff894b14be05cc2dc445f8a0a15c42858507178a102c1ff840112960afc09183910d3e117c3068109099211d452f85b90c7e167c93b804507cd11d68b68a2f0aba0f9c0b084748d4f142c28282f717051a7e2b884428b73142c03f45718ae20fe48d745718866102c15f845f8a0e1414240936709064dec36681f7099e2f642548a6c857f141c284850517820fe45e641d3868e49ba091c44f03a6048c204841b077e34f415f8365991e329c5608c6a857f10642368bf28247074c1df844f127235840918d670aba096467283651aae4cc43e587c50e461eec1d48d510af2169c65d880f0072250c68382bf1ad90d966b0845f06ca0a0c6b6436586ca0024275436584b233942bc8d5107520d943e044eb8aba0efc2d3865d0cb616f40b9445f9a7e10346b684eb0fd20d963ab8bec857f466c99d4123927235842278123197600e41b28d6d081a355c3e481a9035a321415f8d3e86cb32ec85d87550fce13ac1608d3e8247113c09187e50fd21ee43ab8be517da35b2091c1d307a6302c1e38d510b12048c49c8d6103a60efc2278d6d09d634fc22f891706ca1a7c353857088bf113c3ec8d6c86cb34ac285850508663f2c48b922105e2339447188b3167e0aec1658d148247074c1e98c0b078e354464180670b1224e41df844f0ac21034004836510e6048c4798cad23ba17fc2dc41238d86019c20686f91aae4cc43e587230012027c6b082831a7e3274642845f22ea357422188c51aae4cc43e587230012027c6b085070a0a06b464e87b1190a00b48ba8123110a2b12439c8730bb34c5433043658ac21a8c2ec869b06c924e649c8c0292872b046ab4939889e102c3eccd57158232ea2dcd3511a2907a63ab8bf883a7074c21d8939089e1f644b181d30b723214285850703c207a435b8505178a277c27a81d924ea0d0452f8b8326021ea4395815501e524e622081d28b733214220850b0a0a10ec55d81a70d761adc0d4850b0a0a358469f86af17961a4c41d87ab21e62e0a0e9c50b0a1214140e98ba3087a2e6a0e9c7d912c6321422781d30b7235840d48aae8b73142c28385b9087a13b45ce45b983a614144b187d9190a113c55881a71a7e1abc5db840b1aae107c9988d6d17661f2c2e68cbb0eae250a0e9d33712c6142c283850517d2074c5d58b9f127236b40c58433076216e421541d38fb2142c28381d297d31f64285850717d2074e10f81d3031630325f4c9631aa21f642da844f0a16141c2828bab173e24e46d6818b0e8e15842ae8bfe8e8f23943a349638fb2142c28385090a0a15945f48bf509aa10246078c0517562e7c5d189391b5a062c3a3854b03a60ec44b14c0589aa16d40ec83d5180a10ec5e04c058aca3012607cbe90b6a142c2838509043e074c0c58c0f07aa10fc8ca91a5177d303e2858507181b10f45ce4c05890602241b191dc97eb1f6420c8bf49803225c9b3921297eb2fa40cc844f193600dc2048d8f0f934cc43e488ac97d3113c20d840908322fa455781a917e736ac6c793310f961d5c85d8ccc955f142c2828aaf088210ec55d4be997d21064204841b0a16326c6538c8f26621f143dd8bf319120f5455784e918d6155c6494be997d20c845fa4be988320c842368c1e955f142c2828aaf087a2ac23ecc44f17d22fbc3ec8c01181a301465d4c0d8a16141c2828b9d09da2e7a602cbe917de10cc6ab8ac11807107c6b64c01889e2fa45f78c011ada32ec6b090bb0eaa1f9c27582c51a7d30065f48bef197600e45f48bef1ac2300499887cb0e461ec499d47d9889e2fa45f783db07b2) (ReplayFast.packedGroup 6 0xc440040a980621fea052c3630309018e031917480d7255c5db84e9156101662ae84bd04d100c6035846f00b2035405480a50062302c03582611976359c0d7874d0f720afa018c0a500d6035401880ef1ace15e465d8213050a203c0048d6d1a0e2b4c3a680ab0f7213ac5eb40ef814a32ec1e98d3b0157029403584631aba18340aa80310156142c28385090a0a1d343aa87b90e2e1f5c26c808509663394005846d0c9e3f2c6b08d5723d60fdc2d68d6c815702941ed8c0b07b20afc0f487ca814b02ac06a406b80b2035403580a5190a3224055c565014f0f5463140a580d603540dd80a50386029c949816117de2f6c65d8c0b0f9600cc3ab8234814f03540e181bb020203540f681bb009208840048123014e00ac08480ef1a7a104c0f040a783762fbc0dd80ef0c1a423c1d783b30885029603581cb0012035402480a50376048c5f78cbb01de103c15f84230c1a423c8d781090222355c3dc8d6d0a7200ac40685570ec20ecc0e940a581aa029405580a70f160af48a081cf084e2f6c6ae84531a29073e28585070a1214142668bbf087a2f320e5c0d523e606ec0e5810197de035402492a301df357415e8d15020203bc3ea41cb837603540e5801b039d0786266933c8377016406a80a9883a3542035c05901aa079c30681e10092423c03581bb02221434054813d08fe350c0e592a28223035402481bb0c1a423c004810900560b0c12d904d1146019c088425b801201240dd92a92546147c0e786c524ed02a606a860d211e016428580ab01520af4286847f1a3234249508d728377088410f92a280d703548d7804900d60af40dd81ed03864a8c0b082c526ba03542828123081e108c865873f1a8a35346038cb7079e0cfa035c0d5001204240248059014a00ac035846b084235ea0ddc0d50c1a423c00491af0092016412d81bb0326131c95182c3209a019c2358d7a84b70354306908f00120124101878b23e60a320f0c0d508420782109c55d0af240da0f3c0d508c211ac2108d9a80b301640f3839d0426295c12d860684270164109837306ca0f0412d421386ca0f04109425b86ca0354210840f04b50dce1d4825719f50d9602c81e71ace0f1c54b87bd01df1f1c15f405983ce016415f87c50f7603ba02cc0d5081e108402c83c104b7096c3de87c70a16141c99a852307dd096e2358d8e80b30354207850b0a0e142402c83a907820e8c1d0800b000214841ca87af0f720fc460b825b19d90d6e2a0855d1af216dc134433fa6661f0c87e42bf81aa108c2078d6d2666355a109c551169a035437f93350f5e43f42078cc483cf107406a412388420352077c3a919ca03bc54b8b571acd03be1e483c71816096c6b340d581de102c06a837281df035409180ef03c311bc10940ef81de13b407780d50246113c0f38c8f266211843dc8c95087a107c3d7860d08b6329c226914b004232846f88c8881df0354091844f0a16141c28281e101de2b1419f8bab07260d6c15f841f249214043438365034e323c6498ca686cb142c6a68c931a890afe1ad85050a0e03bc0f08ac5024603541c882bf08560a0c595435b824611bc07785070a0a048c19f8bab081603541c881e1158a0afc595850b178a0fec21989671912326c1e183bd1942186c287433f8a0e141426280ef81de107c20580d5089e079c1b242bf81aa113c0d381ad193503be0f080d5089e142c28280ef07f2103455d8bc708862e0c1df82bf067e329c0d48daa867f142c2828bcb03c22aec06a844f024600ec1c886bb158e20f43db85af0eae32e45b3835b1656069c0d684c11d210afe285850503c22aec35d86b721e60d243d18817067d03be0f0812307221aec35b8505085643742e485df0e7e0afc1bc8be1171e03bc34843798d7e43dc35f86bb0d6e14145c990670d210afe35f8505134a2b249818aa683c303540f0841f06f107860cc812303c2102c23780d5089e048c01d87c9191d07860f080090876035409183910a0e14142da842b086a10cc1fc82bf07f62eac2438089145e2f642ae84b114ae29945364379850607620f0c0d503c2102c1b9c12303ce084e2358c9a83cf11bc09141e18a0e14142858bc51782035409183910d76078427b8bcb09ea10ac0ec92750b920d0452f82251706125c59f40d587560dcc109811702460e4435d81e703c21adc28284ef0c1a423c2b880d500120de41dc842b09aa13241a0859f0d2620e441d873d0f5606cc1bd8aa68b3f079c35b8505159a27cc47c8b9289930eac22f83ab09de084c0918391077210ac06a860d211e0dcc00483790ae21414264873f089e048c01d87c91a890ee627785710756084c20f90dd01aa002430682c502460e441b9908f06f214141dc43798c1a13d40c5842b0ac20b147f4874681ab15c4277860d211e0eac1b98213022e048c1c886bb0a1607842828bcb0b3e437421582bd16ce1724161882b167e035455d81251706297c353834506f103560f086b701a9167e28283730a160eac08b86bb03ce078435b84f515761324937834108bd074e282850b0c1a1aec0f381e10d6e062c92e8abb03a62d9a2b8c3ab0426048c1c884f30bbe10aa277c21306e60eac881850509de48345b882c507731cfc1dc44ef8756084c881844f024600ec26487c90246084c2308d8889930eac27984d506e6045c35d81e703c2)) (q (ReplayFast.packedGroup 6 0x2006383867507d514e6305826106b6097c5278767017e002430d83b50a1e428429c460b817e182a3d9c2870efb1ff40b9460b84be09840b685970b360d6c2cec80f0f6514e68468539226d10fe01992dd09b102fe3be8127023e002412f826104b2293c05f843e89a73ce42308f3c817f032c05f443f801210fc12f8261149e187c25c825906b61df4093811f09a60a1c13b80bf854a02fc01544d3858a1df225ec6310cb110fe3be82c504be15743be85a507de049421f84d50c52477430584cf08820ef221fc77d0b4a10fc12c826106b60efc0a584bd04be1df42d283ef0b3a0494220855d23ba0024280840b09a512f67098f3f1f760804788443f84be0fbc092855d0b1218a41578499133e12f42f09291246e10fc39f44bd8aba18a425e84410df51df612f82488cb31964416877c8ff7477460047f9933627cc25789f88fd30d1c1a188688fcf2b4c3aa8717040247a47a147af8bca1eba3f2c0db0fb3179482590ee8da31b44964403f807e3a2a3ebc5e70f5f1ba42fd47578faa38043eb8db500761f6420f840b1c1638142aa809f0b5a1d5c1df84411646112441e87af03321a1c71447578fb2107c70587d50fae36d4700855d0b121d5c48f85790b4e203c6f28dd708de041a3ecc7d51c0211ac70347d58832102470387d51c091f5e700846b0842381a3eac41d083636d470581b91bad1f4e30685bd0b411d5e7008b230f6e1d5c6fa41c58ab207123e5c4f505e51f2651f884f14650a7e2b7829e8f8f049447447c5824a24b2354ccd70ece1aa23e1c54b10ed0f161e28c7d1bf90f161e283d11ee90d6e2ad85df1bde0d6c2cd88e286b735e430e835a8a43049410e90a70a411f06329856b19f11ef606d85e5089d1eee2078438819b0334064892e8f2f04443cb47ab82f202023cdc5e70ff11e4e26a91108f171bc406c86a70e851d8e06c820b21e60d243a4c7a90d6e1cac8b2474791c213e48c085df129224923a2d05310e20a4a046c55b011a05840af88fb0a1a11d23a0cb7d06922ad239ccc43098246a47664169824a05a233fc8491596122c561467b8cf619fc4c0472f82f219a40e74723812e0d8c221469d8d3a2aa2340c86710c1116e2bc8d7886ab0d54393928b049e1a0449443778cd20dda086c10d08b507a63b38a4f03d11c363fa915b05251c1609288628dbb13d495582c68d9304941c646c581a6079a0fec12503f9079e1af8125039224340f346a38bce1dcc40f90690d462db20c8c353054e1b8495383c300920644604852c8d7325ec22142e380461d8a0a8c15105c5181e74a8e8304523a14746831d1c4d15ee30788a88967002425990b70e2514f6219842a89d729b417b8b4686af0d5c47641e78626079a0b3c145148504e609c8166800b18f40024025802e00920c6c18d0c0d0ce63408338884f1bc4275433f80820cfa186c30d084d01f6515807c846708cc2bd426784ce14f2238c0091c710ed62ae83b4820b006c082433780360cda232c4711dca3b342328ee088e33f242388fde8c931ae497143578c920d5a040d0f30692452404046c1a3c243ca35fc15507ed101e02684068d7711bc1fb46b781b2085c37893011bd61e842c490530f26098a353c5e70e4a1cac829882311260a52352c21f09f6420a351c265113d1a7e1bd90d709d51a7656782fd14111a6e1bd90d711351a5e5a98a3305ee2c8219cc275067100d601a8c771bb600bc727406382be018a349c60d11611a46348818d0c0e46ec7f24691831a181c1f08fe4874300241d084428c0f255472780371d1516e65398c910c5916de320869688b7140c22d410da4d204322dac6e726b222422d1c1b91e25167e12b8f408ae722dc47a4571a49a24522a0c08b0f350d8e03383628a73110c1fe8438874303941d045238bce03647f8910d052514860b6801b11d2010c414450b8cae497a21ac69b086914260f781ff1fd2101a283c21b11d62a9a008c1a7193a0044397450581de1f4a0e2c5571f1d06f60de81c5040513de20483e689df0104623403f807e00f48f644eb8dda1b9c5f144c9807a481c04244c7807a4802262c15b11f90fbe04a876685f70bec1f744b392a2133224bc705090111fe4e7898b095e27421b6c36d06d20dac58f4453890a12040a28df0889f0864422444d8aae33621fbc44d07ee106475743f787ee3adc20f844c87ef0fdc71d842108990fde2e483f704c2371c8028e86889b3acc226844f1c763a1c759841b1d6e06e42048eb0889f3acc20e844d88d63aba21ac6a30409109e00485310a7638921fbceb507ee3abc3258e8687ef3adc20484191d623acc0dc8e8687e3196c2de8058806b00ec01a80411b650bee51082fd05f50fbe51d8b5a87b31a7435282048787093468843b990ea283c56a43b3918241d21d7d10d10810eae0f688a0875328ac8ba43a38ab60a1a1d0c40908710e4e9b3860d24c50c5e18b8e2f02e50de61bc83cf079a38da1bccfcf07a638821b9cd5b0ae50d964418e79079237021b1c061087107ae0f583cf07923b1219fc033259d0afe066804e83e710d46d841eb9b960f046e641e984421b720f3ca65252d00c601881f283c300c42d141d380622d120e7c0311fd5072e018913c838700c48d541bb806247320c2c031227d048e0188744822300c40f5410180621c32077c0310e81035601886c08157) (ReplayFast.packedGroup 6 0xefc13080290426096412f8757038a3cd47c2803305db258411c41eb8fce3d1a039c3e900fe006c01482130aba1fec30f81eb07d601cc1f4810506b601fc2ae85ef21460a1a0f5c3eb04be00a412c83e922f607ac08283df06b601fc05f8589235e35940da837505d90fae12f855d005209641f4917b03d604141ef835b00fe02fc2c483eb235e47740da837509e60bb21f5c10507be0d6c12f855d005209641f4917b00fe006c10980bf0b12225c24181ff086e120400d87fb227613542208375249e490c417833880e70fa403981eb06b601fc00d8029042602fc2ae804904fa103c951849687d3041405f80290bed0bb608283df04be3bf42358f0480e701cc082807f003600a4109855d017e1fec2fb41eb80fe097c17682c704be01fc014855d248a04141ef835b0036084c12c8241255618d44d090dd036a17140f542ed84be01fc014855d248a04141ef91e3152a13cc9554105820a00a41ad855d0b4e15dc810807f042602fc2cb8a69036a498a150c7c914b1041601480bf14e501fe01482a104be00a412c82ed22f60f7c1ad8105017e1624087837500fe10ec19c8b8f169612f45ef4339821e0ce41f48c6d117d0fa619c88bf24761af432c8bc886732e0c5238b91165a2d3c3d7881d093501fe2c480bf005204141a0807f222611fc19c843b189a0faa03fc0bf005204149218589017e00a4082835b07be097c12c82ed22f60dd4087807f08fe248445f86bd0cb210ec4f1407f8502145c26a825f017e1624014810506b60f7c12c82ed22f60dd4087843b08560fa43f283eb117e1af432c807f14c10fae52084af17090dd62c887db130e1bbc21d829d189a036c46484d521a21f6219cca49172a12bc5c742ed820a00a405f8d588543143c2cb410586c2110408241eb805202fc2ae84b90c1a225c6ac41dd82221dd414a41cda3ba18a43048484820b00a42cb40598cee3522014c00900b20414130835b06ea226412f85d70052166c0b985a919d1041601480590b36096413085a506b6196c32e80bf04be157469e800903ba188c30e82c5057a05cc143833905da16f402481eb039a04120f5ca2b09324a8c63f86d907760a84929402980520774162835b050e108401480bf06b60b140ee828700920af42ae859b0b4a34f432e865b001205cc2de861d0c460164130825f020b041484c92a30cf643c2082d1f30092041400489111206034c51581eb07760a8426241eb894e0b6a014c65d0cb6166c00481730b7a16a40ee805904b209842d2835b04be157401481eb260a07bc3ca83eb050e1b4420e824087d7097c02c919d24b209841ad83751132175c2be875110221d54390874d0f72155c1a082810d2222242ea86e302ae0fac45691c71d450fae27480a112ba0fd476c41eb86b616941ba825f0bae188c2cd865d083224d4210828706a613b428e843d021a1cb43ae815703d64b2c0ad8dca80530164130835b0b4a0dd444c825f0bae15f43a687b90cba196c2cd800902e616f43118443085a0b741f5867b0052108428083b586be0a1a014c029077a055c76c912d1d490dd612f83b483bb00242cd877c80b3002402c85150b3616941ad865b017e157422181dd06ea29e44cb8a1b0dca036452484cf22261f741a080b90f65133e2ae865b0b3607742718a7886eb01641ba80bf0b4a362a1bac5a500b209841ad80bf04be16241ba849f14290dd637785e701b206dc35388190e86414c05c906904ca0a1c1a08de9093e28fa0eec62106e9016605f853900b20d04130825f14e2291c4ca86b71431016614089350b36196c32e80bf04be15742c4843d0012016498281ed0a86077433d87130fa6133a0eec34103ba29245268a01148a2904371866709c2179473241dd847600240ee454380120d6c32d865d0c3623842de842a83bb0d040b985bd03ba15e4373837b0f4e207c6f5900d0bca285a0eeca791bd6287a02cc935087a0d042d280bf0b12135416286af08321474276869100b2178411d854303ba167453c92311419167637385b506f629bc4c98cff14b907765248a4d148a403440d918480b3002432e859b00b216a412f83eb0cc60d0413085a506b6193c05f823b021a1cb49a7854303ba485c48f8b2f11de155c371907326b21a122a1ca5914a216d451f45398a7224d432e865b0b36006c0b985bd0ffa188c13085a506b602fc143931108424c140f68543224e0a622a1c0b9003602fc2ae81ed0a3a1c4c46882a1087a0344065934f0a8624422bcca79149207b410f851d1412328c38984e90b6a29ba2bac0d9048629ac3a287a08a73006c2cd835b0a7205cc3fe86988a7302fc5038a7104be265429c862314e914e652387631431113e2f380d9089d10de2f68ce687e318ac38843b58d7e1d5a05fc25f1bfe098405f83b5057a049429c827d1a7a002412f859b06b615e421b83eb0cf646bc8e1828107761aa4028842104421574004865b06ea19741f8814b077a2fc43ff85bb200a3caa21bc579017e14e41da84370ae915e62bc83b5017e14e400482dd0ae915e61da80bf0a72166c12f8009149e19741f884390aeb110c2109378876b02fc2ae85390012097c383857504c2165c52783b52142110c20786da8a73157405f85390af20d6c12f85a704c216740b6453984be37fc05f860b0a72188c5cb4539817e182c40082bd0a71))) (q (q (ReplayFast.packedGroup 6 0x86410884b916f24bfc51f421d89ae2eac26e8bb6826b00a445940a18a7229545bd85a7026a028449a813516f608745dd853914aa2acc61084e90102165c0bc84ed16be43742048bea8a7304d405092ff26f208745dd84ed0b2d087631180a0826b2ecc09a84a314a904d6050821d16f502865dc85bb0b7a17145598b7b041a2ee405080a515f614e405c87471776308427490f30b6a1e8c5d6881710de168a050c5c515662dec1068bb90dda173c08b813509f213b45dd8c2101422eb209ac5cf0b8a2acc2ce81351776308427482c51f0104d611081348b9f2ee42ce866b091e2e922e2cbb90b764bfc2dec4a1176516ee9328a548b4f0d7c559836106a62eec3d58b5e8b47145c5af459d8626295418a84a9177116661a282288b2f2eb455984e10d0e27641058c210b6a2dea197c4e924d9077e2cb855b147a17242f390fb25f627344c681df065e1dac96f89bd151e07ec31189c5068a27722cbc55b0de21b8c3748b7f0c462df22bcc02904c50a861508a028aef1594922455d859232aa1efc3df08363c521efc3df0aba08a21efc3df1a79157620c846d1e210f7e20c83211bb21074726802f07be06cc2a783d51e1a378477d82c31e2211b411441b383663e8c08383f588de08a20d9c1b308363ef20d9c41d08323ee473684090b463ec2083c1b31e260fd4083841b1f46105670a92ca87eb06cc1fa841d1f450fd61c88e15082906ce1fa810707ea0c840d98fa287eb0c847d1842107e915660aa8228882b4b2c78941b383660fd62358fb883673c4c2ac8e6d047a1d343dc81b3082a3ec46378461096a46bc7da41b384fe3d3a083ce6d022e3c4c7de81b3020e3d3c05a84091f464b2c70a886b0036102c03380f526fd041e08b810708123e8a0d9d0bb0ea220443aa87210e9a1ee42ab80391f6206e404f85ad241222b41f990330baa0fd4105817b0bca06cc39d900c8a8b0024021827d10a9150e27691688a8302441108540843b087455985430c4630822a1cbb32226139c3118bba843b2ecc092821d1872122c5d2453993b2066494280a5215a0d0c610835716bd14ae10685448a2f19a43444163842e03640b1450f857a189c17744f7805e153c6f044bd89422bf2242c34105b61c9c0e2c24d020b002429540a5897a0714052835d1171029628784bd11ae204c0e2821705ea041405286eb0efe444c28c83430fe2121459c80f709ee1e2c288c0b90d45029605284f9097904161b084bc814b12f41b081c511ae12f405288b90a1e0414470918117d60d0c2424105838a235c25e80a51172143c409821705ea1bac3bf91130a320d0c3f6848520a62ce407b84f70bce0412287c4bd038a235c26a850f014a22e2287c50f09ca1dfa287c4bd038a137c1b085df036a143a25ec4bd1a8d143e59a82f9175d12f640981c509ee036425e88b921e61ea43958349042e0bd407980750d6e2ce227bc8c715f912f60e288d701a612f2267c6e7042e0dec3d487d10e56179486d82451082336c91880bd0b9a20da0e2caeb16f6235c36285e716fa1ba45938631121e244c46b88131b4612e455184cf16a60d4c0e28d470a1e2ddc27b877f0e52447a287c66702f6131227bccf7032a1a0c276843d04ca134443c8b72899f368c4098b2716fa18c437485e709722a8c0bc84c50cd22dfc1b085df1026179c5be86e9164e18c46d184b9154605e4262867116ee06d4250877e898b036405581cf0eee0b443fa41c596fa0bd407b84a116f245bc5c540f7801203dc0e2908c897b0bd497f87c703fa1e4c3bf428d8012124c8ed828d0a2112e61058217154512be2b6856f1e850e3e1c7929b07a23efa201c4c1046a310c01c8e7287fb078c85c43e3947a098a103cd3d058d058e3a49300811b34f4037821d057a15940b0816303da081c20c93790c9e188c162843b07aa0f7c20e8409119641d4259833b077a052c1d18907199609944cf84990e7e0f7442590bd12da00bc3f692372716122c829854f052620dc5809295161d01be18c84b9071a12e4026806f011a0254004904d0d2a13dc1fe90b904c5023625c806f009a00242cc83e30d2a100c0b9406f8972169402684b9001210ec16284af02e60234004816f0d2a01bc4bd827719bd12be25c86c9058a1874311843b20ea0efc257841926f2193c2b390b724c20ef41f0876706760f5420e8ccb120e267c24c873f07ba25b4425938b246e00bc31c854f1e46378478244b99a7a126a257c2bd05720c840b6449ba37605b224bc179022112165a98b6105f22c820e0c6a10382140215ad17b056a45fa241c6d7016d12064b98970872718fc1c9447f985212047fe84830c8e07dc0344437805217021f5c05321f10fa60aa8c7285df0bbc44685cf2276484a1bac6e310d10ce6280840b12c90bb649d877a842743ac44841eb883e3e2a0e2c2ad0cf24acc0c141058cf20d840148263047e0a4413292e8817f2174015804704c501fe1fd843880e716b47014029805209641098261020a0efc1ad83df00e60fa4239807f259602fc7108e191bc625842be40bf806607aa03fc55d005201fc00d83e904261fec039810507be0d6c05f826104b2097c2c48757038a0dd4019861f22f611cc1df86bb08d60ce423090991e6e0bb47c84339836a493c921882f08760ce20f5c15b087e07aa1bac3e908e601cc08283df06b6) (ReplayFast.packedGroup 6 0x17ac1d787f480b70e1c7bd827b1e9a16bc77e8039044e349c12b823d1e6a342c3a6856f0e961c7c301805b00ba1e5a04fc1f3099a3bf454681eb1f1e026c0848e630536102c22e8f7b034a095c2668e631f0e027c0f58f8f0b5a0e1477e8a8d1f1a089c79a856f047a439c25d86370e9a1b8c37f87b90e960fcc6a785ff01b6210468284b52132450c225445d899a07cc0f58f8f01360a6c2058f870b5a135408b8efd151a0424731834104f63d3412b8f35047a40743a6901f20fa421c0bc828907ad0a6e77e8a8d03d63e3c0848e631f1606b47bd827b1e9a16bc27490e6821309f41408f4d1ef6103c2108f871f16131c34783f7096e152438d829b1f123d8418d84b50212474c30c825722f6117204dc4cd0136398c21082811ef609f47a681eb1f1e3bf47c580031ec2103c7bd8f8f1f163bf47c384c7057a0fda04dc4cd09a23e2c277827b1ef613340f58f8f0d1e3bf401c8a8d1f1a08f406187550ea61d44390879d1022031438e809b0bea43541a844ef9dfa00e40f58f8f237e3d32268cefd03d63e3c205844d1f0d07ae77e8f8d050a09fc7318f4d007202741418f7b1ad21d5439080c5050a398c0d681ea8897112c7c444838b42120a266c32103e707cc3ea8e00806f06a401b91c683e7375c0f9864b1c1112e6140841488cb0664224445b87e6386a1f1c5ed0b8d0f7642b8172871f166c31e866086ab182409c433f8b4a0c6421a433781b205e40ba870c85e7005400f8a2b0442134a05fc6f1067d006600c80be826f04dc5b542e3946e122c2518a3485631ca428c413983e204e2157c353055d0aae1a38516843b0c3c1aa41fb947a0a1a0c8c307032107e610b84b883e7097c3ab41dd80320b8a057c0af03e501ee59d8000802701ec009414587ba267a09cc1390abd039601182b080e30c3c0fd403586de0b4c16a81dc800300a42ad8001006a01c40a3814503fe0f8c12985850afe21da038c55b006a01c499084870c86165a038c0e5000207e42c28071147a165c155853483f3039422d800107c5039600080290c3a0f8c2c28596806b00a42ad8a3d000200d451383f0806b00d42ad84430836107c51e800104c643b42ee828304fe177c0fc83bd071e087419b906d02fe039201ac55b00020a1420d8035083e28f413190ed0bba176c14185df03f24914179864f02e64bdc1de8567071e119210ec21d0a020b6c5f54337824e18b2067c0cf1bf1086e475821a83f3107c51e827f0ab60a0c2ed85dd00024874014826321da103419b81f90d26132a0fcc1f90d9e21da19bc4d1099a185438089588437086c277850682df088424b816e80030a0c12b827f083e24f40008a3d058e0a3631a824080030a3451e8283011600a404885210bbe09fc2e482bd066e000416d849f0e7d0a3651e8029051a0a0c163860f04ae19341f8428d84ae00a42ed8a3d22ea019c146857102e50a368ba80670bba176c02285df0df60a32326c5970b0e110a323c9cf137e0bdc4ca463b906a07943ee462f835a4192072c0e50c5d18e61ef8f0a8aeb18fc2414541873233aa157c2af10ae09a2232cf2719f2119221ac16d011a0f9a03fc269086a01fa077c36f01b203ba277c21713490cfe2f38574807f13bc19f803e801300242a0433980120ce205fc009017d060e00481828c5f00243e142e380120b8a315c0091175064600481908ae700242b945b9801216e21d9c00907650c5e00483168c530024617462180121c1230dc0091801157e004855e8c1700244804609801223ea244c009091117be0048c408bc300245fe45cf8012230a2e2c009110916f60048bfa8b77002431745b1801227fa2d3c00910d9039600480e48b47002441945a1801228ba228c00908a1167e0048b408b3b002445b4173801205ca16ec00905b9165e004878281eb002407a4551801216822a6c0092569152e00487368a73002431d44d380121a5224bc0090cdd120e004927688fb00242a644358012152a195c00906550b8600482e0854b00241524269801209a21e0c34126c20b6a123c715048e29ea1cac36b092d068e6ac844114d1064e022807c812f1e046fd40418b620f041e68ed4805714ec1dd807e8037002431d931500fd000600d8257032601140d98321005628f400083bf10d60f3443d80671e72195c04b8285057a052c20181a31ec5000636c85530cae010479c90e5257e200c00087590c9a0b2c15e8f628083010495f84d283270c84592402b9f4a11847db401b83660c84161839500363e947c18041079a195c95f859e803715848d7914102120b0c02281b30642006c12b82bd0a720efc435806708fa320c142809704fe00ac0c9843512fa058424191dd083e4c1229cc55306424b2c7bd8f391ec6195c87282cb257e200c0008d6e872b0b0c0d983211df63c2c2a883cd04ae3bb415e87871dee200c40482cb0eb21ed432680010729105620a8e0d0a72106c70b4539882a38342048e110a7236dc2cb8e13037237622cbc4150832383220acdd9072200a420a45398842384c20e846b1c1913f632b8d22879716241c88e15259637642c483911c2a052c965854f09fa015c776858902960e4470a92cb00762c8c3db871923d23bec2a784fd00a21e3c78686570b0a094c1648302878b0f147b88f6b079637da278c21f031613c41af8d6289af3c1c9658f8c8973)) (q (ReplayFast.packedGroup 6 0x6d212dc4f903690846955882b0a2632f422a41d382f6074a0dac3610bbe06d447082111bf609f421542118dee0d842ef86b10cea18ac1b086230a621bdc28f81ef243e442c2ef86b10cea460421e84410b76249406580b90566103c2ef836111c21a1c108825a856708ec052829d0fb627f417d8987077217940bc80db01e2074c3928ff90e56414c3d388230fea35f48c582d11661096e37b910b06c2177c35886732276460447086230346240c0a0825b058d08460148f2d05720b0c12a825d007e0844235846d1d9e3a8418f8e8a84233cb41088e1d1d963f347a28f1d07a61bca108c46f1dca192c30341e18fb6179c4c380d906de0784392872b20a6208c14a85fb01520b4c3298b3083c3261c10880d902b603ca0e5c4410b2100d62f380d906de00d4262417793fa08ec3ed85e7130e03641b782f50ec6292c511888f11160acc31881e102ee072c7fc87730b9603c407980bd066d0ace3ed85e7130e0dbc5258a230c621312149c4410455092e4348881257908ae62b80a50fb60ee42f3898701b20bd411d89fd2302092c149826519ee08ac05c82b302f628a45c68bdd069243e2125c23b0bce03643ba90530e56206433e80f3231601d450586b7149508ae4c389fd065602ec05e9181047602941a9831b0fb60ee42f380d906de41b414385c90b2e10f42b3829d06aa208c40c872b0fa2414c420910722660a4c14a8079070616cc835822b066e1d943868101201604cc12543558fb6179c2fc8b6d06e90cae8c089fd0476029418d87db0772179c4c380d901e21c9421e90530f9a0a74149913304ca41ac67b87690566401c0bd8c6e8567179c06c836f030a03c4392872b20a6208c14a918b05a22d2459888f116a10ac603a805d0722098426b40f580ea0174230846b0352156c1df8095011e03d49658f0881eb01d402e839101ea2cdc96592a91e0503d603a805d0aaa4b2c022807500ba3c0c72580f52546026423241fd8cae1ef2041c2950fea020a059c319016506060b6812709a502ce11086f902460e3c059916f0d5201bc098c02914ad02ce11081d501660d52096c401027a17f2059c61d004601d437c838f0622048c17482b3025a0d0416381730166176c13b8261062d04b6110831105d20db49bc84d525fe04c44e98af3155a2d7406c820b02f204b4079413185d24de426a86f925fe04c44dc89f71352272c2f3910f21b248c42e487a90b121e7c3e8862520ea22cc330924d0a7227ac13b839f104e171c4f2840513d904c69bc84d504424bfc10b813116362b445b780d90fc205e4096c3d70e4a045c080812d02d504c637892fd02c610f45844123814227740b48bb70246296497f822116fe1bc4098818112320ac40c181fd05d30ecc95942b1824629640b48bb7044204c40c08b7f03aa028437889dd25fe4de40b68a4f0c12108420592a503fb2bfc16d816283ab005400f808b09a506060b48bb7024629645bf81810262028437892ff13ba029457f848502c506065bf89dd014205a45db8181247610f45d041818b122dfc4ee80a107161e84829818100ea04c44ee80a103aa098a0c0cb7f13ba02841c587a90e561f8457f413182460c4c52c412382460ac40a5892307ca2aaa091c2b1029602845b18123156e2dfc4918aab1afa1e8482981fd09222ea2091cb6302d22edc15882f50296248c09a8ba902622dfc1b589dd042202841af84f115fe2ec406c818102463fe417442b185620c542548bbc856327740508b7f07161ea43d3872b05622bfc174c51122410ac64ee80a116fe0e2c3d090530f5208441af8353156e2d8c57f80d9052a0e5411f812f02622cf48bd8ba884330c1c8bd41fd93ba0284187917b03ab08fc98b8afe82d336144ee80a102d201d40ea80ff15fd075628a806b03aa135406981fc83ab0c541744169843213541588957024a05a414081d48563086426a85150f8a01aa10cc21905ea34a210cca2701421bbc4ee8219128a25045bf911306820b6c1588afe85d312845de42e18142275c8348af88407080c174857a8537015c1a5423d805e37820f5c32b0b8e09a20d7c2e105d505f60be812a807b00f4234416782ce19b208ed2610779042608e81091fad06a635d805c834b29048838a128343088c0c9411d87a60f1c7114109879238ca07ec3e714ae028207dc1170d76055402e409fa28246bc951845109ea0eb48b4857480773c2401d88530a4e174204ec1a70e621c84548811c81370c4c014814b036608a41638f110c1e06bc3a687b901360c8488d8579082a012c3ef8e6b1f5216147a9875b085a4d2c2d492111f5d026e2378fa080bf086c513810e807700ec473405d80b609840f9405b899a07cc0f58f8f1dfa2a3404d81091cc600e404f83f7034e06a40d08f7b04f63d3402d8f6101f642ec3a687550ea21ee43908811013a3e1c90483f3206601743e7805f1a0902762058f8a80b713340f98efd151a07ac7c7809b0212398c04f83f70352016c7c48f8b22ba133477e81f3151a07ac7c7809b0212398c02d8f89013e0fdc0d38f7b04f63d342d78ccf20fa0c6c85d875110221d54390874d0f721d648e982c9034200e47c3920907e640cc02e84bf1a09016e26681f31dfa2a340f58f8f01360424731809f07ee069c0cd81a11f1a03f402d405d813a1d343aa901f0f721c8484383f30182) (ReplayFast.packedGroup 6 0x110458b8a85069243cc27488f9036619243d481e5087617cc3e884311609020604084411431020622083150026188c58b8081022e046c07d8a8505ee054c56c8071027e10041858257068a1052040c08109222c2a040c0130c462c5c18a808105ee2b64038882b08020af42cc40818c7e169430e831520ea03d41fb8263057a184c1f3808924c607dc8144077888226cc03b86c90946028a03bc4411366188c22589b8802701bc37883410c46004c4dc835f06a60b144ce8401071a05e433489310145004e1af8441025a188c0a6806f0de20d0498087a90fa21cf410b8a8509d2004c56c80771432046c1368353080101de320830f1b32169404a838d061a04ec19f8bef20f6210c1ce8cdb1609004e0968623029a0d041df864f00260b141c64013950a236446d806f0de24c043d3881f0f521cf43d287850e66085c50c811b065e020417b812f02ba02ec05e817500ee004c0a88709101648c43af82ce829b04b42208b16825b0d04096904309c613942518623143e1b24545412d8a8e188c4dc406f80de2c6c12d8b13022312841f2406f80de286c08884a3162504460378a1b094e1104050406f80de04443648a870882070a088c06f012a1a1c1f68b1916260c4c8b7848f161901be050811101421b9c34389b5042e0c640a68a870692083437c822126f20e3c03781d509aa08b4200866912321874312812d04d20eec2d49119165218dc01488a6845b08840c0c31912320ba40c18180841b1a1c0a68a8703874414589414d86b24bfc1a38b128223129458c40df88021b9c29587a7103e1ea43e8884f045a1e843348cb9068a10f40888865135e26c42f2814d1a5a070c2c5858d0b96180429784571ffe43bc06f826e82231004373852b0f4e207c3d487d10f420d1410685e525fa091486d8cdb029a070c46a856d0221083621e8af506ee08342538a16841b0834228437788021b9c29587a3102e0dda222c43d088a2a0a088c5cd0cd2213c0888cb888a34de4276839f1605111621e8af525fe285c2588935160d0d1e200834715e6111454586c5088f128c50f444593720d0c88e4347880211141a39101150d0d1e200866908a2111c53f834709ce447c4b587ee888f138c2234451935a112e882899c888b111406984a303ce028a222c40109c61114223c3452085111606981e70873128c50943ed89420fb2202c43d15e910062028ae709422b8c2008a7d25fe2844258844115bd10064d58ae508722ba456e8349080a2b9c250840115c510e62028ae704b612845714405880a2b8c3118ae9087228443628a7d220a2b7221cc40509462b8a202c25b15d2101449a8a7c885f087c27d930f0df9101656e8ae513560d24200c44115be4bf421e8ae087db0eb458e43e58c460eba1dcc017003e09cc67143af81c20ebc58c86ef15e20d74544873509ca0bd4821834106862b9c33c80f72566127c25e83d7022e182431d80b912120ee21ebc679256603dc2a082c7213e189c2bc82ad055e0f461288932879309dc0658924877315e4128862a875f12844db43ad875a1b1407043ad875a128454443ada20a128457843a7868a4bf20eec1dd02550e7e1a484e90b6907860ad86be82ef07840bb4387888610e452783f0870b18240b643838002275c050833d16f202fc57c40e7a4f2109c0738b9086ef2c1c54182ab15c10dd6147912f052203642f389e086db3cb426b92cb14ee3e12074c43b01d101fe03f844286d710847e640978856025c1434355865a270219bcfad1f4e39a40dc8fa8865b0efc69e432b882a0f4c0d94325934e1cd44f8432393ea269c4f88c1b20c9050e000814e827f04fc0a1862903910b568f282c6829b179480640f981d604040a680f907d90b4620c83e6859f05442fc854f23be25342c941518d7a178c0a842cda486493c8bc80e084271bec3df41d784b6238a0c3cdcf07a23b6a0a7c53d0885038e21e8b068147028c4c9818703ae1be40718445088e264421e863f08a633f2071c1d704b6266c4c5814f01c6028c4c9898302f61b0482b41d783ae26520c3c999030e266c12d84a11329061e0a7898313160d240518993047616d4071c0a31326053c4c184db09c2265412d899a8147265c0c3899b0dc626142f384b5029e260c42d885f03ae26544c5823b069243cc8878deb0f521e842e685cb0fa2414c3c8843d131e038c897913304ca028c67b842f131219940e186010659075e0c3899b029e260c882898a830f096c4ca8623094226620a7c14f06ba266a0a7c2cd06be034c4c5825b043e13ec352914d1336075c98789891326053c0c384dd126a0ddc2e78986829f0b3c4c4814f13162644069821313260d7c8a6421389ba084c41342cf98ae0b360a7898b0d6626520a7c9970dc6053c0008995021e138c06982cd131e14643f69053076a09948978984859b053c4ca843b1b15053e4c5834518ae2622054c0db0bca1bc410b83690f521e843d3872b0fa2207c420843120f201dc2b685cd0b9644a42c98665100602a437f8633074d0446300883e81df00a483a4031a0ca1fb482987f30fee179c86190c10dde33cc07f90690fea00bc89a8323064a03bc0188035029e194c181878923ad02ae334817906d602ac16a82cf02224a3a055c66906d602ac1688799059a4622169c0f503e50b46105872e8567075430441b58d56)))) (q (q (q (ReplayFast.packedGroup 6 0x1611086f9062218941d5891901de493416a80050849010e021825700ee0b1c05e80d184fa108414640bd8036096c163860f11e6484c8ed8075226e1b8414981a8808702f4211827d008502f6130801b00ee0b1c21e91db1b6202f4459922119e21be436582570c1e025c2b88596817b147406f85c10af5010e00d8cf100ee095c8ed8287008616dc06f82d480ef006c03b828304f619ac1408091017610ac0578009004a4bdc12040bb8442102c24b816a80ef0d4c1a08257000e01dc00d8c4904b601d40d18219016706a404dc7db04960bec4c386e30cd2058c0bb40778036312421e91db1b6233c41a9826111660aec4108077013502a625786ac8137006c13088b319e21874845824080ef13b428e8197029101be2ce847c808300040a1842b122a0fec0b9401ba376006a00ec53f09561cfa00dc25700ee006c03782c7003a108406581830226090200ec08b0122052c13087390eaa110c0008075031a079c14381f1003a026c0d480a510d6010404e889c8137022c0829199238a1b5200ec2c700020a1c1d582610e721d444088f2d123a320c0a1894f18ba0074343862707b217542d485a6803b0004143860f003a238c366833502821eb2037c01b00ee052c13080011e5a001c12b807506820a041af83610576063410d80e7215606a405284a500dd022664181430f5a18440c781c0803701dc0458091000e095c3118d9100360b1c29083ab01de007405c8421081e15142e283bd0136267c24c8cf30e7d00760008287003a253c19c842a8037098422182dd0c460004312864f00ee052c796800704ae01d41a0828104f60d4c1af818d043607c4077801b119a08140b986df122a050c26a81a90d0a0dec88987a90f461cac40b87e1139227cc07d89ee80ef29cc130844304ae0b7404480770086103c3914077858e110c16e80010c4a0a1c009833300ee0aba009d1db19e2256c13c91c5061645ec1b180128113098412b844305ba03bc000827b119a05cc03bc58707e101be03a868506f61ea43f9872b0fc20c8a015c0471769004e0ff802a800f004c003806f08822baa037c013000e1294253848d15e2284c5768221063210f408c4013802601bc08883ec80df001c037862315e501be009806f0d0e0d4c1a3406f8112034c003801300ee02244d680b90dca29fc054806f142502a603b8013075a0224343834704fa001c5cc91c3015102260098089000e10e2054c48b15d902260098077075a1a1c0008319068e0a1c1398089058e0ab40c1934c81130eb43438347023e060c040c31907661d9c04040778026001c0888af280df139408d863a80272bbc003c0a90026022406b84a100de038c03b80e1000e2a841ab8ad913660be41c584a515f21ea439e87a106260d8407b81f307722a1410b88d911b602cc1b483d7022e182402880bb08be2c4205dc17b09be06c405d80bd01d614dc0998100800f02a4009808901ae1284071807706c2038454289b3042e0c4c037869b0f521e8439e8791000e2c4426f88af022e0b1c14b802903b606cc200858f07ae2be2003c0130152022406b84a100de038454280e300ee0d841898001025a10042798059000e44ec17c862715b204ec23e86450a1e00b406885a9035623bc4bf40079df63e0c2be85570ea2204400388bd0ba904b605480130112035c25089b3042e1a6c3d2878501c601dc1b08313000202cc1ab80f726ba2b6420a829705f20b7c77d8f83094a0802071c0a90026022406b84a101c22a144d98217062643cc1a487a3102e038c1cf84e905562c44200886f06a62b6417c8f8081c702a4009808901ae128403780e1150a43cc3d087a3102e0d2418984d501f610041a990530f4a1e1434380b30a0221bc9ae8cf715b20a5c13282f9094a0b7c17082d3087e3bea070c6c501af02a4059801301c22862054c0d704b602cc0098a1d163a4bfc54483490151035e22080d7016601bc252848f142a26bc0fc8af706260e2c8b787a900ea1cac420840481af02cc00982f5094a123c50a80a515ee07a412b82188167004c05984a9011102ce00984a9094e110457e40a984b6004c03789b715122c7426780e281132c541d783ec80ef0fb458b40138026127c03b401380ee004c0448a81220a188c0b44089802601dc311812309c6004c03b8623068e0d6450a882f05ee087456b407781660664037808900ee004c327812d15f2234c46a92ff18ae10f450a8401088a4c1c06b80a907021e9a096c12d029a129c50c414d8d8a02ca096c0b3011201dc03792ff094e10f462b8a17074e1002059c0b3150a1894044806f00ee43cc3d1881700262be41a492fd160a085c274839f094e03ec5888a1908020fe40c08353032a07bc9ad88e5055d03ee3349072816702cc06fc3150df20e3c30e862504d2165c1a982af04ea0a1c0f68421260902ce037808900ee004c2008345087a037c54192fd1501022603b801300de26cc49a899d0112028c110818101bd022600984a7135d01de0098623162e048c05984a7143d004e00986230b4a01dc1a3808901f64414271882f05ea41d425189fb05d24ab48c180d3057a0ab449b81d90a82350416840fb8112188c22380768113004c3118077068e169418c838d07de41d4040c2bd067501de0378077042e004c31185a50de2020418c8095071a1b2421a8117073a) (ReplayFast.packedGroup 6 0xe418a8a3d018a026489b85a912ee484a08bc01f000a0d3c343868f153a233a061c419000a0b040088c430ea220442a984151b7e1a3c3b084091b7900461608029147a007c01980c3036608d43aa873100223de4740811105863ba2008c419058600a416080c3036600cc11a85570eaa045c390801101ad045e73e82c308da391a088c15504e1030e20c8111058228f41618d3b0eaa1c5c39885530066007c0d58117081233640618edd1abe0d2a08bce5f07d23922088c2c30832044416082551a761d5439087170aa6045c09f801182aa004209fc029000a0cac01184d908da3cfa08bcd3b0eaa1c5c1e9815508da136472e411188320b0420482291a761d343ac803304aa045c08891df1d3a06e474d4111806608a408b855305ea29dc69d875110221d4c3ce874d0f7209540fd82651afe0fcc74d8ed907a61c7434781ad022220c208bce4324023912088d17906a1035e0148ee50812035a06eccab07ce0292060c3d519b902c66e188df238e37ca00fc2b9003d00b606c80dd0181008e2ac841480430ab4118401f803e106c15e8023003e1334014800504c60aec0b681e10aca008401680b1083a0a1a058c0070146036411f829704ca02c414781170ee2414c29d82510f0a1e84088833510ba1b7c1218a4b05be288a016c01f00520014131802d0096032c075402d803e1594143802d2489008600f82bb0aca008c26681e107ee00140b6802904c608fc09f8021083a0ab4174828702260994128838f116a1b7c02f8132827f007c0149075249a0aec2b28023099a07841fb800502da098c11f82e5086e12542dd805f0dbe04cc1328287082638ba099c0070146036414786f50eea414c3f987a106fa292423690bc82232f9c16a402d8d0e007c2b284cd006608d43aa87210052001413182a705ce0b942dd91c50b5216fc1ec8cf511de399c4568f9680470aec01182bd003e00a4002826302da00b4088841d055a007c2b28029000a098c143833104e6045c128893303ae00142a08a728223008400f402d803e1594016825b248900b600f8029000a098c17285650b760b9c12682a902da00b40258629022203aa016c00502da0a1c13b852d073229ca011c01f0052001413182bb20ea189415e860f00461b8415692b3083a0a1c19881130b06094445a8933000a00a41318cab073200140149075249a10248149263070d008e00f8029057a001413182bb00420aa4126802d0c52106454f402185aa008c010841d0a520a1a016c00500520af40b686250576188c32782630592093417382e5086e16ec11180df0a5a00b411a87530f1a0c0c41286808107179c041412d93b61adc5be411b8bce0c04378869f0f42414c14a87f5052207944d3895f138d04667668e9923ae372a00fc2b9057a00a439c87550e2e00142bc8119003e001401f8cab14ae0f9c05281f30d7641748f48f84803f001415d801f0c420afc2bc82a9049a18a41b381d90dba2f5208cc029003e046449a80008233007c15d80050af20afc08d86250c420d740648cab07ce0b5408c80211169046e156818905d20f441ee4119a3a6186c1f840c985ce0b9423e85bb019235aa089c0b1055e256a00fc2bd003d037e2868d6a803f00a408980050af232ac52b83e70232096c00f88e3014a094c0f983f70d76014482e84c8803f183c45a8015003e008406f8232823300140b681190c4629ca08cc00502da048c08c92cb01f504666ba80e2822f094c157802105a9044e00285790c1e05b4172824f054e0aec002859719d603ac0658287238a17a4215851d04450446111850c81cf126429f80e7133d042e7a68f8f1a16398a071c0a1000a28fc07180a2820328fc8898a5281f741740f981571b9503ae173847c81cf036407886e90d4d038e35b800681c311ec66d83f281af06e476d40418cae3b32002c041012a035c69e800481af010404a826101ae0a1420187550e4217740028257008205942ed859f00f6000414181b502c2057c092807501160acc04c8007083e10f488586c300da150c8d7858112064884052889d10d600e440380c1093214fc0a2820b0f35035e0028041017b058408f815f058a060c04bc2b708e90106020844100820efc965855b011e097403a82d304ae098400283e11e5a08dc3a78703012e066430580d30132201c72d90e51ce5025e020843b03420012020c00522ea018c0308067008202f406b81bd038e034c8a691af012e176c2ee848914d1025e069914d235e34f404b40d78752001205ec041000a02a68ba806100c61be41d4885123290106678800522ea29cc221806700c2095c130804505ba0e841b187bb08160102002c25d0009027632b8fce800b0014220800507c2001404a82610e721d3c38180050ab63cb403a82d3000e043c04e843b01521f6c4c38591053a113c0fe8d231a0902a612b809d22f6356204ec10f000e095c13087390ea61e343aa8005077e4b2c2ad807505a6193c1ed857102e616a406b818d01523f3c76680bd1ce618dc182809d1bd5035e13e840f1c5d02f60ab8ecc800b0c84002407785b6010e29f899f0932205414c401b827e0c2a002c01b1892096c1308077058e183c021866b000a49144798459087a022c5ac80bd0196347c0858182817b022c0488221087a096c143809710fa246c276851b00124bbc23b92a50405)) (q (ReplayFast.packedGroup 6 0x1ce2fa87c101a9015e2d5868b11dd01460d9823d1f3901067388e73207603640fc80f0807f0efc001801f000a098c66e8a56807b0b1400740118022000c002802904c608fc007804d00662b4c3a88811003e001c16282070aca030420e844108760a1c13285f106ea1dd482987d1103200f4311808d20ea027c9b387790bce083c80681b7172500f600382130d0e174c47787d7041e16b453340358aba0c0a008c01100662b4c3a787030aae00d40818b2e806b000c0028029000e098c11f8035001e004400f82c508761074143826506ea1dcc2f884410812159420c80c1006617d401e88ef0d0e084c327925f19f20cdc2b5868b037500f62f985f506de149c2d586ad0ca2035201acd3d001d0046196800f801e004401e8035259600a47e7403d800a00a41bc40358066000c002801f046a1d5400781e1002216241bc855302da028c3a787030ea61e343da82c706822fdc7678f8f007a195c992856926060c12008c003001e00cc002801f0af208d43aa8717058e00a42b280111f363ba4231893f1fc211b47ed860d1fc6161413491e3082223fc90940118006003c0f08005003e15e43ef8033046a1d5438b841d08320f4c04280c1001639ec76b8de71fb1003e00180050af20964001801103c200cc0028579046a1d5401a85570f6a47d40b6803f0082003a01ac003000a15e412c8003000a05b400881e10af200fc01a8041814600cc11a87550e2e007c014841d083201040288085018247a40058de71fad0146014841d083201042048557003e01e42368f77128e3f72020c46d1cf900fe2c4803f006a00442c4803f006608d43aa87b517ee003a01fc00300220784002816d0af210741e98557006608d43aa87170e9a1ee400f87df0146021402980551abe1064204820b018211b473b8d771fa6066c28280e0807338bc0b940118072004400180050af209648028ecc8023000c1fb8033046a1d5438b80290aca24fc76a80a70832004201cc003000a16241fb855702da00cc00f82350e9e1c0c3a9878d0eaa1ed4390874d02e20b1c1a08bf7007203ec754804101460f4c2929325108e33e434283030bea17cc005800d00a6149c10b8617018a0a8c05588ee8073000c00f82c7050200e42ab8003003e0f4c01f83f7006608d43a787030eaa1c843a687b9058e0d0420c84091db2078432b932507e616b490488ad0d0a133c477403989aa102400183f7000a00cc00f8579046a1d5438b893f007100fe00183f7000a05b4019801f046a1d3c38182c70682222432b9325108e028c1f58684806b0efc0018005003e15e40198cdd110e00fc01a400f8aae000c0028033003e15e411a874f0e061d4440887530f1a0b1c1a08227050209ec1b0800700ae054c8f392250016003c0288d5f00e6193c34286b7206216547ac40738416054c1b788e304a60b2417f8427215a4c040cd80f90f41015e00385570006001400f8579046a1d4440887550e4208fc16383411cc63d840858f4d005a00dc1949031063e0a543b79072807f193c1df855700060014019801f0af208d43a88811058e0d04140827b000e337445588950fc6257c0a990310d6e1a1201ac3bf0aae000c002801f0af208d43a888110ea61e343aa87210e9a407c11f82c706820a041af827b06c2001c66e889511560f143f1802d12be47048e3803720620ca4193831f0eda082c08d86e3006900e60608e411da606e4768401181ae391a001c03909821d543da90fd0006004451e825f000a0de201cc2c3002228f400280031c42097c7e780331e5a08e43aa871704aa3d1c02b834b1d9d000e1618003000a004401f8ad30eaa1ed401c80c30582105412f8751102243f4210840f08de061c0398dd08187004400280390006372c1608415000a10842078e1d098e386a001c00308de0014008803f15a61d543da803900060a0412f822901860014210840f21fa3b94900818681870014008803f15a61d543da8bf70007097c00180390022030c236836a81870c4c001815501460014008803f15a61d5438b85570696014c02a80571abe0c4c1048003007202e4008825519c20b0479c819d0309000e00880c30452007c12f8ecd19023aa401c8005007e2b4c3a9879d0e9a05c43ac901f0626095408c8e9905ae0b648ef827d08423a8476580030b5e0c7420b828b05121a3c104819f11ee0d3430281ce81870a0401cc00500220b0412f8039082a030c23780050c96374a061c0051b9636e40d3844d08da386c2058e1c80734014160825f000a004401f831300720554051825515a61d5438b8731003e030c08b81b302223dc208bc1550aae0f4c1a582011abe069c79c40c39ce60a6c72d40398582097c0028011007e2b4c3aa87b50e9a1ee43ac82550aae007c1148ea91c7e3b346aa803914ee3a846bf8ec507e63b1c21989528073477c5fb8e98802310741618005002200a40618a3d1c6e0b046e090a9089a38ac2088029000a28f471b90a91b8215f43a9879d0eaa1c8401c8557082a0c5408b40c3858600140088a3d0186370c1608553082a37540d3813f1c6a00142088cd91c5904fe51e8011000a030c6e182c1082a007c6ea925718861d5439083150f620a1c2338e2d1c624714306884d1539030e20c82c3018600e400282c10022310c3a9879d0eaa1c842a98415062a242c08bc1170636) (ReplayFast.packedGroup 6 0x1be001800f1e0e052c725800301ea07cc01783d50812106477f8f011e0a2a642144057801e03d40b6405580063c842378e94800b0b1402a827b050200141da800f0882088c02b806f04ae000c92683db122a00e40b980af07fe0e4c2898a9480df0f84002405788820014007805506a609ec14083b506c203d41a08257000e026c10c8d5880ab0254002c361000a003c15d82c504c60a0413d805507ce013c65586130cbe16f202ac44105020d7c30e82bb058a000c00785d701de098c060802d85a2000c32780551e563ca42a7802c80ab0ef42a0840922d215d49304005801e0aec131809f04f60a041af82c5001e092422082230df61504002405381b202aa01fc00303e63bfc3698efc806f10ec03e402d85a2000c6ef8e551e52322c79140239ab2096c123400f84ba0b0c007401f814629e48bc8a4c801f003c00f80d31386001c18a83b5153e099401184d5062a0bd45189243249e0b448bc882f08760e746bf89de8047096c011401f801e0c5417a80d31386028c1af83b504ca33bc00f4023843e484c0e8400f85ea0c4c11d8315060e001c016800f050209f401b80030502008c003841d06e6010402980b902460f041a489cd164e2ddc09781d2806f004401b8003017201dc67b88d1083a0dca007c02d06260c5417a82c1050e0994007803f00a7096c51840418142268c05f8aa2807f008c003803f04d612b4961834922f21fe201fc0031ae2001c21e803f1b8a36cc0d3804109620f1c6bf8abc8083048c2e189a306fe2a8a01fc3d3024600f62548740801f0a1c1328007060e0c5417a8011001e00de12d8a72805b0c4c12a82c1005a09f4220803700460c5422080cb0a82103c210843b0d7231d401f86c70cda229401e403f862a23740bf8167126500de18a823b05ea001c05180d9017210ec35c80f1073a1c947fc87cd0f4e25a40d2402d85820c4c003831505ea0e8c1328441005a493c921917909520c9201ac39707aa120c6ac402d862a0bd4051801f859a1bd2008c00307ea18e2007c00306de028c0058a0b194611e44bc85f50bce45e48348a4d14461dcc345863101a9002e0518a0122f22822002c43b072e0f542048d590b621784281810d214a1534243854b10b1000e0078285000a002c0088003077e4b2c7108557046e1d444088005077e4b2c005800f081e108470d8e1d0ec21a3c25c40038022000c00f80050052098c66e8003000a002c0f98f2d14ae08dc965874f1c3e386438184fc80231074007c029001e156c001800504c6007c66e8005001e106c008400f80060014131800b003e00b401a84030e9a1d543dc87b5001e0efc1fe8005085a10cc87e8e2108b636e2007c02d000600140078262806b000c0028263003e0304016c005005a31dc2018a570eaa1ed487e800514ae000c00581f31c32142c70f402d805a0134001800504c608fc00581f3003e001c20484191a7a0e5c220843b00be0b14143826506ea1dd43958ff10066142405182ef0946191a019c08d0ece047c25989e924ce4dea016c003000a098c7f282350ea220443aa872102da007c163823f00160d7c1b0827b0476001c01a8409083202c42ab8033006e110421e81230dc600fc01682950d4e1dd407987d10e1e43bc4ea403f8006001400581f31b82142c6dd4037800a002c00184091fca08d43a88811003e0b1c13d87550e4210640588557006600d4003835f02da08ec1b083530aca0d040f98037073215cc04d90750bde187445884cb090207d408e91130b6a13aa01bc003000a3f9411a874d0f72007c163834102da002c0f981230886038c2e5842d1112055c9088dce806b00147f282350eaa1c8400583650832102408480b10372373c01b8dec806740c48198dec8017002c1ad800b050a000c00282630016007c2ad8cdd0016106c002801194ae03f42068003000a09fc131823f0002007c14182c70022077c0034011824e05ba007c01f19b9002e014800b083a00440198003000a098c79682390ea61e34007837925963e3c04e815b0069003e019800b083a3cb411c874f0e061d5438b874d0dfe02e40088003000a031c9658f8f1f9e3f0c81d84ff23d20e9492f81590bca036c32a400d84a6032c037400b801e00a400880330006007c0028f2d06f208e4965874d0eaa1d3c7c78f731cea3f3c0ad88470cae05c438b87210e06021c005800d00a601542ca8cf90d0a149407680c505460e542b4882316d9003e0078d3d058a00a41d1800704ca0f541df80330006001413182350e9e1c0c3aa8717047e004421d837520a6206401f80410aa6195c2ca815b0bce2db43424041927e3f6a01fc033000608d43a787030eaa1c5c3a686ff00223e6c2a98f9b1b063e5201ec61f0c4e07aa008c011007a00fc0208003000a15e412c8003000a007c2bc827d013e001c1b78003000a4b2c00f8579047e00cc56987550e2e028466e85e701061dcc02b80791f19015e05092cb00662b4c3a787030eaa1c5c3a686ff0aae000c207880511de029c02b868f00e6108459b40a79b063e7201fc003000a15e412c803e8083004400f8003005200142bc8041013f0f9c03280858b0a01460f1907a8083004401e801f000600a401f92cb000e0dbc0028579047e00cc56987550e2e155c0508cdd0bce020c1b687750ee61cac020805100ae01cc03cc93f1f81))) (q (q (ReplayFast.packedGroup 6 0x9c4e08257001203dc005802c80132704013800b001a00a41638007000a1b140088009003a0b6c1c48024803b1b14045809100ea0234019801d055a032c0c1403380020014143814f0042135439f899f01fe1262012c001000e002c0028123014a4b5403c8041004a139c2108b328013002c00689c103e2009c163860f044219ac0048309115209cc4958098801f3cb41318cab14ae003a013c0050aca0e6c4e04025800e002c00283f700de069c020400d800a002c141827b050200341a0835f06c200a415d802702da024401981f1006e02340a785010076009409b81828077002c0148005011a4c5433086df04ae001c2618443062e161c246849f1712279c0b18bd0806f002c1d581f1050600141a0835f06c2003401482bb212a009c140827b02da0244019808b04ae01d4348864f0142048c3718037028614040128183054a04540c784c31a660edc2b3842d0352015401d846f1952012201dc0050142001c0058059010601f401d82cb2626058c593403783e21874312857100fd00ce05d9378804f00ac0b6400f814a00fa006c00d06c20a0413d800b000a05b40f883ab00ea098412b82bb2156126c471800f011a34cc09e80992342022c04490e10305008e03b83cd00b5003600582210cd60a0413d800502da07c41d5813902d60c2403a8261016e0c84006800f814a06a2006d0130119002e51e825f001d0016014855b001e002c011924d000a00340478257004e00cc090860b0c520a1c13b8b6902e500ce2208036804f008c2ad800f001603bc00282c70066095c013802c8067024c04789370e1500b616389a10131009e1f080238046156c0078263000a003400580ef057a009c090812901a64ab414391c5005a0f9c2c2822f04ee05ca016c00f057a11040778263000a188c04f843b24d60ff41c981f509020d1417140278046156c00782bd0882098c0068a2b0446009c04283e6804f4a4c51580e9080d008e005855b000a003c31282c704c6008c01383e7057e032465540278046156c007800b000a18941638263004e0e6406440278ab6003c131802301a62a7c65582d0803f043c1fb8051003e1a340994023801a156c007800b000a110416382630446008c1f380650b0a32ac0b982e50552037c67589328047156c007800b000a110404380ef058e183c1318623001a027c14c8071195625ec016400d801600342ad800f012a0cfc2bc8cab057a4252006c55b001e0922005c4410ab60014011800b000e00cc006807507b6009c83f8d588017156c00780f50015008e2ad80228007000c10a409f80060f7a04ec00306e502660018a94811b000c45340878006175a041c0031ddd01f60018ef880f3000c77e407780063c1a039c0031e0901be0018e4a80bf000c77d40598006393a028c0031e11013e0018eea8093000c749403b80063c6201ac0031e21009e06983a304ca00d4220810e804700340498257001e00cc011817d01ea01d4003802704b600de111843b032500d63ed8523130d008e001800d07c2095c0078005058e008c13e86351529009e11d898713fa092c7f88ff90fe2110488f85908047000c16383e1074624dc4d08a94801b002c0078263006600141df800d04fa008c01383e701ba01942c280350c1602b405a907b0856051c0e340359bf20d74163836701920b9c37d853325ca1f2c23b402780060d741ef826504c608fc0038027192e17da013c7db130e092c83486e30eea43ec3f9868f217a072a011c00f001a002c01980050046009c007826307ce161403282bd00a1009e1318023077e037413e82c7009e0b9407585e90882088a011c263004e0134011825b044600da011c00304c6009c02683df04ca001c0118cc90aca04ac90980e4804708ec3ed898713fa092c83480d90fd21b8c3ba82fb0d4e1fcc149802301e1009e00183df0476099411f80070bae0b1c05180d9051e1dd43f9872b01e215dc12d822300460b942f4839901d5008e11d87db13fa18bc2c8400d8016003c1318033000a0efc1d1802307ce0374032858501a6000c0c880b9001e098c11f80070476009c2eb8049081e00bc0738627001900be0ad8414804f08ec05180d901e21c9482987f5052a1ad434e8a4914720d0c8564023800a0e8c1ea897a8017000c0078f071e12153c1318007006600141df805904ca09f4725800b0332008c77e806508de11241fb80990c15008e1ea800303e6392c0178f071dfe11049278d59248611cc8bc80268017000c00780050066016413e8e4b04ca3c1c77d81f3000e0efc00580231dfa00ec3f591791459008e02683d5006a1a1c0ee8022806b000c0268efb0882237448482730069002e00185d707ee069c00540598746034c0018f091de216bc1d18efb03e6098c1df805907ce3bf46558191120a1a1c22088dc80b310741d140578006041c31c8f1507963932019c00f012a00cc1f38249001e025413182bd08760ff2019c41d001e0254002852104921104003826307de015c1d1856504ca017c11f83d50832102421d84b306ea46bc3ba937b0e56000c2b280330cfe2f3c06c8ff109be03c47948f2309ee3caa02bc003001e001407a862100ae3bec07a826302da0f9c220806519560e148e7810515b6016421d909906e1015e0018057001e03d40028efb04c601bc13e8413057a25ec2b282671955) (ReplayFast.packedGroup 5 0x21c00f8d74800300a4002800b0012001c009802b00060084017800101a6188c0918025094635d2000c02f0026002c131823f000a000c050802b0c46048c37180070bce03bc0048001050e099414887750fe600d400f82bd255a47140878001000a10ac26a85190705007e0cc802b00020a1c13280130016098c11f80050012001c00180210142188c0878087153e2634529801f09aa00c201ac0a10c46048c371810f004a01ac28c402f8016004c13180050012001c01580030042188c00086411b3201c412782db02e603341da8df904ee24ba010c05f005e00d2001c02b002600a431180090016001413180030656008401b8c2905520af40389267010e1f2c14c402b8682004c0048007001600140158035058a021a015c02b0016004c014803784c632ac0014035814200ce4c686b7147d00ae0028009044a0fc2013c2bb0041009619e92d500bd004e009801b800a00245394013800a00248ed8013003601148ba80670b71006e009800b000a00248dd802b04ae001c16380110036034405086230c9e01d43488025067a009c0ec84d501fe028c4e682f71379009e09180a100d603fc013401b8c460014393801b05b5004e0058005001209848dd8625249a00ac8ed825719e200040468067137645d414382c70026044c2218587005b480c04c40138e4e004c178402b84ae002403a800700160d04140827b06a60d7c1b0802b058a02cc0028001056a124a015c36106be09ec140834104ae001400482610016193c16282bb23761a44410802b00d6009408084a3067900ae000808d029e110c205803907620fc2012c25700ea0174158829f009d003e0348578801b00a404e4009801e0034004800500f602f2007c029001e00a4006800900160b14012402793460d244e64025800a04943118263004a01ac000808105b600d42108056804b08840ea88b4801b00a4006401d83e60f3c03c400d804a00240938125001600140068257011611c40318161012e00040da85630bb61774493843d083e442c361806d0a8646bc2d19221011a029416d805e801b0034007c355013900360058263004a001c0048127023e00140068001003a003c013813b049a182431383c90b75009e000876704c6052c65580a500ee01445d3854f08864dec01f90e905d9003e13181250296001400781c505b5007637581b300be195c00e400f9a7a003a006c12504b607a4179800d0a6a23ca012c2c5001100861318cdd000500760508b7d02c6276a006c22102961d9c13181e900d2354c0074009801a002400582c7000a05b41d580ef012200ac12b808b1b2200748e98098803b00849584009801a)) (q (ReplayFast.packedGroup 4 0x87c0df800e803f004c0088001001600a42bc82f31169004e00880010012001405440118016007c005801d058e0a5c001800104b600240028023014a0e24154801104ae09340098629019e0d9a008c005014a0b1c12d917b00220b6c9b5905b0131008e09a845901310076162801c804304b4050401d8016007c1a08005000602840038009001600740438032803b00740028003014a000400582570576335417581ef09da084404c401d86be0d4c1a080050002096c0018123000e00240058437026a007400fc6bb00f1007611d80a10dc6179c34b801d010e2634501805314490076678802c80270b6c43382a0801b017c039868f00a1000e0018013000a002c000800d003734f412d85768027001400580070002000c004835306be00a40138341001a00a412d807504ae4944011809b05763442006c029086e18941cd80368007000400380090016001400d800d04b601d4678826104ae008c0468067002626ec8ba800300220b1c153936d0392010a00dc00104b6001c004800b000a0d0413d828306a60d7c00f809d0262007400d813501de18749a7855108660f8a00fc34104b601d41308023011a004c00dc09b087a0bc2009c6f90bb1000e11582d48003006c002800b0012001c009802b000600843118123000200a45da804d0096) (q (ReplayFast.packedGroup 3 0x1400580070002003400780030142096c09186e300120aec0088087131a058c51f4011872201d412b91db008e01740d780a4801f00a437c843701de2ed400a80170031003600280030002096c091800900160074008800f0026007c10f8a69057a238c415800d0af201a423f818b235d0036534806322ea073403088510ac2003200fc05f000a048c01e8d748027003c008801d000600040058005014a004c09082bd078618a42174013800a000c00780a500220074003800104b6048c004800b00520af41e1882b22ea004c6ba874105fa12745ba40138366195c010400f8022000400586f9086e0e3c009801f233a) (ReplayFast.packedGroup 0 0x50002002c006800f003600140068d3d0682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29466 : (runProg 6 (evenMask 217) (s29466,get4 s29466 0) p29466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29466 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4910 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1906 102),Z5978,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2927 49),Z6819,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4042 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5092 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2236 u108 108),Z6129,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z7034,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4494,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5482 u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6298,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,(R Z7230 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),Z4732,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5726 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6591,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7639,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z791 79),Z4979,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6016,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u122 Z3002 122),Z6846,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),Z5136,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6159,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3213,Z7072,Z3213,Z3213⟩⟩,⟨⟨(R u90 Z491 90),(R Z4536 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1454,Z5588,Z1454,Z1454⟩,⟨(R u49 Z2509 49),Z6438,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7255 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z682,(R (R Z4757 u72 72) u96 96),Z682,Z682⟩,⟨Z1786,Z5767,Z1786,Z1786⟩,⟨(R u84 Z2688 84),Z6664,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3614,Z7693,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R Z5004 u96 96),Z934,Z934⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6058,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z3051 127),Z6892,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4178 u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5179,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2321,(R Z6199 u82 82),Z2321,Z2321⟩,⟨(R u63 Z3247 63),Z7125,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4585,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z5630,Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6496,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7351,Z3460,Z3460⟩⟩,⟨⟨Z707,(R Z4836 u72 72),Z707,Z707⟩,⟨(R u44 Z1820 44),Z5824,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2743 113),Z6728,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3651,Z7738,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5034,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6091,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R Z3122 u108 108),Z6971,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4362 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1364,(R Z5446 u87 87),Z1364,Z1364⟩,⟨Z2358,Z6253,Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7160,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z602,Z4688,Z602,Z602⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5670,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6555,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3506,Z7568,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4880 u72 72) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1857 104),(R Z5870 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,(R Z6761 u82 82),Z2806,Z2806⟩,⟨Z3739,Z7840,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z4918 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5990,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6826,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z167 u20 20),Z4074,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1141,(R Z5100 u87 87),Z1141,Z1141⟩,⟨Z2241,Z6135,Z2241,Z2241⟩,⟨Z3185,(R Z7042 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1423 90),(R Z5487 u87 87),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6315,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7236 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),(R Z4739 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5739 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z6607,Z2647,Z2647⟩,⟨Z3581,Z7646,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4986,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1969 102),Z6024,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6859,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4142,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),(R (R Z5145 u96 96) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6164,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3219,Z7097,Z3219,Z3219⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4544 u96 96) u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1465,(R Z5600 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6454,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3395,(R Z7287 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z689,(R Z4767 u72 72),Z689,Z689⟩,⟨Z1791,Z5778,Z1791,Z1791⟩,⟨Z2700,Z6694,Z2700,Z2700⟩,⟨Z3618,Z7701,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z5009 u96 96) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2089 42),Z6066,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3062 127),Z6899,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4318 u87 87),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,(R Z5187 u120 120),Z1341,Z1341⟩,⟨Z2339,(R Z6212 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3251 127),Z7131,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,Z4628,Z562,Z562⟩,⟨Z1516,Z5645,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6519,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z7412,Z3465,Z3465⟩⟩,⟨⟨Z713,(R Z4845 u72 72),Z713,Z713⟩,⟨(R u44 Z1827 44),Z5833,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2753,Z6737,Z2753,Z2753⟩,⟨Z3668,Z7756,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z5045,Z1038,Z1038⟩,⟨(R u42 Z2145 42),(R Z6102 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3128 63),Z6983,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4428 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1383,(R Z5453 u87 87),Z1383,Z1383⟩,⟨(R u42 Z2367 42),Z6258,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3269 63),Z7170,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4696,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5686,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),Z6560,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z739 15),(R Z4892 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5891,Z1871,Z1871⟩,⟨(R u63 Z2821 63),Z6783,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4954 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),Z5995,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4080 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1151 u24 24),Z5117,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6140,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R Z3199 u58 58),(R Z7049 u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4514 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1430,(R Z5499 u87 87),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6403,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R Z7244 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5748 u96 96),Z1712,Z1712⟩,⟨(R Z2670 u20 20),Z6616,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3589,Z7654,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4991 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R Z6034 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3025 63),Z6872,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z5153,Z1280,Z1280⟩,⟨(R u44 Z2262 44),(R Z6182 u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3227,Z7110,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z519 15),(R Z4552 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5606 u96 96),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6470,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7321,Z3418,Z3418⟩⟩,⟨⟨Z693,(R (R Z4805 u72 72) u87 87),Z693,Z693⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z6713,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3633,Z7709,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,(R Z3931 u96 96),Z88,Z88⟩,⟨(R u84 Z953 84),Z5016,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2121,Z6071,Z2121,Z2121⟩,⟨(R u44 Z3079 44),(R Z6908 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4328 u87 87) u96 96),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1349,(R Z5191 u120 120),Z1349,Z1349⟩,⟨Z2345,(R Z6222 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7137,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z577,Z4646,Z577,Z577⟩,⟨(R (R Z1526 u22 22) u26 26),Z5652,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩,⟨⟨Z718,(R (R Z4857 u72 72) u96 96),Z718,Z718⟩,⟨Z1834,(R Z5857 u120 120),Z1834,Z1834⟩,⟨(R (R Z2776 u22 22) u38 38),Z6744,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,Z7770,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),(R Z5051 u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2154 42),Z6108,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3140 63),Z6992,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4456,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5462 u87 87) u96 96),Z1392,Z1392⟩,⟨Z2378,Z6270,Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R Z7190 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4712 u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5707,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6570,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3539,Z7594,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z744 79),(R Z4899 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),Z5956,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6790,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z4962 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6006,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2958 113),Z6839,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z194,Z4106,Z194,Z194⟩,⟨Z1247,Z5128,Z1247,Z1247⟩,⟨(R u44 Z2250 44),Z6154,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3203 u58 58),Z7058,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4524 u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u84 Z1440 84),(R (R Z5506 u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2478 u40 40),Z6415,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,(R Z7249 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z671,(R Z4749 u72 72),Z671,Z671⟩,⟨(R u102 Z1751 102),(R Z5752 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2681,Z6624,Z2681,Z2681⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4999 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,Z6040,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z6884 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,Z4168,Z247,Z247⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5166,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2303,(R Z6194 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3238 63),Z7118,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4574,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1495,(R Z5614 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6486,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z7343,Z3452,Z3452⟩⟩,⟨⟨Z697,(R (R Z4812 u72 72) u87 87),Z697,Z697⟩,⟨Z1814,(R Z5786 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2732 113),Z6721,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,Z7727,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3971,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5020,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2133 u106 106),Z6086,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3093 u58 58),(R Z6915 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4353 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,(R Z5439 u87 87),Z1356,Z1356⟩,⟨Z2351,Z6242,Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z7148,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z582,Z4680,Z582,Z582⟩,⟨(R u86 Z1534 86),(R (R Z5660 u96 96) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2551 49),Z6540,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,Z7450,Z3498,Z3498⟩⟩,⟨⟨Z722,(R (R Z4865 u72 72) u120 120),Z722,Z722⟩,⟨(R u104 Z1850 104),Z5864,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 Z2787 102),(R Z6753 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3732,Z7792,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z148,(R Z4030 u72 72),Z148,Z148⟩,⟨(R Z1075 u87 87),(R Z5055 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 Z2198 44),Z6124,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3154 127),Z7006,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4472 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R Z5469 u87 87),Z1401,Z1401⟩,⟨(R u102 Z2388 102),Z6282,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3296 127),(R Z7217 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z5713 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2623 113),Z6586,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7630,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R Z4903 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1899 102),(R Z5962 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6809,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4911,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1907 102),Z5982,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2929 49),Z6820,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4046 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5094 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2237 u108 108),Z6130,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7038 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4498,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5483 u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨Z3320,(R Z7232 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z643,(R Z4733 u72 72),Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5728 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6594,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,Z7641,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4980 u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6018,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6852,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),(R Z5138 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6160,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u122 Z3214 122),Z7074,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z496,(R Z4538 u96 96),Z496,Z496⟩,⟨Z1455,Z5596,Z1455,Z1455⟩,⟨(R u49 Z2510 49),Z6444,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z7261 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z683,(R Z4758 u72 72),Z683,Z683⟩,⟨Z1787,Z5775,Z1787,Z1787⟩,⟨(R u84 Z2689 84),Z6668,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3615,Z7694,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z5006 u96 96),Z935,Z935⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6062,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),Z6893,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4182,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5181,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2326,(R Z6202 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3248 127),Z7126,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4586,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z5631,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6499,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7353,Z3462,Z3462⟩⟩,⟨⟨Z708,(R (R Z4838 u72 72) u96 96),Z708,Z708⟩,⟨Z1821,Z5827,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6729,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,Z7739,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3990 u72 72) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5035,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6092,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4366 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z5450 u87 87),Z1366,Z1366⟩,⟨(R u42 Z2360 42),Z6254,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3266 63),Z7161,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z603,Z4690,Z603,Z603⟩,⟨(R u90 Z1545 90),Z5671,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2573 113),Z6556,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,Z7578,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),(R Z4881 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,(R Z5872 u120 120),Z1860,Z1860⟩,⟨(R u63 Z2811 63),Z6769,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3741,Z7849,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4919,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5991,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6827,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4077 u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1142,(R Z5101 u87 87),Z1142,Z1142⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6136,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3186,(R Z7043 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R Z5495 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7238 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4740 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,Z6608,Z2653,Z2653⟩,⟨Z3582,Z7648,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4987,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1975 102),Z6030,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3018,Z6860,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R Z4146 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),(R Z5146 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2259 44),(R Z6170 u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u122 Z3220 122),Z7101,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4546 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1467,(R Z5603 u96 96),Z1467,Z1467⟩,⟨(R u49 Z2518 49),Z6455,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7288 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z690,(R (R Z4801 u72 72) u87 87),Z690,Z690⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨(R u49 Z2705 49),Z6695,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3619,Z7702,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5010 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,Z6067,Z2099,Z2099⟩,⟨(R u127 Z3063 127),(R Z6905 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4322 u87 87),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1343,Z5188,Z1343,Z1343⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z7133,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,Z4634,Z565,Z565⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5647 u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),Z6522,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7423,Z3467,Z3467⟩⟩,⟨⟨Z714,(R Z4848 u72 72),Z714,Z714⟩,⟨Z1828,Z5834,Z1828,Z1828⟩,⟨Z2755,Z6738,Z2755,Z2755⟩,⟨Z3670,Z7757,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4006 u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1044 u22 22),Z5046,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z6103 u82 82),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u63 Z3136 63),Z6988,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z354,Z4432,Z354,Z354⟩,⟨Z1388,(R (R Z5454 u87 87) u96 96),Z1388,Z1388⟩,⟨(R Z2372 u38 38),Z6262,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3270 63),(R Z7176 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4698 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5694,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6562,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,Z7588,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z741 15),(R Z4893 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1885,Z5915,Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6784,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R (R Z4955 u87 87) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1957 102),Z5996,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),Z6835,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4084,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1153 u24 24),Z5119,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2247 44),Z6146,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3200 u58 58),(R Z7050 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4515 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5503 u87 87) u120 120),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6410,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R Z7245 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R Z4746 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u42 Z1726 42),(R Z5749 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2671 u20 20),Z6618,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3591,Z7657,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4992,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R Z6035 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3030 63),Z6878,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4152,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5154 u120 120),Z1287,Z1287⟩,⟨(R u44 Z2267 44),(R Z6186 u82 82),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3232 63),Z7114,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4560,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R Z5607 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7332,Z3434,Z3434⟩⟩,⟨⟨Z694,(R (R Z4809 u72 72) u87 87),Z694,Z694⟩,⟨Z1809,(R Z5783 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6714 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,Z7719,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3943,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z969 u87 87),Z5017,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2122,Z6078,Z2122,Z2122⟩,⟨Z3080,(R Z6909 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4329 u87 87),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1350,Z5192,Z1350,Z1350⟩,⟨Z2347,(R Z6226 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7141,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z579,Z4674,Z579,Z579⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5653 u96 96),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,Z7444,Z3493,Z3493⟩⟩,⟨⟨Z719,(R (R Z4858 u72 72) u96 96),Z719,Z719⟩,⟨(R u44 Z1838 44),Z5858,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6745,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3688,Z7772,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,(R Z4018 u72 72),Z139,Z139⟩,⟨(R u86 Z1057 86),Z5052,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6998,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4458 u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5463 u87 87) u96 96),Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z6272,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3274 63),(R Z7191 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5709 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6571,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,Z7595,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z5958,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z6791,Z2860,Z2860⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z4963 u87 87) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6008,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u122 Z2992 122),Z6840,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,Z5130,Z1248,Z1248⟩,⟨(R u44 Z2251 44),Z6155,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u122 Z3208 122),Z7060,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4530 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1447,(R (R Z5507 u87 87) u120 120),Z1447,Z1447⟩,⟨(R u104 Z2494 104),Z6418,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3372,(R Z7251 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z676,(R Z4750 u72 72),Z676,Z676⟩,⟨(R Z1762 u106 106),Z5762,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2682 84),Z6659,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3598,Z7685,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5000,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6042,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3045 127),Z6889,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,Z4170,Z249,Z249⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5168,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2304,(R Z6195 u82 82),Z2304,Z2304⟩,⟨(R u63 Z3239 63),Z7120,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4576,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1496,Z5615,Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6488,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7345,Z3455,Z3455⟩⟩,⟨⟨Z702,(R (R Z4827 u72 72) u96 96),Z702,Z702⟩,⟨Z1815,(R Z5787 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2733 113),Z6722,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,Z7728,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3973 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1006 84),Z5030,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2134 u106 106),Z6087,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 Z3099 122),Z6922,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4355 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1357,(R Z5441 u87 87),Z1357,Z1357⟩,⟨Z2352,Z6244,Z2352,Z2352⟩,⟨(R u127 Z3261 127),Z7149,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4682 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u86 Z1535 86),(R Z5661 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2568 113),Z6546,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3500,Z7458,Z3500,Z3500⟩⟩,⟨⟨Z723,(R Z4866 u72 72),Z723,Z723⟩,⟨(R u104 Z1851 104),Z5865,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6754 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3733,Z7794,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z152,(R Z4034 u72 72),Z152,Z152⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5056,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4474,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5470 u87 87) u120 120),Z1404,Z1404⟩,⟨(R u102 Z2389 102),Z6283,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7227 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4722 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R (R Z5714 u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),Z6587,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7633,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z749 79),(R Z4906 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1900 102),(R Z5964 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6814,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4913,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z5986,Z1911,Z1911⟩,⟨(R u49 Z2930 49),Z6821,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4062 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5098 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2238 u108 108),Z6131,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z7040 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4500,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5484 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,(R Z7234 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4736 u72 72) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6596,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7643,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4981,Z811,Z811⟩,⟨(R u102 Z1967 102),Z6019,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6853,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4130 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1261,(R Z5140 u96 96),Z1261,Z1261⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6162,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u122 Z3215 122),Z7078,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4540 u96 96),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1456,Z5597,Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6450,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7262 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z685,(R Z4764 u72 72),Z685,Z685⟩,⟨Z1788,(R Z5776 u120 120),Z1788,Z1788⟩,⟨(R u84 Z2693 84),Z6690,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3616,Z7695,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z5007 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z6063,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6897,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4184,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5183,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2327,(R Z6203 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3249 127),Z7128,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4587,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z5639,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6503,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7358,Z3463,Z3463⟩⟩,⟨⟨Z709,(R Z4839 u72 72),Z709,Z709⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R Z6731 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,Z7744,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3991 u72 72) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨(R u42 Z2141 42),Z6094,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3125 63),Z6978,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4422,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z5451 u87 87) u120 120),Z1381,Z1381⟩,⟨(R u42 Z2361 42),Z6255,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3267 63),Z7167,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u86 Z1546 86),Z5681,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6558,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3519,Z7582,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z732 15),(R Z4882 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1863 104),Z5882,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),Z6781,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4920,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5992,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6829,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z176,(R Z4078 u96 96),Z176,Z176⟩,⟨Z1145,Z5115,Z1145,Z1145⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6138,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3192,(R Z7045 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1428 84),(R (R Z5496 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7239 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),(R Z4741 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5745 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,Z6614,Z2659,Z2659⟩,⟨Z3585,Z7649,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4988 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,Z6031,Z1977,Z1977⟩,⟨(R u63 Z3019 63),Z6861,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4147 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R Z5147 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2260 44),(R Z6172 u82 82),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u122 Z3221 122),Z7107,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z512,(R Z4548 u96 96),Z512,Z512⟩,⟨Z1470,(R Z5604 u96 96),Z1470,Z1470⟩,⟨(R u49 Z2521 49),Z6456,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3399,(R Z7290 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z691,(R (R (R Z4802 u72 72) u87 87) u96 96),Z691,Z691⟩,⟨Z1799,(R Z5780 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7703,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3915 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z951 84),(R Z5011 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2102,Z6068,Z2102,Z2102⟩,⟨Z3068,(R Z6906 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4326 u87 87) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1344,Z5189,Z1344,Z1344⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7134,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z567,Z4636,Z567,Z567⟩,⟨(R (R Z1522 u22 22) u26 26),Z5648,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6527,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,Z7424,Z3488,Z3488⟩⟩,⟨⟨Z715,(R (R Z4849 u72 72) u96 96),Z715,Z715⟩,⟨(R u44 Z1832 44),Z5853,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2764,Z6739,Z2764,Z2764⟩,⟨Z3680,Z7763,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4008 u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),Z5047,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6104 u82 82),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3137 63),Z6989,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z364,Z4438,Z364,Z364⟩,⟨Z1389,(R (R Z5458 u87 87) u96 96),Z1389,Z1389⟩,⟨(R u102 Z2376 102),Z6263,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3271 63),(R Z7177 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4706,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5704,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6563,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R Z4897 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5943,Z1886,Z1886⟩,⟨(R u127 Z2846 127),Z6785,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z4956 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),Z5998,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2955 113),Z6836,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4098,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1154 u24 24),Z5125,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2248 44),Z6147,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3201,(R Z7051 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z455,(R Z4516 u96 96),Z455,Z455⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5504 u87 87),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2454,Z6411,Z2454,Z2454⟩,⟨Z3353,(R Z7246 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z660 79),(R Z4747 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),(R (R Z5750 u96 96) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2672 u20 20),Z6619,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3594,Z7658,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4996,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2007 104),(R Z6036 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3031 63),Z6879,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1315 90),Z5155,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2295,(R Z6190 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3234 63),Z7115,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4568,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5612,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6478,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3446,Z7333,Z3446,Z3446⟩⟩,⟨⟨Z695,(R (R (R Z4810 u72 72) u87 87) u120 120),Z695,Z695⟩,⟨Z1812,Z5784,Z1812,Z1812⟩,⟨(R u113 Z2727 113),Z6719,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z7720,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3959,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5018 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2130 u106 106),Z6079,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3089,(R Z6913 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z302 15),(R Z4331 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1351,(R (R Z5432 u87 87) u96 96),Z1351,Z1351⟩,⟨Z2348,(R Z6228 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7142,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4676,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1532 90),(R Z5655 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z6538,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7445,Z3495,Z3495⟩⟩,⟨⟨Z720,(R Z4860 u72 72),Z720,Z720⟩,⟨(R u104 Z1845 104),Z5859,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6746,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3701,Z7783,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R Z4026 u72 72),Z141,Z141⟩,⟨(R u86 Z1058 86),Z5053,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2191 44),Z6112,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3152 127),Z6999,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4466,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5465 u87 87),Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z6278,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3291 127),(R Z7192 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4716,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),(R Z5711 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),Z6580,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7602,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4901 u72 72) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z5959,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6807,Z2870,Z2870⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R Z4964 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6014,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6844,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4110 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1256 u26 26),Z5134,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2252 44),Z6156,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u122 Z3209 122),Z7064,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4532 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1452,(R Z5508 u87 87),Z1452,Z1452⟩,⟨(R u104 Z2495 104),Z6434,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3373,(R Z7253 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z677,(R (R Z4753 u72 72) u87 87),Z677,Z677⟩,⟨Z1765,Z5763,Z1765,Z1765⟩,⟨(R u84 Z2683 84),Z6660,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3602,Z7688,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5001,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6050,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3049 127),Z6890,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z258,Z4174,Z258,Z258⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5170,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2318,(R Z6196 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z7122,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4578 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1497,Z5616,Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6494,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7347,Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z4828 u72 72),Z703,Z703⟩,⟨Z1817,Z5788,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z6723,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7730,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3974 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5031,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨(R u122 Z3108 122),Z6928,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4356 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1361,(R (R Z5443 u87 87) u96 96),Z1361,Z1361⟩,⟨(R u42 Z2354 42),Z6246,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3263 127),Z7150,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R Z4684 u120 120),Z586,Z586⟩,⟨Z1536,(R Z5662 u96 96),Z1536,Z1536⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6547,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3501,Z7464,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z726 15),(R Z4867 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,Z5868,Z1854,Z1854⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6755 u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z154,(R Z4036 u72 72),Z154,Z154⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5090 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2229,Z6127,Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z7031,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4482,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z5471 u87 87),Z1413,Z1413⟩,⟨Z2390,Z6286,Z2390,Z2390⟩,⟨Z3317,(R Z7228 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R Z4726 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),(R Z5715 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,Z7634,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z750 79),Z4908,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1901 102),Z5966,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6815,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4917,Z758,Z758⟩,⟨Z1923,Z5987,Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4070,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5099 u87 87) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2240 u108 108),Z6132,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z7041 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R Z4502 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5486 u87 87),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7235 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),(R Z4738 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6606,Z2645,Z2645⟩,⟨Z3579,Z7644,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4983,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1968 102),Z6022,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6854,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z5144 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6163,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u122 Z3216 122),Z7096,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4542 u96 96) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1464,(R Z5598 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6453,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R Z7279 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z688,(R Z4766 u72 72),Z688,Z688⟩,⟨Z1789,Z5777,Z1789,Z1789⟩,⟨(R Z2694 u120 120),Z6692,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3617,Z7697,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z939 u20 20),(R Z5008 u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u42 Z2084 42),Z6064,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3061 127),Z6898,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4186,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5186,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2328,(R Z6210 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3250 127),Z7129,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4588,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z5643,Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6512,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,Z7360,Z3464,Z3464⟩⟩,⟨⟨Z710,(R Z4844 u72 72),Z710,Z710⟩,⟨(R u44 Z1826 44),(R Z5832 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2750,Z6736,Z2750,Z2750⟩,⟨Z3665,Z7755,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3998 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z5044 u120 120),Z1037,Z1037⟩,⟨(R u42 Z2143 42),Z6095,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3127 63),Z6980,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4426 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,(R Z5452 u87 87),Z1382,Z1382⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R u63 Z3268 63),Z7168,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z612,Z4694,Z612,Z612⟩,⟨Z1553,Z5683,Z1553,Z1553⟩,⟨Z2594,Z6559,Z2594,Z2594⟩,⟨Z3521,Z7585,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z734 15),(R Z4890 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1868 u108 108),Z5883,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z6782,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z762 15),(R Z4953 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5994,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6830,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4079 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1150 u24 24),(R Z5116 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6139,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3197,(R Z7047 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R Z4513 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),(R Z5498 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6402,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7242 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z657 79),(R Z4743 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5747 u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6615,Z2664,Z2664⟩,⟨Z3587,Z7650,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4990,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),Z6032,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3024 63),Z6870,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4148 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),Z5149,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2261 44),(R Z6174 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u122 Z3222 122),Z7108,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4550 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5605 u96 96) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6462,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7296,Z3417,Z3417⟩⟩,⟨⟨Z692,(R (R Z4803 u72 72) u87 87),Z692,Z692⟩,⟨Z1800,Z5781,Z1800,Z1800⟩,⟨(R u49 Z2707 49),Z6702,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7708,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3930 u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z952 84),Z5015,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2109,Z6070,Z2109,Z2109⟩,⟨Z3071,(R Z6907 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4327 u87 87) u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1345,(R Z5190 u120 120),Z1345,Z1345⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z7135,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z573,(R Z4638 u120 120),Z573,Z573⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5650 u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6534,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩,⟨⟨Z716,(R (R Z4855 u72 72) u96 96),Z716,Z716⟩,⟨(R u44 Z1833 44),Z5855,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2775 u22 22),Z6740,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3684,Z7766,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4010 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),(R Z5048 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6106,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3139 63),Z6990,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4446,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5460 u87 87) u96 96),Z1390,Z1390⟩,⟨Z2377,Z6264,Z2377,Z2377⟩,⟨(R u63 Z3272 63),(R Z7178 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4710 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5706 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6564,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3538,Z7593,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4898 u72 72) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z5954,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6789,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z4958 u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5999,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2956 113),Z6837,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4100,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1235,(R Z5127 u96 96),Z1235,Z1235⟩,⟨(R u44 Z2249 44),Z6148,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3202 u58 58),Z7057,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z459,(R Z4522 u96 96),Z459,Z459⟩,⟨(R u90 Z1436 90),(R Z5505 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u44 Z2466 44),Z6412,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3357,(R Z7248 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z669,(R (R Z4748 u72 72) u120 120),Z669,Z669⟩,⟨(R u102 Z1750 102),(R (R Z5751 u96 96) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2673 u20 20),Z6622,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3595,Z7665,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4998,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2009 104),Z6038,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3036 63),Z6881,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z244,Z4166,Z244,Z244⟩,⟨(R u90 Z1317 90),Z5156,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2300,(R Z6191 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3235 63),Z7116,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4572,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1494,Z5613,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6482,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7337,Z3451,Z3451⟩⟩,⟨⟨Z696,(R (R Z4811 u72 72) u87 87),Z696,Z696⟩,⟨Z1813,Z5785,Z1813,Z1813⟩,⟨(R u113 Z2731 113),Z6720,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z7721,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3963 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5019,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2131 u106 106),Z6080,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3091 44),(R Z6914 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4350 u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1355,(R Z5433 u87 87),Z1355,Z1355⟩,⟨(R u42 Z2349 42),Z6234,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3258 127),Z7143,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4678,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1533 90),(R Z5659 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),Z6539,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z7449,Z3496,Z3496⟩⟩,⟨⟨Z721,(R Z4864 u72 72),Z721,Z721⟩,⟨Z1848,Z5862,Z1848,Z1848⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6752 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3730,Z7791,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z146,(R Z4028 u72 72),Z146,Z146⟩,⟨(R u86 Z1059 86),(R Z5054 u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2197 44),Z6118,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3153 127),Z7005,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4470 u96 96),Z406,Z406⟩,⟨Z1400,(R Z5467 u87 87),Z1400,Z1400⟩,⟨Z2384,Z6280,Z2384,Z2384⟩,⟨(R u127 Z3293 127),(R Z7216 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4718,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1628 u24 24),(R Z5712 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),Z6585,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,Z7627,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4902 u72 72) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5960,Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6808,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R Z4965 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6015,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6845,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4114,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u26 26),(R Z5135 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6158,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u122 Z3210 122),Z7071,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4534 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1453,(R Z5587 u96 96),Z1453,Z1453⟩,⟨(R Z2503 u108 108),Z6436,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3375,(R Z7254 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z681,(R Z4756 u72 72),Z681,Z681⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨Z2687,Z6662,Z2687,Z2687⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5002 u96 96),Z917,Z917⟩,⟨(R u104 Z2061 104),Z6054,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3050 127),Z6891,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4176,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1326 90),Z5171,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2319,(R Z6198 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z7124,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4584,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z5628,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6495,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z7349,Z3458,Z3458⟩⟩,⟨⟨Z704,(R Z4834 u72 72),Z704,Z704⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z6727,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,Z7737,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3975 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5032,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6090,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u122 Z3112 122),Z6969,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4358 u87 87) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1363,(R Z5444 u87 87),Z1363,Z1363⟩,⟨(R u42 Z2355 42),Z6250,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨Z593,Z4686,Z593,Z593⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5669 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2570 113),Z6548,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z7567,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4879 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),(R Z5869 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6760 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3738,Z7837,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4038 u72 72) u120 120),Z159,Z159⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5091 u87 87) u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2230,Z6128,Z2230,Z2230⟩,⟨(R u127 Z3164 127),Z7032,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4492,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5472 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),Z6288,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3318,(R Z7229 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z632 15),Z4730,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1659,(R Z5716 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6590,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7637,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z751 79),Z4909,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1905 102),Z5970,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6818,Z2912,Z2912⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29466 ok29466)
