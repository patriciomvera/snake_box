import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s29090 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 819750800968704134) (lf 9298023783451228373008) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845590572) (lf 103364025614356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3277139) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1134992876326518812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 972858889748545556) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 129753781469226) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 864785692092792876) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 972888576562495562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 120960372670546) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237020685) (lf 981897981551394894) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 963883575726948404) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 7969840191345168711688) (lf 15906709733) (lf 15906709733)) (node (lf 909407) (lf 7969930296323065118788) (lf 909407) (lf 909407)))) (node (node (node (lf 873778601320824964) (lf 3326259) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128104447402121) (lf 9150666003643397701648) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027366541) (lf 1135043453861691476) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 9002839851673342902292) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720907) (lf 3490139) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322962) (lf 819747494782468136) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045651) (lf 12819300408) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 103366441533496) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312389) (lf 878304192388087836) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 9298239971626505338924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 1062970465587028060) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 7305793456577180106802) (lf 16980599019) (lf 16980599019))) (node (node (lf 846763051944411276) (lf 1117012567442522202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 1135039055815114804) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831)) (node (lf 8658067521) (lf 7748569368537659473990) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498123) (lf 7895981168451274506268) (lf 129204227498123) (lf 129204227498123)) (node (lf 61028331806795) (lf 990866691188293640) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 8560226080294565445652) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3244397) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 8855301938875533361192) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 15570821224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 118759872987196) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416376981) (lf 95663149137955) (lf 12416376981) (lf 12416376981)) (node (lf 35738221977645) (lf 9298086850338686091310) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832836817) (lf 91268592222216) (lf 14832836817) (lf 14832836817)) (node (lf 114852675792889672658419772) (lf 8117513249515194957880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564827) (lf 756683907872915472) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 9150449853951027707962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 91268860657676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3219847) (lf 8560262138778398425162) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 3424585) (lf 2751602697) (lf 2751602697)) (node (lf 130304812884139) (lf 9150404801462079504412) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071970524325265550) (lf 936825694683004940) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347153) (lf 115459861659686) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10035389081661512712200) (lf 3408249) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023607) (lf 819749693805723692) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108004270019068054) (lf 936856481008582724) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 66528305946681) (lf 118760544075846) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 1135014320695902262) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021021) (lf 1135007169977434164) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 8560226102284798001212) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15302197380) (lf 864770297587728400) (lf 15302197380) (lf 15302197380)) (node (lf 5973254153) (lf 1116998268757901376) (lf 5973254153) (lf 5973254153)) (node (lf 7315742763) (lf 7969876222341210996748) (lf 7315742763) (lf 7315742763)) (node (lf 3195157) (lf 9003056061838852423768) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 9150512881256066826256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 8855419053356566134862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873069) (lf 115458653700116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 774711498374479912) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 12819152934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 8560181056392919564330) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487963) (lf 9150449846254446313516) (lf 33539064487963) (lf 33539064487963)) (node (lf 120410684874907) (lf 972891875097378896) (lf 120410684874907) (lf 120410684874907)) (node (lf 136904835801273) (lf 127557845188696) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663781805736280084) (lf 117653516222499) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1135020364117164084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (node (lf 2105583) (lf 8117513256112264724548) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 6715371533333206204444) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611397) (lf 9150666042126304673878) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 7748515297854340235284) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3277149) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 92364614303784) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 13289119814) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 114361557975096) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 927837185984856110) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 1099008064269221996) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 8560262125584258891826) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282651824268) (lf 1135043458626453624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 7969939270536971042824) (lf 16577781927) (lf 16577781927)) (node (lf 17249050873) (lf 9002947965552190685254) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981860438154) (lf 9297933718055750565916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8560235087493820203028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 3285391) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 9150512894450206359592) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 16376127604) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130791) (lf 134153036005436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139159) (lf 107214597963828) (lf 14564139159) (lf 14564139159)) (node (lf 68723839311917) (lf 1116988373153251374) (lf 68723839311917) (lf 68723839311917)) (node (lf 14765719760) (lf 8560054936911655288840) (lf 14765719760) (lf 14765719760)) (node (lf 114852675792886373586534460) (lf 9003056044246666379320) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 104463940632718) (lf 7084324422609508073488) (lf 104463940632718) (lf 104463940632718)) (node (lf 7047012421) (lf 1080966172667183162) (lf 7047012421) (lf 7047012421)) (node (lf 136904835899561) (lf 103363488743436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 9002956978249003581520) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907717) (lf 3195211) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884109) (lf 9297996768450533867548) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434513) (lf 1044940126306500620) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 129753513033766) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114358941237388) (lf 3506553) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524279119913) (lf 1080958476085526572) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401685) (lf 1044942872669577284) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 134153707094086) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 963877535123947578) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 981886979388424244) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 7748434226463977652232) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345000124) (lf 8560262131081817030716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628003282983) (lf 981863889644191760) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094281) (lf 9150548936441364922432) (lf 7047094281) (lf 7047094281)) (node (lf 15906726091) (lf 8707754992490189996044) (lf 15906726091) (lf 15906726091)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1116971880478834704) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027415693) (lf 9298239990318203011150) (lf 14027415693) (lf 14027415693)) (node (lf 139104396091621) (lf 129752305074196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 7600833269868454576168) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 11409285162) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 108863597101106) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 107212048072720) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 9150512896649229615148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 990912328639266970) (lf 990907373118521426) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9187586568371679461560) (lf 129757136912476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86322065875085) (lf 131954482479188) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 138546787287092) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 8560172030501967134728) (lf 2007269) (lf 2007269)) (node (lf 2056383) (lf 8560262135479863541828) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 9297915703657241051164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472298791108) (lf 1564767) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7449731119) (lf 9002893894868871446548) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 3162467) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325524332597) (lf 7084369471799921393704) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 13960208464) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 127555697705016) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1499287) (lf 1135014318951071772) (lf 1499287) (lf 1499287)) (node (lf 35738222026781) (lf 1135002771930906670) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 7969624018563054534664) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 7748515317645549535288) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 702640712344371216) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 1116992771199762486) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 9002983960264349253640) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018097) (lf 9002956972751445442630) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 864776894657495068) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 9396019212) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242064) (lf 8560280123490093989908) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706439) (lf 3482023) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 8855401018067335692328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1044936275599810616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 115461874925636) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139145) (lf 131948912074804) (lf 14564139145) (lf 14564139145)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 8560172059089269456956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 319523) (lf 8043555114444149587984) (lf 319523) (lf 319523)) (node (lf 5436399625) (lf 9298276008120105762874) (lf 5436399625) (lf 5436399625)) (node (lf 1080992019110461608) (lf 120955675049996) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293453) (lf 8117540285406610391122) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1138699) (lf 3342667) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 9150449837458353291292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027448465) (lf 747678908379611156) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 103365502009386) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 909835982755938374) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 134153975529546) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 107215269298240) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 927847081589604404) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 7231952413996934955016) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 7748524331441874059332) (lf 1056891) (lf 1056891))) (node (node (lf 88859811120682653817520134) (lf 7084369458605781860368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098593280008) (lf 9150666030031676768320) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16846250187) (lf 9002983962463372509196) (lf 16846250187) (lf 16846250187)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 9298122862643030704144) (lf 12416524455) (lf 12416524455)) (node (lf 14832722061) (lf 1135024762163740756) (lf 14832722061) (lf 14832722061)) (node (lf 139104396091565) (lf 6936804515414115024916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102266796662930) (lf 9150359772062875484200) (lf 102266796662930) (lf 102266796662930)) (node (lf 8929206034056095482002) (lf 945860936517435434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 120958225186866) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 1135014318145765392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399583387) (lf 1135001672419541036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 1044953867785855064) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 134156257230956) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 1135024762163740724) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 7748524298456525225992) (lf 6912794663) (lf 6912794663)) (node (lf 1153058960071049406) (lf 8707908145663846449220) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 96218878664843) (lf 6862963500321660567580) (lf 96218878664843) (lf 96218878664843)) (node (lf 1062970471896088716) (lf 12818907144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194287) (lf 8560181044298291658772) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 8855274917277769089064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 14496292952) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754148) (lf 108864268189756) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159239) (lf 963877534184423468) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 864786791604420654) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 7305577260705321746440) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 9002893914660080746552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 9150287701274697891856) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 7600923351756606799930) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161833) (lf 9003056017858387312648) (lf 7584161833) (lf 7584161833)) (node (lf 17248952513) (lf 9003002008747719229510) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 12684992683) (lf 1080949679992504348) (lf 12684992683) (lf 12684992683)) (node (lf 1071971074416656582) (lf 882810539720867852) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192107217) (lf 101166210285606) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 9150666016837537234984) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 972880879981101116) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 129755526299716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118759605059720) (lf 878307492667850806) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115557187741) (lf 927841584031383604) (lf 106115557187741) (lf 106115557187741)) (node (lf 942183) (lf 115457848393736) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 8560181066288524214332) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369347241) (lf 783705503489703952) (lf 15369347241) (lf 15369347241)) (node (lf 5973352517) (lf 8855365002464456196160) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 6936804511016068513804) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 9003002015344788996178) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3490127) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 8043708243428550230044) (lf 131403384971407) (lf 131403384971407)) (node (lf 1974481) (lf 891794096455729172) (lf 1974481) (lf 1974481)) (node (lf 8255332403) (lf 114360618450986) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 837764094328520748) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1044943972181205062) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 127557308317776) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 1080969471201902644) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 9002839845076273135624) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 8707755023276515573828) (lf 1007735) (lf 1007735))) (node (node (lf 127005338443943) (lf 7896071233846752313360) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 981897974504915022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613)) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 1035927981531660455) (lf 927820693713305616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15772278987) (lf 8855401038958056620110) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314358828) (lf 107762072190996) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624254603) (lf 3293523) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9150666010240467468316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 990873288258060308) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 134151828045866) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780456) (lf 7896071249239915102252) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003542139091) (lf 990902975072010314) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 127557442535506) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569877) (lf 1080977173353726030) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 981897974504865844) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 8560136001704948105224) (lf 16443580645) (lf 16443580645)) (node (lf 115457138689183988937637950) (lf 8560226106682844512324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 9298275985030361579536) (lf 12416524425) (lf 12416524425)) (node (lf 15906611409) (lf 8855419057754612645974) (lf 15906611409) (lf 15906611409)) (node (lf 16980484269) (lf 9002857866071852417044) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293049483) (lf 3539291) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286643) (lf 837761893560385576) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 12819333180) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 107764488110136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771907383428) (lf 878307490923020316) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 9298276000423524368428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287716436) (lf 1098999263142838335) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599003) (lf 8560172053591711318066) (lf 16980599003) (lf 16980599003))) (node (node (lf 990878240020267148) (lf 1135026965952036954) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1135043453861691444) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 7969930263337716285448) (lf 16040911047) (lf 16040911047)) (node (lf 8658034801) (lf 7969930297422576746566) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 8043555121041219354652) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 1044940126038065160) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 9002947938064399990804) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3260781) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 9150449844055423057960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254355) (lf 15570108511) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 120958896275516) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 107214061338670) (lf 14563860629) (lf 14563860629)) (node (lf 35738221977629) (lf 963865983540953134) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248788697) (lf 93467615510536) (lf 17248788697) (lf 17248788697)) (node (lf 114852675792889672658288700) (lf 9002956965054864048184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 8855193839290336739344) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 93467883945996) (lf 136904835915945) (lf 136904835915945)) (node (lf 3285391) (lf 9002983996548232970314) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 3457353) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12684992653) (lf 9297978754052024352796) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 945832893937762316) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 118758396592166) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136297) (lf 837764092583641132) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270018969750) (lf 945863680263340100) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66527500640313) (lf 120959567364166) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 878307492936286266) (lf 10537361555) (lf 10537361555)) (node (lf 106115557073053) (lf 864793387331960884) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (node (lf 139104127525053) (lf 8707800054874742849596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15302230148) (lf 927820693310439440) (lf 15302230148) (lf 15302230148)) (node (lf 7046995977) (lf 1135012667535818816) (lf 7046995977) (lf 7046995977)) (node (lf 7181262891) (lf 8560172032700990390284) (lf 7181262891) (lf 7181262891)) (node (lf 3227925) (lf 9003056064037875679324) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 963849490866536464) (lf 1384489) (lf 1384489)) (node (lf 14027415749) (lf 9150566958536455831630) (lf 14027415749) (lf 14027415749)) (node (lf 16980484331) (lf 118757188632596) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3490133) (lf 13624369291) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 6715389554328785485864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020455122562727954) (lf 990883183862710310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 101167015591986) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 13086916643) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 9298023798844391161900) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855771) (lf 990906273606893648) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360920) (lf 129756868477016) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280076) (lf 117660831105108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 117653516222516) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 7748515291257270468616) (lf 15906676933) (lf 15906676933)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 7084306414808068325404) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672909) (lf 9298239994716249522262) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 7969876226739257507860) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293082253) (lf 3342685) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325524299827) (lf 1080956277062271016) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 13557555274) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676557187076642734132) (lf 115461069619256) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10256777044238822162438) (lf 981891931620196380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 95663149187118) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 8117414170323392626744) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 6346382602065745772560) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8117513223126915891208) (lf 15503777959) (lf 15503777959)) (node (lf 17249050865) (lf 7969939304621831503942) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204810) (lf 783712102706954268) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100949364644900102929432590) (lf 747674510333100044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 9002956945263654748180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3375473) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 963862685006069800) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 16375513183) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 108864805060676) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416360585) (lf 107215269134388) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311901) (lf 1135002771931168814) (lf 68723839311901) (lf 68723839311901)) (node (lf 17181671640) (lf 97865662087176) (lf 17181671640) (lf 17181671640)) (node (lf 139105067245805) (lf 7305793462074738245692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 7600833256674315042832) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 1116994970223018042) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 8560262142076933308496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342520453) (lf 3244363) (lf 11342520453) (lf 11342520453)) (node (lf 1062952877763674252) (lf 7600923335263932383260) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583965201) (lf 1044912086343999500) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837136) (lf 134151559610406) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237384) (lf 3539321) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023593) (lf 1116987273641361452) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 1062957277017636932) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643491687329514818043960) (lf 114362765934666) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 981891933633462330) (lf 12550627475) (lf 12550627475)) (node (lf 864795044787617948) (lf 1080966172666970164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892547) (lf 7969795155348894924808) (lf 1892547) (lf 1892547)) (node (lf 9445872513899808129212) (lf 9002983988851651575868) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628540203047) (lf 1080943082922737680) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159817) (lf 9298122889031309770816) (lf 7047159817) (lf 7047159817)) (node (lf 15906726059) (lf 7969939272735994298380) (lf 15906726059) (lf 15906726059)) (lf 3326231)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1134986279256752144) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463941) (lf 9298276019115222040654) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 134150351650836) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559941) (lf 3473751) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 774711500521963560) (lf 133603213631667) (lf 133603213631667)) (node (lf 981902380672499858) (lf 860290894329774122) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 114361155321906) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931262867980292) (lf 963877532305375248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 9298086849239174463532) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820241050) (lf 1044950569250971730) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445854497302006923448) (lf 134155183489116) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914386186389) (lf 136352529055828) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 981902372551442484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876165) (lf 8707745983091911983112) (lf 1876165) (lf 1876165)) (node (lf 2023663) (lf 9002983993249698086980) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 6420241642551826022428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280788394124) (lf 860264503768612872) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175194347) (lf 7674737328758622568468) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3228003) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 819747496795750440) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 13959422032) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 129754720993336) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1761431) (lf 107213658685480) (lf 1761431) (lf 1761431)) (node (lf 68723839311931) (lf 819750795330633774) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072797) (lf 8559919828922833928200) (lf 2072797) (lf 2072797)) (node (lf 68727732019293) (lf 7969876246530466807864) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221207) (lf 7895909104260166680592) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 8855401025763917086774) (lf 5839118407) (lf 5839118407)) (node (lf 8121032805) (lf 8560280116893024223240) (lf 8121032805) (lf 8121032805)) (node (lf 2105593) (lf 8560262136579375169606) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 927827290380206108) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 801717705861644300) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323209296) (lf 9003001981259928535060) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 3506545) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9150548923247225389096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1062950674377728056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 118760409858116) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165137297544) (lf 136352529055796) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570745373) (lf 9298276001523035996206) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 108860778528776) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 9002893916859104002108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 352291) (lf 8855211853688846254096) (lf 352291) (lf 352291)) (node (lf 7047159879) (lf 927847081992372288) (lf 7047159879) (lf 7047159879)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326221) (lf 8560262143176444936274) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174948559) (lf 12819005460) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 107763548586026) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 8855256905078282829868) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777879) (lf 972886377069330495) (lf 1777879) (lf 1777879)) (node (lf 136905775554777) (lf 115462680232016) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698373275) (lf 963877535526600768) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898615964) (lf 105558753935412) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1089999768121016514) (lf 7305739390291907379208) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056887) (lf 7969885260326791331908) (lf 1056887) (lf 1056887))) (node (node (lf 88859811120685952352403462) (lf 9150404794865009737744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9298239982621621616704) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 8560280119092047478796) (lf 16846250155) (lf 16846250155)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 8855419019271705673744) (lf 11342766217) (lf 11342766217)) (node (lf 15906463885) (lf 1080983764853276756) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 7231952420594004721684) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605194) (lf 3391835) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133053390700723) (lf 9297933724652820332584) (lf 133053390700723) (lf 133053390700723)) (node (lf 48933972369477) (lf 990885382885965866) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 127555295051826) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840616371454885892) (lf 85766403686428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816351084699) (lf 8855401020266358947884) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 1062968266563772504) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 6936804531906789441586) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1080983764853276724) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463)) (node (lf 2105473) (lf 9003056050843736145988) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155205) (lf 3440955) (lf 1155205) (lf 1155205)) (node (lf 129204361732267) (lf 7084324429206577840156) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472298741900) (lf 860290892048072712) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943823) (lf 9002902902068126203924) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3260777) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 9150422822457658785832) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 14765514844) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105316) (lf 111063291478076) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429642887) (lf 1116999921515298860) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 7896071250339426730030) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 7748299118475156291592) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 7969885253729721565240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 864793388674187322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 81373255860236) (lf 8121032745) (lf 8121032745)) (node (lf 2105537) (lf 8707908146763358076998) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 11611234445) (lf 1116978477548339228) (lf 11611234445) (lf 11611234445)) (node (lf 936862535504150670) (lf 882782499154460684) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 103365233573926) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907356971112272592904) (lf 3309941) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772813353) (lf 9298239969427482083368) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 1044940129527726140) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 134153572876356) (lf 2039929) (lf 2039929))) (node (node (lf 118759605043336) (lf 107214598209590) (lf 118759605043336) (lf 118759605043336)) (node (lf 139101174472891) (lf 100061195714612) (lf 139101174472891) (lf 139101174472891)) (node (lf 942187) (lf 118756383326216) (lf 942187) (lf 942187)) (node (lf 141304224653501) (lf 8707755018878469062716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11544100996) (lf 783705505637187600) (lf 11544100996) (lf 11544100996)) (node (lf 7047094341) (lf 9298086860234290741312) (lf 7047094341) (lf 7047094341)) (node (lf 7449976939) (lf 8117396131735627300876) (lf 7449976939) (lf 7449976939)) (node (lf 3490065) (lf 9003056058540317540434) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033517067) (lf 3539279) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 9298086840443081441308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 909808494965243924) (lf 1712273) (lf 1712273)) (node (lf 7718199347) (lf 118758665027626) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 8855274919476792344620) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278219) (lf 1062958370959122502) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 129756331606096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537319477269) (lf 1135014321366990912) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 1116998268757737524) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 7231970428395444469768) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 9002902928456405270596) (lf 1007727) (lf 1007727))) (node (node (lf 100616656707719) (lf 8043645186436697161744) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328513094792527882) (lf 1080977167783460942) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 93468420816916) (lf 68727060930605) (lf 68727060930605)) (lf 3440927))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 1035923583082487942) (lf 7896134284241535614992) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893197963) (lf 9150548944137946316878) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091627) (lf 108861583835156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3342675) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9298239962830412316700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1044916484390510612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 7305793452179133595690) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8043645201829859950636) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 1044946171204460618) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641107641) (lf 129756465823826) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51131384569869) (lf 1117005970372755534) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 1080977167783411764) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 9002857859474782650376) (lf 15638241477) (lf 15638241477)) (node (lf 2105595) (lf 9002947964452679057476) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3424565) (lf 872488965) (lf 872488965)) (node (lf 15637881001) (lf 6346436651858344083484) (lf 15637881001) (lf 15637881001)) (node (lf 14832771213) (lf 9150566962934502342742) (lf 14832771213) (lf 14832771213)) (node (lf 9298240007368016167084) (lf 7305793440084505690132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537246859) (lf 3178845) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 864783491727261736) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 13154902084) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582258228) (lf 108863999754296) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237015) (lf 927848736091652124) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 819750793317351470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567303803656110108) (lf 1062977062656868447) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980598971) (lf 8560181060790966075442) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651873428) (lf 1117024662070427760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 864791189650931766) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 8117504250012521594950) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 837765199746654346) (lf 8855211860285916020764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 61028197556239) (lf 1044909887320743944) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 7969939277134040809492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3309933) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 9298023796645367906344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 15839256684) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 127555966140476) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 1116999921649516590) (lf 12416376969) (lf 12416376969)) (node (lf 68723839311925) (lf 981880382318870574) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248755921) (lf 7231889363602151653384) (lf 17248755921) (lf 17248755921)) (node (lf 114852675792889672121417788) (lf 8560262128882793775160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 9150341744470226436112) (lf 1564823) (lf 1564823)) (node (lf 5436399685) (lf 7896134307331279798330) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 9003002010946742485066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 3490121) (lf 9731907719) (lf 9731907719)) (node (lf 15906349229) (lf 7084387479601361141788) (lf 15906349229) (lf 15906349229)) (node (lf 7583965263) (lf 972854491702034444) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 120957419880486) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 79724123619464) (lf 3449251) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 864785690750517292) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 972885278027612228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643749955258445950943320) (lf 127556637229126) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 927848738104918074) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472877) (lf 102260219002932) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 8117513251714218213436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 79170474770448) (lf 1368103) (lf 1368103)) (node (lf 7047159889) (lf 8043744292016778559552) (lf 7047159889) (lf 7047159889)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 9003074085033454960744) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 981863889644453904) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832771275) (lf 9298140911126400680014) (lf 14832771275) (lf 14832771275)) (node (lf 139104127639725) (lf 120956211920916) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 3359063) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 6862963506918730334248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 1062940778773078054) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 103366038880306) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465171) (lf 107212047810576) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 7896134299634698403884) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 1098992666072973375) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 134154915053656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 131948912214068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 7969876220142187741192) (lf 1941733) (lf 1941733)) (node (lf 2056439) (lf 9002956971651933814852) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8855193845887406506012) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 9150666044325327929434) (lf 15906414733) (lf 15906414733)) (node (lf 7449960527) (lf 8117450179329202356244) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537279629) (lf 3318163) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412501) (lf 1116985074618105896) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 13556768842) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028083) (lf 118759604551736) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 1080971123422527516) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 1080959575597154350) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353243) (lf 7231754255613330292744) (lf 16980353243) (lf 16980353243)) (node (lf 16846250171) (lf 9002857885863061717048) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 702640710196887568) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 9002956938666584981512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105597) (lf 8117513257211776352326) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422538) (lf 819740897712701468) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858300615) (lf 765688908842614796) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 8560262109091584475156) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706443) (lf 3441009) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1080956277062533160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 882810542271004722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 111063828348996) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 13086916660) (lf 14563844233) (lf 14563844233)) (node (lf 33538661785629) (lf 8855401021365870575662) (lf 33538661785629) (lf 33538661785629)) (node (lf 17181671632) (lf 101164197019656) (lf 17181671632) (lf 17181671632)) (node (lf 139105067245789) (lf 7674728343549600366652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 774698306382430224) (lf 4362346525) (lf 4362346525)) (node (lf 5973352519) (lf 9298122885732774887482) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664621465828) (lf 108861046964236) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 9002983999846767853648) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342585993) (lf 3260747) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 1062926485121916940) (lf 1712335) (lf 1712335)) (node (lf 1153054011731804368) (lf 97867943788586) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114358941221000) (lf 3187075) (lf 114358941221000) (lf 114358941221000)) (node (lf 11511308765289750364200) (lf 1135001672419278892) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120901719) (lf 1062957271447494724) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 118760812511306) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730668) (lf 1116994970222805044) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990891) (lf 8560090965708674318344) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 9003002003250161090620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 1116971880478572560) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532535098593296452) (lf 8855419045659984740416) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16040943819) (lf 8560235083095773691916) (lf 16040943819) (lf 16040943819)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 8043744265628499492880) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13624713357) (lf 981902372551442516) (lf 13624713357) (lf 13624713357)) (node (lf 132507057823917) (lf 6789203541226405904404) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 133602945163411) (lf 7895981175048344272936) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 882810541734133802) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415221) (lf 115460666966066) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10182981046450943836164) (lf 981891930814890000) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 1080958476085788716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820175514) (lf 1062964968028889170) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445854496202495295672) (lf 129757942218856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230805) (lf 138551552344148) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922748) (lf 1080981565829988404) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567)) (node (lf 2023615) (lf 8560280149878373056580) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122437) (lf 3309881) (lf 1122437) (lf 1122437)) (node (lf 90068884532266470469812234) (lf 774704901304713244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062963874826322060) (lf 630578720997998600) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175194343) (lf 7748524305053594992660) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611119757) (lf 3260771) (lf 11611119757) (lf 11611119757)) (node (lf 64325524299797) (lf 8855256902879259574312) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 14094426194) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105330) (lf 134152767569976) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 837765193840148526) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810589) (lf 81372987424776) (lf 1810589) (lf 1810589)) (node (lf 68727732019261) (lf 8117450199120411656248) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221199) (lf 8043483056850111528976) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 9003001974662858768392) (lf 8121098345) (lf 8121098345)) (node (lf 17249018049) (lf 9002983994349209714758) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 85767544537116) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717255) (lf 860288693293219852) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188991568) (lf 9003056024455457079316) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 8855419032465845207080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 882808887433527356) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 120959433146436) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757323341960) (lf 138546787147828) (lf 118757323341960) (lf 118757323341960)) (node (lf 95509714816837451367415836) (lf 837769590141796404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942181) (lf 111059801817096) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 7748524327043827548220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 417827) (lf 9150359758868735950864) (lf 417827) (lf 417827)) (node (lf 5973270537) (lf 7896134310629814681664) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465768) (lf 129751768203276) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375377) (lf 9002984000946279481426) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3440975) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 927827290783072284) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 9932890132) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 108863060230186) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 12416639145) (lf 9150404810258172526636) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 990900776048754758) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554745) (lf 118761215164496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 981891934036115520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 963875879145439284) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 7969822176946659196936) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 8117459212916736180292) (lf 1056879) (lf 1056879))) (node (node (lf 100617059377319) (lf 7600923328666862616592) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 9298276011418640646208) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 9003001976861882023948) (lf 15772246187) (lf 15772246187)) (lf 3522845)))) (node (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 9150566924451595370512) (lf 15637749927) (lf 15637749927)) (node (lf 14832771269) (lf 1117024657037197396) (lf 14832771269) (lf 14832771269)) (node (lf 16980484325) (lf 7748461254658811691028) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997285959254020) (lf 3440987) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133053122240658) (lf 783718699776720936) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327403610195) (lf 1062942977796333610) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 129754318340146) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645553156100) (lf 107212853116956) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001260109995) (lf 8855419034664868462636) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 1098997064119550015) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 9002839868166017318962) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 1135024766928781398) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1117012562409111604) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375)) (node (lf 8658067577) (lf 9003074065242245660740) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 7600833263271384809500) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 882780300131205128) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 7748542319452104507412) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3178861) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 7600923341861002149928) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 14764728412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 114361826410556) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1135014320024813612) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 8855301942174068244526) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 8559955857719852957704) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 8560181064089500958776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 756683905725431824) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 7896071256936496496698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 6789068428839538032652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162371) (lf 9003056051943247773766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 1134992876326256668) (lf 15906218155) (lf 15906218155)) (node (lf 1071971074416656526) (lf 891789698409218060) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419347177) (lf 107763280150566) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389081661512728588) (lf 3252619) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136309) (lf 9298275998224501112872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068102) (lf 891820484734795844) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528306077785) (lf 114362497499206) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 3959660571) (lf 3959660571)) (node (lf 103916399599773) (lf 1080963973643681844) (lf 103916399599773) (lf 103916399599773)) (node (lf 106994141370981130044981282) (lf 120955406614536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 9002902924058358759484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15302230184) (lf 8855220860888101011472) (lf 15302230184) (lf 15302230184)) (node (lf 5436383241) (lf 963875879145603136) (lf 5436383241) (lf 5436383241)) (node (lf 8255283307) (lf 9002857861673805905932) (lf 8255283307) (lf 8255283307)) (node (lf 3522833) (lf 8560280160873489334360) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 1080949679992766492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 936830092729516052) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 120957688315946) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184553) (lf 9297996777246626889772) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608357357961290) (lf 936859779543466058) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283609) (lf 134154378182736) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 33537319477261) (lf 113262784577614) (lf 33537319477261) (lf 33537319477261)) (node (lf 516143) (lf 1135012667535654964) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 7305757404690416893960) (lf 7315693637) (lf 7315693637)) (node (lf 1007711) (lf 9002920942854914785348) (lf 1007711) (lf 1007711))) (node (node (lf 127005875314855) (lf 8855301925681393827856) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 1117005965339295822) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 97866467393556) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3473695))))) (node (node (node (node (node (lf 155655) (lf 3424553) (lf 155655) (lf 155655)) (node (lf 1035927981128999046) (lf 8855364976076177129488) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504331) (lf 9298122896727891165262) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 114359142055956) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1062930883168428052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 8560172049193664806954) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8855301941074556616748) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1062960569982378058) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185305) (lf 134154512400466) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85835946946058649289785356) (lf 1135020368882270286) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 1117005965339246644) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 7305793433487435923464) (lf 1908965) (lf 1908965)) (node (lf 2105591) (lf 7969939303522319876164) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 15637749897) (lf 756690502795198492) (lf 15637749897) (lf 15637749897)) (node (lf 15906513037) (lf 9298140915524447191126) (lf 15906513037) (lf 15906513037)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 3244381) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864371) (lf 927833887449972776) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 13154115652) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 111063023042616) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838659591) (lf 107212853379100) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 864786790262145070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810651) (lf 1099005860212703295) (lf 1810651) (lf 1810651)) (node (lf 16846315739) (lf 8560235103986494619698) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282651873420) (lf 1135039060579942512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 7896071254737473241142) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 9002947931467330224136) (lf 16577781959) (lf 16577781959)) (node (lf 8657969217) (lf 8560226107782356140102) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 2617434119) (lf 2617434119)) (node (lf 1053944579064430763) (lf 9150359765465805717532) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100948774286038799349235726) (lf 1062924286098661384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 8117513229723985657876) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 927833887852838952) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 15838576735) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 129754989428796) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563860617) (lf 1135014320159031342) (lf 14563860617) (lf 14563860617)) (node (lf 35738221912093) (lf 1080959575597416494) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752254075088) (lf 7305676339897124077576) (lf 140752254075088) (lf 140752254075088)) (node (lf 114852565098911132447113276) (lf 9003002001051137835064) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 774698304234946576) (lf 1564815) (lf 1564815)) (node (lf 5973270597) (lf 9298086856935755857978) (lf 5973270597) (lf 5973270597)) (node (lf 132506789388457) (lf 101164465455116) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178761) (lf 9003056054142271029322) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11342520455) (lf 3162443) (lf 11342520455) (lf 11342520455)) (node (lf 15906218125) (lf 8855274910680699322396) (lf 15906218125) (lf 15906218125)) (node (lf 5436465169) (lf 990868890211549196) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837160) (lf 127554489745446) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 936828446616682632) (lf 3473785) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023605) (lf 94563637559340) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 990899676537126980) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 129755660517446) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 107214866645050) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 963872580610506804) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 7305712368694143107080) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 9002956967253887303740) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 963849490866274320) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352457) (lf 8855401031261475225664) (lf 5973352457) (lf 5973352457)) (node (lf 16846266603) (lf 8560181039900245147660) (lf 16846266603) (lf 16846266603)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 1080943082922999824) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513099) (lf 9150666037728258162766) (lf 15906513099) (lf 15906513099)) (node (lf 15906726061) (lf 127553281785876) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 7084324435803647606824) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 12819185706) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 107764085456946) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 878307490117713936) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550665754) (lf 8855364991469339918380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 972892974609006674) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445854497302812229816) (lf 127558113624156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736230924) (lf 131948912214051) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 136347495596084) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 8117450172732132589576) (lf 16443547845) (lf 16443547845)) (node (lf 2056431) (lf 8117540277710028996676) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 9150341751067296202780) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611341) (lf 9298276037806919712880) (lf 15906611341) (lf 15906611341)) (node (lf 7449927759) (lf 8560172037099036901396) (lf 7449927759) (lf 7449927759))) (node (node (lf 11611021453) (lf 3514795) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 1134999473396023336) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 13959299135) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 120958627840056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237127) (lf 1116999920441557020) (lf 1237127) (lf 1237127)) (node (lf 35738222026797) (lf 1116988373152989230) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 16846119099) (lf 7305793459875714990136) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 7084252365015470014480) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 1080963973643927606) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 8560235114981610897478) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 837755296490618908) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 12818939916) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992464) (lf 9002983966861419020308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222791) (lf 3457393) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1116985074618368040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 860290895269298232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 114362363281476) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139157) (lf 117660831105076) (lf 14564139157) (lf 14564139157)) (node (lf 68723570810925) (lf 9298122879135705120814) (lf 68723570810925) (lf 68723570810925)) (node (lf 17181638864) (lf 103363220307976) (lf 17181638864) (lf 17181638864)) (node (lf 139105067245757) (lf 7969876248729490063420) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4362346513) (lf 7895981161854204739600) (lf 4362346513) (lf 4362346513)) (node (lf 7047094343) (lf 9298239979323086733370) (lf 7047094343) (lf 7047094343)) (node (lf 9150666052579048063144) (lf 114358605185036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260685) (lf 9003056057440805912656) (lf 3260685) (lf 3260685)))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049810471) (lf 8855301932278463594524) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 1098983321835044876) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597586640) (lf 101166478721066) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 106115288719529) (lf 6863008545114027376684) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 1098986074036666436) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 127556905664586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 927848738507571264) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 1135009369000722484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 6936804508817045258248) (lf 1925315) (lf 1925315)) (node (lf 9445872510601273245884) (lf 7674737355146901635140) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88859811084653856798556166) (lf 1134986279256490000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098593296392) (lf 9150566950839874437184) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040943787) (lf 8560262104693537964044) (lf 16040943787) (lf 16040943787)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743432) (lf 8855401004873196158992) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15906611403) (lf 1080981565829988436) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 6936777493816350752788) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3539287) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 8855211866882985787432) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 882798991828877354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867109) (lf 118759201898546) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981059645553156114) (lf 1116999919636250640) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 138001394393267) (lf 1116987273641623596) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126020317460381850) (lf 990910671653404760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 134155988795496) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 981902379597906006) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441922744) (lf 1117010363385823284) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 7674737322161552801800) (lf 7047274535) (lf 7047274535)) (node (lf 1958079) (lf 9003002007648207601732) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 6715389547731715719196) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472298791052) (lf 666607518017028104) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175194319) (lf 8117459186528457113620) (lf 16175194319) (lf 16175194319))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716799950966136882) (lf 9150404808059149271080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995510293) (lf 14497079384) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498596) (lf 107764756545596) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642899) (lf 878307491996762156) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 7600923345159537033262) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 7231790284410349322248) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 8560172056890246201400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778267) (lf 8855139796094808195088) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 9298276005921082507318) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 8707908112678497615880) (lf 66528037642281) (lf 66528037642281)) (node (lf 2105585) (lf 8560280150977884684358) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 963856087936040988) (lf 59927477723149) (lf 59927477723149)) (node (lf 113813078204559) (lf 846753702135431180) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107241) (lf 97867675353126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143082815497) (lf 3178869) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 9150566937645734903848) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 909830485197799484) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 127556503011396) (lf 16577650871) (lf 16577650871))) (node (node (lf 118759605059732) (lf 138551552344116) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557187757) (lf 864791188308672564) (lf 106115557187757) (lf 106115557187757)) (node (lf 876647) (lf 114358336749576) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 7969885255928744820796) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11611218053) (lf 9297933711458680799248) (lf 11611218053) (lf 11611218053)) (node (lf 7047012361) (lf 8043708263219759530048) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 134149814779916) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408145) (lf 8560280157574954451026) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 7896134290838605381660) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 882786897200971796) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 111062083518506) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570453523) (lf 3441021) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 7084387488397454164012) (lf 136901614297257) (lf 136901614297257)) (node (lf 2040025) (lf 1044943978019749958) (lf 2040025) (lf 2040025)) (node (lf 136905775456473) (lf 120960238452816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 981890277923356724) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 8560181070686570725444) (lf 1056863) (lf 1056863))) (node (node (lf 96218610196615) (lf 864770298930003984) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175328519692063694914) (lf 963883575726997582) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224444023324234301610) (lf 8707908114877520871436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359007)))) (node (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 9298140877041540218896) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906513093) (lf 1135039055815114836) (lf 15906513093) (lf 15906513093)) (node (lf 139104127590573) (lf 8117396136133673811988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997286160605188) (lf 3473755) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133053390676114) (lf 9150368779262130241576) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995625029) (lf 12819251250) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 134152364916786) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 9150666019036560490540) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 1044956066809110620) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 9002857882564526833714) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 1080983770423492698) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1117024657037197364) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863)) (node (lf 8658067569) (lf 7748542346939895201862) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3326269) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 774704903452196892) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 909801897895477256) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 7748569341049868779540) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239495) (lf 3195245) (lf 3154239495) (lf 3154239495)) (node (lf 31339772796967) (lf 864783493069537320) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 15570108479) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147495) (lf 115461338054716) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 878307492130979886) (lf 10134659209) (lf 10134659209)) (node (lf 68723570860061) (lf 927837186387722286) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 9002677715489687502856) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 9002902921859335503928) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269903) (lf 7084306408210998558736) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 8559955859918876213260) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 9002947967751213940810) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3375433) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 7084369465202851627036) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416623758) (lf 909804096918732812) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389081661512728584) (lf 3375481) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 783720898799976492) (lf 35737953558569) (lf 35737953558569)) (node (lf 972895731106496662) (lf 909834883244310596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66528306077753) (lf 115462009143366) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021037) (lf 1116992771199516724) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 8707773033276978577468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125355869667460) (lf 819734300642934800) (lf 125355869667460) (lf 125355869667460)) (node (lf 7047159877) (lf 1080969471202066496) (lf 7047159877) (lf 7047159877)) (node (lf 7315742795) (lf 7305793435686459179020) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 9003002018643323879512) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 1116978477548601372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 945837291984273428) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 127554758180906) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 7600923344060025405484) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 945866978798223434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 118761349382226) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537050976269) (lf 963883583041880142) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 113255335444532) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 7674692286165279014920) (lf 7852564549) (lf 7852564549)) (node (lf 974959) (lf 7748569367438147846212) (lf 974959) (lf 974959))) (node (node (lf 100617059360903) (lf 9150449830861283524624) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 1135020364117213262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314407980) (lf 101165002326036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p29090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ba873c38121cd43c61d490f0a167178c8595039873640e2827c051209d417e1bc905ea04f0e1481350018b0a4022298c531200109fe1c2827e850b0e141424409874e1022167c383059d0b4e1c182d285ab0e0c16a449187521242194c38106510c8e1c0832286430e041904ffd810a3ff224cc3a90931124e1d4849287830e941e042cd87060b32168c38305a10f0e1d283c2877f0e941df43bb874a0eea1dec3a50779125e1d4849687270dfc1c95117874a445a7c3c2f91f0d43e62c690f8a2571644840503f870640fa894c5830d65449e31c866ca12302b484847f98ff206ea892c19303911f9e45687e70231173e2c185cf224715a4359480791ca201a44ac8af112920ae472882aa24318e4333511f82ce068288ed0a911b516a62d485a10e19446e30286110ae544663cc827b0391445e02d85ab0785445606780cb0041444e009856503bd44462b5801904093e1e1c186cd02620b42722ce0d1d8605fc6e84e2b9c56127425984af1c5138ae72284a9094a38aa722ce4509763e1a24ac3a90929443e2548f88a21b12ec2548f8a8feb213c3fa416182c21c7424184fe875f00dc1d7510b8b42174a884c6350c6615ca883c38302620b32882c1630041238e47288e2a2072f7c5f3848317d942862c990a0a203394c7cb84a71fb143fe3c3878d0ec9125634684949ecf059405181a09ea7388c7b384a71ea543f676d8e13094e3c1a24ac109092943ee1d385f50ae543e601d826703bd0c961c08324a1ef06f40a950f582a643ce0de81a4a1e303fc24b50eda1d643b2877c7890bca1daa876c04f040d43ae2d485a50f312f2e11b8322851b07541464a7f94fe2f2c1988be0a1d30ea407f8494a1cf1c9419250e58bc2074c129904aa0bb1eac82e50e387521252870c13105a5437e1d2859f077d3df67bd8f7d087e3e1286ec5a1040540663298811a032204286dc0bb04e50c9e1c08326a1b30e043928326a1af059c0d350d58bea023412550d38f3a1a6c3a150d1815603a2141c3850505433e2c881e2a19b370c6e482531ba908c60e980770461432e13f86418c8218f42b950c983a601dc11a4fb39f663e441eb8f72901309544044fb387c60f2c7d950c78f760e5a862d0170f95430e3c687850e2543063cf8742a17f39741088ed6a17b04cc27050bb870219fc34183288f8b0e7c2f187c5216542e601690aea16f06f40aa50b5870219fc3418322a167074c03d8234a163098c85250af8afa0eb2404c57d0bc20e6c0e98077005a08d440483ac90af22b442b50ad837a0562855c59300860782854c8ad0fcd429e01d81daa14b00ec0f150a38ec21ad282ac39b030240e482a88590fd321043f450a18086077a84fc78508da36d629a854c9b5736ac6da84a51b1d2ade2d58ab6a13b04440c4509b88ea032422e509986fe1eec1c950978a7a21cc43b88ff11a21f5444980dd035a134284ac7bb0729424e315837d017609c2848c0c701d1423e3d78394a11b1e841c6508b9b96098c75b505180ee414280ac57b2029422640c87dea10f41a43d48798a10b1eec2a7508380f608ca40cc8ed1031420601f81e0a0ff032407342c386f60b0a83ec58703bd41ee0109005052a0b4283cc03b03bd41de80390758042058c0e45073908641c647f88108fdf23d43f7506f82660562836c65320d7406443950698e421c7c2b950678bda1912832c37f072d418e0da80dca0c318ac32941e78c56079c139501d81a6407282fc71d02c20c3a82ec6330f31416e34681090539416606380e4a0af19f42b986c90d6d412e2ae904b0c01415615684bb01e2046a38ac6390cd51c4638a87870e21414e39b8600a0a3009406c8098a09f15942af83bea09b1574825c8bd11da22c2824c5df0bf91f962f082550bf91f0e42a87c30fca0452823c0b7208b06440e4504390a6230646e88c0a07b1ce43544809a07a2022820c8bd0bf940fe36b813d05a1219e433903d91da214281dc13f039140e62bf802f09760eb281bc68b0e5e0a7a81ac6d7027a1382819c0df11e623d43eb503191921f92817c86711da1f2a816c6f10df61e62815c46f205318dc33550278c720a0a812c7230a25408e2c381dc8cdf020405b46038b9a17fe37b87070f31015e02b82068aa7180c2a985fe8cd319a43c4866ea043177c30040f981f603e40e4501f903223b446b501d8c861172140c38505011dbe32184608edb1db43c2876ea01b4034404501b8f06194c47e901991fe232a42dc8ed10cd1efe3df885aa02f23b440450158e721802440c133039121763e188808f831f0442e50138746164c1d750118b26078a3e2c3fb0f8a203a807c60110ce403647688bca0171e7c329480591de2012437cdc904ca375213ec38504f91f163e2886e900723b4401500987460eba40ec81d101b237440647d991a21f62803c13702760082802c139026a0082801c12f025a00821cac37f0729400639181690a253ffe05d80de975719ac2c0866c956f016c103438f86ee0e3a35dc0fd05391ad635d85630d692ac655882e705b20b9455b4ab195622eac16d8ac295630b741748ab09ffb09d41224bbb866a2eea7fdc0fd1ff31a0c14e4ff7837a069a7fac13102b13fce3c483a5074e11827f8c1bf034d3fbe1e483e307be366a7f6cec70c963b127f5c05300ae07227f4c03902453f9e12b82531b85) (ReplayFast.packedGroup 6 0x2e1c0e7806122bd458e8b68b9f08c61194235916281cf06fc073516d973e2ab40f387bb16f61eb45d187890f360cac52d837306de07348b0884b0fb645b48b789ed00c245028b7ca5b16f62ab48b08849119e11ec05785b90ca641843148b2f170e034c074516da2ce296c5bd9161109621942328b8721360fcc2008b9d22d7057c28f85018e3214028b4c86511f1459e23589eca29f2e8c3cf8aeb06da17ec39786510a2a18a48a75165880a023a8b1c9ed170e032405680e88cab0544832464f8caa1dd43275161839a45163d3838e83cf2ab419581e7228a0d9c5bd85390a9a118c23d847908da27b45cf8b8700c2073c3d3915f817a0e3c06f915d8fb6212a8adc0c70501456601a81e0a2af06047075155817a11228a9c5830ba545464678652a29f10045c3514594b6079c556914513da072c299854b0a9a13cc0308b971ffe1f54439846308da11e45c38b9f017a4536314914b8766112a8a2d06b0a66079a89cc84d11a941ae23d854ca0b300d486541e783ce14645d18aad0a96153423184f3172e11e423d846d173e27b45c3879f0b7218a405e83b30ca641ac22544758e6e35820f3c1e708ea416489c836d0702059c55689ed00c24514026803500dd44e619581e716f641644f68ba30f42073c1c7884511b211d41ae8b6d0e361d0c89c85350a9605348558b8f1c1a12ec76a513986562e8c0f38b7b0f422ab482c89ed039e0e3c42288d908ea0d745b6871b0e861a4442488cf00c235740ce9138a0b3416423a514987660fba8a3c04d00dd079e23a8363174641940f3914502a2451a0f3d06505e22d7c556805f214e079a8a3c5350a95451629a8d5ca0b311ec6da447594b62e8c82c8b7b06e60dbc3d081cd08e9450e0af871920bb120c27f4fff88c6037c05e846d170d11d6195838f1092233c42587db1ffe11d44f6914108d6119c82e5141909e037c59780b9017a08dc1408643170d11d655684750a9e153427990a3172e2e3c855913301da03a40a6806501922e1c1de83b31c0a3ba425d8eca88eb118c23f8475173e2e1c2dc86290ca53ffe556805f04c63ffa82cd05920c944fe84180dea27b21cc3ea51218c860a0282cca5b20b22dec1b9832b039a0b5c5d187a1071a2124467912102a2053c35a9139971e2ab4855913322723ffe030913d1ffd448619581cd05ae2e8c3d0838d1092233c42587db108e201c556854f08c644cc1329121227b118c02f806113da039423f80c7173e2cbc2dc9060a243085c23d85af0b7227b45cf884f22422cba89dc59f0ba541661788b5f17462ab4855913320b205440a786b5171e079c89ccd511ac612ec69a41e780c2079c7ff5059974644cc85582f116be0dfc556854f0a96079c35a8b8f08f641640a5803500de076c00a8017009a0d5c0ba8505226f38ac87e50599ab635442578d6283cf118c1bd805f00c227b423f905901ca2e7c59780b90f3e16e4830881103cd44d60a880eca267098c853513181be420c32947f18fb21fc2897c85d10a9446638c84fea1c3070c0ac50c786fe431a3fec8570ff9436e01f90cb8b0e0782026c04b009a0722857c1bb116d423606e865121071f7446a507b817a037a82ecb87173e186c8155055806a076a829c4a51c0541466958d6104aa350a823cdd31e2a095473f4fff81da27b25e5c1090d1a0a7a484c00d002e048a483c7430af61d12482c3852231240e01c904692030e0c83d48ff8706438247ac385219523ce2bd905282c314ec0b048ef8e4241723e2c07b0f8923b61be90da91cb0e145e548dd86ee4232468c39b215d22be0179054915b178c84148a184aa41421cbc7b7072d0a2e0ea828a87230ddc1c8427186fa09c211ac1d3046908ce0e9823287ff0e7c1ff484f839e3ffa162c37b058907c60e881f083db07440f641ef83a207ba0f9c1d103e509ce1be827287f70e7c1fd428f83aa0a3a1c6c37707190e2e1bb838a87130ddc1c443ad87360eb2244c3a109110ed61ce83b4890b0e8424244878742121a280c53b0a01112629f844889fb14ec27e47f7909e1fda426c84f109920f6427883c905b213c4164817909e205a3eec84f0fb906ee45781ba911722bc44547f3915e1fca43cc8af10f1219645788a08fb722bc3ed4841915e2192095c841025520fe420883e8fa721043e947c990821f22410c84110411f4645687d0910722b444148cf91a2233a43bc8d110ed218e468886290272344409488991ca2222412c8e510492246472889090c3239443048d991ea23ca44dc8f51135221e47a8886907323d441c48b391fe22ca3dec8ff0f79226647f8898911b23fc446487391fe21ca41bc8ff106d209e47f88269193232446c48a9919222a2419c8c91065229e46e88a690d7237443547cd91ba1f32418c8ef106120064768800801723b4005487d91da21f23c1c9050f0523f64848782917324043c148b7920e1e0a45ac9030f0522ce47e87828abb22d42ae48b191661572400c8b10ab91ffe45c855c8ffb22dc2ae41bb8ffe06ea3fdc7fd03751fde40081ba8fd71fec0dd47bd8fee06ea095c7eb0255002e3de800aa25b1024226843a861f0de4187431186f20c4227fc53b09fd133629e84cc899f14f426744d18a7a1342223c53f088d112e29f844a87f30e7c1fc43fd873e0ff21fbc39f07ed122e1d0848a875f0e8c1d750ef8f1e)) (q (ReplayFast.packedGroup 6 0x2445568b2f046e39e486c81bf02e605bc1408b9d0c4e18e431e8643173e10245c387a71dd602f41fa90b301ba423480b87db117a234c30085750ca52ab64f68a5b23de2dec0f38fff1d7a0d2c5d1833116da47c404887250f5a2ab45cf8619236d47c60f38fff1d7a296c6e7817f1c0e00fc091816b01fa439a8f7c1e7212947b62c382252101464e3c79192a3d7112c32983d701bd47a6034802102c6047c0d051e78b0e174a7ffc47b1ffd47960b18165004101960328020a3c7112c1e98652a3c31f643fd51df919619428e7c5b900c244c28e5c16721b147063c3878d0ed546e63e988c69fff11e48e08aeb03ce42545bd91b913da47245cf91cb239e14d43d381e71ffe109c8a2832f06922db45d187ad0e4a1daa8e7c1e7212a2dec6e4832f06922db45d191c58a6e435a8e0c479237202d40f3909516f62e7c4f691c9238246e44a98535238a06a47f881a71746059431191cf0ed947763678798a3b71a1c3cc51d9a01210e28ebc7b9072947563188270a3a700fc86751d1807e078a8e7c03f225616443b6811f0d6e008438f81f70ed61e2414151cd805a02728e4c1e7039e46ea8e0c9ed165e02ec5cf81e7212a2dec3d391c915d6472c06e91c123361f5412990712125472e3d391b913da079c0488fff0a6a0e3c86b832f16d947265cf81e7165e42545bd87a7237227b405d91c901ba47043ea85f920e2424c11680b504d547268dc81e7012247245d187ad0a6e069c86b81650c4609ac3b585f3049947265cf81e7212a47145bd51c78e5a0c9a8e2c7a7237227b40f38fff0a6a0e3c86b833316d9470e39185290ed5470605d862b211946fe11b9193037e436285ac34b0f420e3a556c1e7212a2dec3d381cb017618ac8cd91bf211a0d1c198834b0faa1f643ed85f915d62db45d190711092234c39287ad212623b41c886530ece08b410790b5155a076435b51bf817603728dcd1b914b546f6279854aa37327b40f391b9237742545bd51b988f22e7c0e581e70f4e3ffc8a2834706620d2c5758b6d1746188c39287ad236f14cc3b551b58f1e0c9a8d9c15d0e360c428d8c7b70a9946be2f58246a35b163c80451ab8f6e36d28c2c7a123510e5e3dc866c83cf079c1cb87b7230946a61c78745233f236442251859b6a11e40f3517d8242047c010514f90f222da5c7c89109a10d9e279906e83cf0e5c5cf81e706ce27b4056917c86cf079c2358b9e83cf2e7c1cb832b03ce0d9c3d6916d23222dec4f687a7039e3ffc8a241e7872e2e3c4f680ad08f646140f34b8f83ce2e3c0e7918116f52e3e5cf8ba30f3e0e5c29a832b2352093c2fd919f16f60db48a28167108a212446c88cf0ca2453c3bd8b9d0e8a146c5c751a9872e14d45cf8ba30f3e0cac575836316f645147ff854d0f0a1ad45c78ef71dfa146c39b84b5173a3bec7678169082614527ffc849119e212c43c87db1ffd459e88a8280872f0e5c8c89166a31f1e9c8c751918f5a14cc835518d84fa0a0c31e824aa2cf0e5c4f687ad231a459c5cf86172321459e8b3918da31a2e7c8b98396a31b27b41cb87ad065614cc8d4918d16f546a61cb87ad22fe079a8d3c06d01ca46960e18152a2e71eac8b951a3847617da802d00505a5468616b8152a32b0304225518d94b615348b08849119e212c43c87db0f4e07347ffd1a11ffd462e3978516a30f18542b9518580da03b28c1c3b30d8a04a426851418c3619a2072c06d01c9112609882d0872f2e8c52d81e7230a45045cf918b08f21edc0f3832b0c3640ac3358715170e189c3cb8b2f01820e5c5bd87a1039a460c4f6919b071e0244224518388f21edc8358527230d0e5e1cb81e6a283079c8c18ba30f3e461452d832b233e2dec1b781cd232a27b48b0884b108a21243ed886510f21fcc46c88cf2282458c8d08ef70a3e2e743978173231a14545c383f322ab18a48aa51a188da2e1c31480bd08960f5c3295195839a1e7c23d80af01d202e406380c9165e2e1c315919522c217e4224c84b108a219443c87f311b211248b183f3086d467e8c081e6a33b004414e519b817646661c7915d01b9465e394816b052e0ca28cac62b231d464e11b8280a31f458489c8650a30b079c8c289ed231e2e7c3db91910c36462a8c8d02b08ce2e1a8c7d18522cd463620081730a29461623181e7230a2e7c3db906b0a4e461c8c5c37323130dfc1cbc2fb072d461e8ba861b015e19ac33480ed01d218cc2e380c3075e102421a518583ce45f4057918386e646063dd917f85f6419247dc7f511f545f623180e9019211945c3517b83161fc406e517985220b328bbc1c302a945d631b80c9205603a420d845ca0c7418c0c5517388f20fc28b8c5a1040945be8ae838ea2db14dc2a643f18a6615320f3c3f10f6e079a8b1c5190a4e2e745c7815f0e3213fc0c484a90e8544ee31b80c90cda2eac89d845ea2bf16340ee506182d214525cbc62908912d7e03080de87e3079c3c487870f362e7c556832b0f5a1eec5d18b7b22da14d48b185b922be15242738b5f13da073c030838f108e212c42488610fb6233c1f880e10c9e0eac04885f908752d7e29a915f0a9216e4056906111a6235443c884d228a0e2c0d782d705be2d7c279813105a62e5c8a68b870192117c83f80510b560f02830c64f0ca641842fd8629165e2bac5c380d321a1457e23d846d13da) (ReplayFast.packedGroup 6 0x1ce465141eb901e07441c1838506fe2cc45be8b6112aa07ac170880111ae1a8a619d2b518e60e041c182990536158c077926718de4b0c62c928f194a30cc8588c3b196930ce62a8223044a30cc1f18c68987717e43c8878b0ece33ac6678223044a30ec1f18cda99d712ec017838106fe0ad439c903d16de2df446d8331254931be6378cc4999b096c9394c6fa502313a62ccc6f0afe15ec62c928119d531be1c08383199a15f49418c6f250234a22fec3ad208617f2962c85720714b0e1c0838325054aee0228062a07b12a4339903c999b0a1c66652b587020e0c90352a18dbe1a9a479c5e111e532a603c85e3195133de03c8ca989f60ff2644c3c91951203e644928d19491f4640787d124f9322664492b518724aec64492a107c60f2c67b52c18d02438a95fc22102b14af60e28158a5770e0c6448385043a437295cc7010b994ade12e9288a56b086c92b52b385be2ec2958c6df01414abe2b686b299df1a048744ccd87020e0c677928319994ab603b8098a5570e041c292a98bea023412652a78bc22002952d0a902354a8e2f183faa5430e0c1c2929f8b56016c104529da392062294dc4d3253301441e0529780f6178c1fe529580f20272949c85707594a4634086b0a51f0e041c1900182121a34150404180824002939c381070a49ca946c04320254a2e0219008a5130e041c291ae8fcf19d407887e705c6447608c911d0d4d4a1e23e80e8a50b07140a952838d060a6a940c58d04ce429293fc33116dd49f603b809ca4f701048d652798eba1ad293bc6810eba1ae293aca51149e0ccc52e527381020912938c5b5014149be1708b62a4db134c874526b89a649a62cf83c08fcf0a343f3881ea4cf0e041c1829b0532158c00881e0a4cb010480452638b1e0eba930caa905be2dca92fc585075d497634090f0a4b700d492cc59103c1495e1c183850403013c10052558c561942929c473247d49461a288dca49f0de438d88b2a41306fc904524d8f4e46660e79198a4971ec42e58666a3b71a2c8ed4b9d804244545ce52498f6e11fc2a652478266152c3c384e2a48b1b0427686e4a48718ac2358652a48311fc91fc7b70a9d48f60998154a4771e1c3c98666a47305cc3978512a46f1ecc38752358186031401052338f66152a032c06900c90fc63d683f0a2bb45741c8523182ba1c6c187522d8a661eb4311835f0ed50d8e1b18394a3671b1409482c485fb0bf4916422f86a608bc8d9483b905620ea917cee507963b5a916c7b520c948ae3148650a45304f427252278d821ba2081c10702060722912c38102ce0722911c167064d4886910846708d6303a910ca2108ca2822142c1f50509487e32180d308bd45960b280cd22c946ee09491baa43b22cc421838ea43717ac12451cb86c2472a90cc5390ed5485e0b390e693e70b644f951df8d061ada84ec15f0a3a42722ebc8b323bd17562ea855f0bad418e0e587db0fe6418a90ac4090871484e06781ff050547868f080dca42301140f851e38c86478a907c7190e89483609a82cca41702d41ae90d6a41302d40d0505f8512417a903c0fd0531481609e84e2a40704cc27151efa22a0a0a288c3a9074e14428f4c1c30501478e0698282a3771b1416151b7a03a43544a94171880e05c428a51638c521f543ed887311a6478a5bdc40116f542363cf81cb0bf602548464b8f971e21d2857c1290d8a42ba89ec16d039144860a9805f01bd43463dd854ca13744f406f4b7b8f0a1e2428a81bf08b90bbe17790650f0e1e245bd4ba391f6062a5cfc039016d2e7611c8280970f06fc28a4aeb83ea09fc13e879315d52dee0fa828315d7070c1694a5b8b56016c1e049ed8216056a4a9c0d32241079e3e988588143079c050846315d646c20f3cb9f12a627b4050846316f62e1c52d8aeb0a92079c056907f029a06a25bdc46501412bae29a8a5a955b00cc026802094b7296c8f78b7b0142118c5568aeb0a9a1eb45d1834b0f6e2e7c3c481e71d86028428f8b9d08ca2e1c200909a955b2bac8c88aaca12306fc0754b6d8b4e0f02556ca5b23de2dec0e68aad17452bae5758b6d13da028423181e712a62e7c3d586170ed61db43c7871f0cca3ffe2c186b696db14cc575cba313da2bac050846312a646c45cf4aeb94b647bc5bd81cd155b42d442288d910961fcc43287a10696458a4a9c46b014102ae0988156815305a429581a681432ab48dd8fff03ce254c6588ebd01562bac8488b7b06920cbc5d18b6d02ce1c9419290d921a2028405491b70492031c07581c9009a040401050d182ce03b4074804d018647a2848c0ab15d6079c7ff8ebd155a46ec84791d7072a2e8c5cf8785067a17ec5b68efb02ce0c9c2f580ad2122092406180e88157079c8dd8aad01563ffc8688953018a030c8f480eca40315842b686b6a3ff16440ee51fd83b607740078561049146ee8dd9191155946ee8dd8ba2a3f7161c85251f9806a47de2c681e2a377296c0f391f7069646ea8fbcfff03ce3af28fac48309f947ce1789098a3e30e3c0c591c98fe6212a597c0bd01b92ab655691ef165e2dea8dbc56121492cbe7ff8aeb03ce3af41a38a5b069245b45d14aada3de2ab405a8b7b1ffe2cbc8b6c7ad22d92cbe7ff81e71d7a2e8c1998b6d0a6a435a556ca5b049e47bc5bd89ed23923ffc0f38ebd06960cc45d18b6d23e2))) (q (q (ReplayFast.packedGroup 6 0x4ef60b9816b092d4eee09e82d290bf112c439885e9bef163c21c4de989e21c4a420c84111a537966fb8de5079237a27ddc9eb08ce2e126dbcdb71f320f2c7dd52d78b324b5a9dcc46b08ca272a9cec10527394ede0e6834b11b94ed644d8844835711ec074418f82be2e8c907418d831a06ac0c753b3877e033c13e49f193e20b744f053b1833e0dca55acab505b22aaa9d7c24306d94e5e03f9396a75b2f2c16a53ab844641529d4c52d0ec94e9e02d82048103032c04053a5871a4e8e41086eca6431a6c9904fef9b5e3fbc6c64319837e0c6413e53a19b4236e41e48d94a73f016426c83c0a73b0c5414f539b97be2fb428d8bf2a7171e3c3c4938a9b2f38bc6cb8e54a71f1e7434d86e8a5f3003497c4af5a71e2bd416c8b08a73321e44745397832e02da9cac5410ec92a5636084ed15294e4e2799202952b0ecc8a484d1111a217a548ca9515210c6618c808923194e4618c824a952b0ecc54a538f85ba0b9c5784e4d9fc239341568f288103020413e538d876613429c5c5330ec93de61eb83e31ef14e2601a806d03b54e1e00d80b6a70b07d4169538383ea4b6a04fc35115d1026e04f800101351ff63fe9038a703014486f537f91c623329bec69b05ce3cb257ed37d068a0cb457e537d95ee0ce4585537b80a20efa9bcc67526ef03c4147537588a241ca9b9c03f03b54cee078933a858f0b1c99692c8a64b09dc12351eb88d647aa3f3c2b30fcd458e2329162920315c448052a18aee4a826cec1cf1b394c8e03b9324a57715f49915257841a4aea8cdc1cf233545d623e9174a1db495c87653578b364d5a9a8c10526a14dc601683aca04315f4810514d88ca45328a1c51d228508ce12a8232a6cb08849b2536f8f7241920fdc13903f54b1e10892c6a5b704c496d524789e6491a918c33f246148b6392922ca16b073485a50b9873642e2456c1d311593f7601a8fdca68f11b49a3536d837e03a29b5c36d06e6059c194423380ee17841195369807e0674091536781f2048a902c6d724094d962c1870122154d8e2cd859d0f314d8636182c2a6bf161c115507d846e4b827eec22720f93f067e08fdd09f63f4a2b5c56b0aca17329aec0590779366e6cd83dd07a23dca6cdcd9b078a36329adc1bd03454d662f68408a6af17942c08572a0e7168c1df4fa78f2e1e4c09d84e31edf01540e441fb83f60b4a6cec38920e623b2062c0c50391365e25a84bb1ca1361e6c38d971f4e0f5c6ce4d979b0e365c6c483cf1b21361e6c38fa71ede36726c3cd971b0d3dbe7d383e91edd36766ce8f829f4f0f747d35355a6aa0f241e28fcea6ab3ef41ed8fa8a6a7165c0f74fa787c60f2c7d34d9d87d20f447bb4d979b3a36941e48d969b3b0f6c1e28d9ca0b3089c82c535183824d3e8ed829ea69b03240e4487f914e21fa8f5c629017a212c42487db10f2233c8f5534ba14e08949408668a11f0d9484753498c7615ca9a3c52716f72dec2a65345817a11a4314844aa6871eec2a553418f6a4b7a99fd00302a54cf610c92eaa67719d414653398d061aca99bc21b00dd4cd62c886b6a4c349845ad52d3801e078a67bc4fb25a633da003c007022932562c88c94a66703f40914b9f83322e7a958c2b325614cc625486a6a65f086c92d532d802e0a72995c08104914ca633d859520954a9e0e98575254d4c9e14e8328a64b09440c2809ca64700b41cd85e104aa074c458880120961f34428927d0a4242e2990c69d183d4c7e12792e483cf0eb40f3809ca63b17ac125531b8b16402298cc5eb0c494c5e341931581fa0a7a989c22322b14c462c8930f806a078a986c25524fa079c468530b8dca238c45a530991221faa983c86711a14c1613192f6a60703cc1598118a60315a414e52ff84ca078a479c25511e512662b6849898ab315442c52fd811a17d420452fb8d060a7a97cc015016d4bde2c890a4a3ab03048ea52f58f4e18a40e7846925e70e448a8d15110914bc62c69080a5df03fc24952ed8b1a4562975c26522bd4ba61528118a5cf0994972c58d23a14b8e02883bc8a6f1eb429b854aa5c31cbc0b98326a3531e8438c91a88bfb15f42fe51ab88f246aa96fc2ff20c94b763d88712a5b70bd4169508981e219d4156811921120a3a96cc10321c541ae3d9906aa5af01240f752d58e12174a969c55b09151f3e81887cea5a31fa408a48839106207a967c7230a1d4b3603c8098a59705240e443fb80f2177c1fd50c98bc2095486452c9858e081a963c59724214b16163829ca4531b5c914500f80f2177c80783faa38b0d848e252a5847a05bc19052938f4a0e3441086e88f7b42d43de8842a51f1c1485152778b061a0438086b6a3e307348f8526781ee19ec24550438b121ae281ec071049934a6078811299d700241474cdb8bc21802634cc690d71333e1998ae49933162493b4c958e0a1ada475c7050d69208642688ea8fff0a3c41087fe99271e941c84c6f86de31a6398860098b30ab42bf802f18b221641d64c5981e231563f4811898774a4c46d4c3381fe3fa2598c38107060dfc5aa8b57066229322acc55905192556017811a8d474b14462860083d74b0c664838107060a6c2b181eb2162313a0f5d2b5258631bc1c18381053615b41c28299003609346198c730ce203bc2fc8c59251e1e443c5876703d6325464c8ceb192507ae15985e103d6) (ReplayFast.packedGroup 6 0x52fe2cd8644a957013c2d250fd8a46229e45388529cab3f6c2538e54a0a752ac82990fc83bf16340ef54bda97a384c25a8e02a97b12e425b8edaa9770b8455954b989de13b460b54b79a9a3ac41088e58a96b34ac1f08dcaa967168c2288644a963368c6c05139a2724512a57ceb129133a8c1f18d4c9a5f34bc1e48d329f7b0f8c1e58fbca54716ec2dc8c1ca27344e4a444e1d80f64a8a6c5ce1b1c42129470e45a58b4a081269fcd3f0976129c7a14d3f9e7212a47984d3b9b1634dc69d84a51a7d362e6c584bb094e36b26c5cd950952362a705cf0d0976382aa56cedb1da612cc70154aba1fa12a425d8ed0a95352ac76794a91aa152aea4b94a9078a354aa4bd4971aad52a61e883dd1d95366ea538d9a9dc33b8476983cb1ab5529ea5383e707b23542a53cd57294b0f84767549ba9363bd2a51d4a3132613a44cd54a389da13bc4c554738b6e51caa50c5b922a1398e6ad8f090422398aa4fc59b293b16042e8522fa45e505e6ab8ef907c63b3a917d22f07b60fa46a8522f9abe0f7476b4f61a82e4244075934d28713d367a68d5f1aa60f246a84f4da45e0f5c1f18eca9aff3d346c18d7b07b635fa7a6cf6107d20f8c7a64f619ea20f747b0549b9ab60f74769506788aa419aa4cd00302b1369e3468da6a0ff11c483f549787963b72a4acea31d4a0f2c6a64ee79db23b9c1e58d60a927524ca4a8ee5078e3b5aa4ac3d307be3b2aa49cee11da60f2478454919abe0f8476b5487a922521c76b83c51dc952467678edd07923be28b0ce7104aa3b1a7f3c2511fce3a028a8c7a722a24582a39c7a528e60e42a47c103092552362da865282771e4c2d1813b2889391e72384a51c59522e3d38390a9131e9c3285053a0a63822a43c3cf07b63b2aa42cead1e121b7c7864de78796379aa41d1392289520636084cca8ff02bc21a547d8e32057c28f84fea8f702bc0d5547981fe1a3aa3bc345065a2f42a2ac7890f2613cca2a5475853a15c480153618446055a047c1bd0386023c801483d86f21b0c16e828911fa20b441e830fa6c206cc187547390421baaa36c3b309da51b4913547190424e3aa37ca0106a22782a36d399232951ae2769450a8d30cdc19c8a72a0c314ac8304bc1868a0ce45e054678d361e740e782e724a251964109226a8c713cc0ab546196fa0b745d6545f8f1e1e2413382630ecd1fc63f880da9b4f042424b49f39f0a3ea41e58da693e30fc435a45998b3227c44ff45998b320b9c17089de8b3327cc050404980921662a2ec69b0d3a284aa2dd45b068a0d2c4d6545b93760d0c4f74a6b88ce29aaa2cc7a317bd515e3d287a313f9513629e944ca8ab4e4c228854ea8a70734a2954418cae5102a29c3431f01514679d8f4507923cca9e0c1012781513e1448f1ca89b1b0434d924f11be4912a25c7a50719512635b8764a74b032422d4fa394ce2de45df833714dd3e063d293a49b47368c1ef83eb1af5368e7a883e11b0536067b48f4f07c636026cdcd9b1b463e041e58fa29f97368c7c083e31f95511e00d829ea88b168c1dd42a985523c7278dcf2d1c320ab478d543183f62402534c32d06860d145344be997d213b4a185443815e03b2a20c58128114df61a2937ca39347240c34a6794ce29641988b6a94cf0d0c1968a66a87f0d0c1a28a84a85f1e5c3c78789285d50f67cb8fe307923ee26d9c5b51b663edc1e58f94a87701fc03e81c8a7871e5c13b8279278550e602a83be9fdf1b041d98fef09a150de2f78248a86b0a248dd5433811207227d3c7890f2613cc9c98fa70a9550c62748be097d32fa42778bdc9f4f168c7d3542fa1d60822a16c46307e150464bd896f12e625c449189630f3a1a6429f86c1282150ae00681e2a8530a7c16a4d3187c634c2a13c3a92472268aa12c5ef048d463600a80cf2319508e01d866ea13b0d0c84e542189ee49029cac78f0f1219649ca53c78c6a18dc3c4879309e64e4c2a58fa7a78e3e9a9e4c1cd06860e329aad3552791507e0e6834b11ba2084a01541d8ad215b4322541ba0f2077c01a80eca833506451a833115c550661a1832d1471505e0e180eaa82b070c07448fb8a4223eaa09c5e50c495046927871b067e503e4788742a81b14f48a187192817226c45c54098b3617329a4c0c1229918fe31f9348a80f149c58e5405948a0d2c59054038f3a1a6437454018d5a1d929ffc351147541d68019074a7fb04a49c653fb83ee017209dc4e109ba04ec1df53f987520e9426e53f787521a342b953f590f245329f9c5270a1d4fc623393ef817a2102377c6810d6d1bae37787730dd53e9e9bd83bb077e48f400b8fa7032a048a9f6c4f706024b729f5c16903454fa634c8742a7bb184c9ee53e781aa07229f2c52d0a294f8e34f811109814f860888e3aa7bf021412453dd88fa19a29edcfcb1f020f247d153d9818221060948840a7af1c640af88fb8e8623ec0c453d58d3e02823a0c8e311b21a6c3a0484187661b144205355a6aa3e6c1e78f7aa7a71a6c34c8ae686231dc418853d18c264f3e23c8668a79b006c00b80d4a79704a42675149810246325c7c2f30e191d063a087790dd121065c7844a8c9b11943d185b509da19344209148a7934d547c253c7801a0efa9e2c5150a1e05b48714fef8372112a7d9cfb31fdd4f0e18c81c8a78304140e453bf8aca4cfa2ccc5990769)) (q (ReplayFast.packedGroup 6 0x2c4c20a45998eea2be40598199140e06bc0a194f5230213cc27b84e7015a02440508a2113de255c5cc86c10b322e2423684148b3311ac05e8598944314d45108f131d921cf49408f18944302843d180b5015a02448d593d30d3227945b9894d08d6073c1a48aff23362c123bacaf90166066450391ab1c9a1dd49908b8d0d322e82503c53507e2109c3b64775a35606bc27b94f523022be427980b5015a02445f88a21163e028450383410ee939360d780b3029a053c0a1819915f253d48c084f7016a02b405291ab19923b244818f811c9a2c7c1a080a09f0325dc8be805326be4742726caf9035e02cc0a78eb5199246ac2798a0705ce10f45ca94fd07663ba2070c2e70d3a3ad2059c0b315f2404c0704e0b8ad21ada679c5830b9a15a47ff49f593ea27f44fc89ff0c521b04a2b85b50dca23a4614c895181f21e47f74bbb8b124abc3124b13874e0e8c2b785650c4a10c2503d1ab0a6a2c4c2a68789140e0e9c1d2845913052c4e0d784f70a6a46ac23684270842303c0708199029e1db45c2937d1821281e0d784f309ee139c05691ab22da10545038c03181e3044a338b84882b14d42a6878b0f1202940599003035e13cc05a80ad082a038448180d122f9105680484150abe333c22c4775817a073c233919901ba1dd43d287d5185221cc8a54b118d021242586d3f511a52c267678ef7096e381a581c2e717192be605a92f695cf15a42e64a95a95227462cf85cc81c353d48c081af09e613dc27380b5015a14d48d580e108c615348b6879b13a22a544fb89cd14260d245814a95835e53d48c091ab13a20384231916d09e613dc2738a9508d6307460b8c1f28ce2e3254ac46b17bd0386a7a9181035e13dc29a91ab01c252f4504ca090f4e1e9460e4a09a8b2273a070d4f5230202d429a80e1065606940b394bd14122a54573832d15f12a561a0832f16c928265808bbb16e5275e2da86ec81c3275c0d784f309ee139ca7a80b5015a029405980910a6a46aca5e8b032332466c05e81cf01720e3c4258b050fb60384504805f02924efc8524a09816a02940598a0912fa2a52582cb2b16922d0c5a382e70d8216d47c04b0393ca283c5088a0b05ce16d436086ed10420e2a57fc0b5015a029405980912356282454a80b9233227945078a111416280c17385b50d8245349cc86ec952b0e1491281c9152a45224ebd4f5230202d405680a5016614d44eb94bd12e227dc80180bb017a2ce45048bd2952b07dc88249d78a6a02b40d784f729ea46044e784f309ce0244a5e89d6941311b40699225236d275e8d58bdd16e627dc5ef86c10b322f4c236916d1dfa1a6c5f14599876616624e8c5352979273ea5e8be0845339547cd41afa9ea0294059853523564d0c2a585490a6e1e143c587b308c611b4210841120c206bc1d29003045201448be93609397531c70594ac84530e9405280b3200653ec114805522f906be3c39203035e243405280b329320894a49490d8ad6528c7d94229814a53540aa41af8f0e480c3c5879b015a02940599505035e08a22ccd097229908a6033805f012208a4a8081c90656400c486894b139e4662114d5072a0506be05a80ad0122272c0d7832b06820d3c19a950102ce2f0a0d7c06700be02b405280b3012206bc1148131027e0514a3a90030aca15c42b586b90b3246645f48e4d12f216d44bb45998b32245ca35891284530294a6a81c902ae065c11494ce835f06bc0dc89cf13a2275c4fe8a0113f227fc2fd86290c99275e4eb8a21144617ec314913893af0b9c1c688471092224446789d51432285c2fd922a93ab1b04276938c93a3281450389f514121b0427685b505ce3e024e7c1af017a273c8b780e0939f25bc83a49cb80be2c144e881b9139602f45868aff16262c4427694669397272c4e989d5139e16d454a49d196060ddc8cc89cb13a627544e889cf13ae14fc314914d0e321b048a74b0586562bf40b3950096072c0c5838aff160a2c2c584853d0d820ecc2768629229a1c64679914eaa0b019c0e195052a0f08a4a49550582ae45f42b59492aa0706f40c88156aa0340ec0d254ff8ad250e2a7ec0a526ba0ef402a94d4a9f748f49ae8154a97b52f476a8f1309763832a7cc4b71da153de2af85670c4911d66b184751ab953d605a80b303b553ce037804b00a2117a926c46924994dfe9bf8652a9e318a49f85475825a04c4a3a4ccf8782015422e4ae395fa2b8c6678aeca9df014403754ed9daa0f8c6ae54eb959e16d45664c89994a322466054e99e063b5c2538e0ea8e70baca3953a3a7460e42a73ced51e02129c70654e586d2538e311876c831f072c1a98095031d53862f38624a9bf18a42328652a75b1e3c3c28666827b04f49029035274e4eb2a6ec5c10b8e41a2a6dc4f70f66153a08ec7b10cd9045e08e8003022d53665c68b7313ca4bd45bf54d78b3e1742a6ac0b5015a240aa69c59b2571455e0c081851c0138ce8ab8dd29c4f389c1e48e32a9970e94a6554d19e1e3b8c1e48ed4a99f3adc76283c91d71495e0139256a32b18c48ca53258bde4c929ddc6d727754e9e2d593a6a42f0d8490b47ff83aa1ffa8e7c46b239d53367588ea307923a92a4fc657293d532e2d185728dc3521437086e31e2d532601a81dea98f52b425784b11c25531610a8807108d530e4cc899f09062642a60c05120e5) (ReplayFast.packedGroup 6 0x48940e4816902ca2d3c11d890d16d227d45a68b27081209745b349f594b60a0c3219444921b0e941d1856b1e9907de29a8b5311aa273c090811f063202cc8d593430a96152429b87870f1211b45d381f702b242b47fb890d074600744fa490d82b204bca4c8b9d275d07de1418141121a2da490981f706052e9e0df8ff1019644541d189f5944214444fa4b538f6613dc2a548d5939e048408f853523562d4c0a7854b0f120a0488a83a511a92d4e18c853516a6152c0ac878923d12d4e4e7814316a6048408f838501662e9c0f085650c424454892826a974f2d4c8d581d9174e15ac2e6821d0ad223d25d3c9cf02422d4c0ec900906320d9c1158b9394b63d325b4c121023e0e1488a8b6896a7273c090811f06320e145a98143029e47440ed85650b0e08ac88a81f716d307240b2917c96a7273c090811f016614d48d5854b0a6e1e245109166939f273c32185350166068c0b2816926b20c649ad8153037e06a45a9827d04324cf45b3d0ab08712d4e4e7853501664d6c0d482592785273e29a80b3034605940b381bf03520a044e78259169f435412585610bd647624e7c53501664d6c18c81530346059c0b281bf05060a040068b4f216e13dc0d48b3b139d2d3e3dd836322fe0bc41258567040d2d36236921e967714d43d68369049615842b6860b14131c84a2449cf8a6a02cc0d181bf0502059c0d4825906d90c661c28319027e273c0b280cb0391273e29a8319029a1524236854b0f661e243c38121023e46ac1d793f925c623562b586518746524a1d7c021222a013c1414319816614d48d581a9034606fc0b4816503562d3c6da854b08da13dc279815120ca0c64328828104c208ec20483ae8ca34d6413283ae845308a48868d96875f10e42c983ae8c9b16d4555431982d2058c249815102ca059c0df81a906322d34027828126b2193457c8439006e0082326c627009e118c0d4841f28824cdc2fc92e30656017c035836d0ebe414c59d94cd0c9a2f7c1758c1c8c9b282432888d5109a1934175883d142119364e78bdd0c9a2f4a59dcabf13822cec5664b4f816614d40d181bf035605940b4816726b606a43c482830502013c5a7854902ae11b410f806f006e27d486a824b0bd610e24fac26113e92d3e3c484f30a8a2d3452d82610476117c2048436969b435412585eb0ac20ebc21c4b41834e05942044b3d9f7611ac23289e29677073c89c4b37a1fe1d949c585ad20d12c9e03393fa95f30e9c1d18438943718a49f74a178ac248524fac23b24291bae27686ea93bb2d0420a84ed09de30620b8c5350a9211ec236854b0f161e143c38881272642f4a1c80550ad203540b890f091971ad405089f513ba2e844f78b7d11962e224eec4ef0d3227747b58b7706662da24facb8d0b6a53624eec69909de146c7ef490d874a0e8c9fc890c919716d497a483d839e0e3a1c5c4e709ee13cc20a838b0f3a2cf44658b2716ea20f45bc48cb8f3a1bac46589dd140e2ca2465c6c10a7a0ddc3ce883d13d62dac5c281cf0e3618c490e483d8b6a18ac9bf92448dd72e544f38b4f17010e2e27384f709e610543ce869b107a0b9c1c5884711c6489c9c786eb0d7a1dfc36185b517662d3450b92db03ca367241ec69b13ea20f44ee8b37167520f63ce80bb14362f9c5ea8bbd0b6a18ac408853f0e36490c0f2883d11962e9c92786bd25b5286e1be879d0a7a1b0459b8bd9177e18c41d9871b229e465220acaf91682105450d8c1117e630ac99086310f4a0b9ca364a1b8f4618ac57f88d5109a286c5ed82e70715286e2da8a0714322fac17392f481af13cc27b84e70152069c0d48163029e053424986b514362d0406b841597122e645038ba081af035c5a9832d08292d4e5e78bcd140e2f1a06bc0d7082b10545ed8a0717d5035e3d282e71e5a37646b7838b0d3a4c84a2e80d723d62ffa5a0c0a117a2288c5fa8c13185e0cb4591c1cf1681286e35a8a1b01422f045a8869f164637746c28bef181630b450e80d716831e9c5a04b51983a2f845088bfd0f3e2d3e0e78b41a3d60e3a591c69f1681286e35a8b3d14364df420a8b3716462f9259bc5b50f3a281c5dc8b370c565132591cbdd177a146c19c8f6c94372cf45918a1b0a363f647b6848316ce0ccc5ba4a1b94362e0c5038b929683146c7b64415882a2f7a50dcbed1846286ca338b9a902318ac139881115fd2cf634c869b16472e345bf8a071715277659e89dd169a519c5964b059f8e3f8c27d8fda95ff1e8ca464af996a22d4c5a08a07169d28861d383a30ade15943128438940f18a43d185b50ca623344698891181d240e8ae80dc8eeb04c40a9459988da407220ad10317e64e6c34c8fd8835f389c72040e19f2a128c7c540b3835e02cc0a1819915f253d48c084f7016a02b405280910a6a1dd42cc80e10f3e240c34f869b17c2284458b834908d61052481cf131d921cf49728f1881c316643ba8af90166066450381af028653d48c084f7016a02b4052809101c22c8c5118bf5068211ac3d384159946466405c890281c3166457c80b30332281c0d7814f29ea460405680e128ba28041738eb481c31dd42da87a30b322be40598199140e06bc0a794f5230213cc048846b082a038431480bd0ca6234c3ed887901ba45340e78bea81c32f6c0708bfe882b2be40598199140e02d429a91ab08da)))) (q (q (q (ReplayFast.packedGroup 6 0x16c5dc45c58b8a16fc2b94bbd9d0a3a1c1eb8d44977316ac1df4b5f8c72409c5af827e97670f1c6a94ba7890213fa4abcba7132a26a434e8956974f2d9c4c9869b12992d9e34c93d48d0b1a24342879896bf032c1254b51844a408a5a7c5a1040d2d0633f867d0f312cee0e787a528ca0e4257cc1cb06a602540c54a218b221ae250bc7250651282638c851b0e7d27760e78349071d24360e7846716bd23563d6903f09e640d42a585291b4d232e2c085cc8f371b2436385728dd711ac3d3884f2106490a328c7b122361b1c356870c882b073c20a453786564252298c1310d9a3e1c17c8157262e48da23ac1cf017a1e9c31484692261117e17c88fe886f4b3481783fa882b457406f43b98d9a4e0a0d5c4730c6e1edc33641718f521d920b2c6cb05fe04cc901836702ae00cca7741638efe194a0a4c6cb09c504f61a591f0816718ac05d91ce80bb10dc6ad8f0907c63b4a00cc535235602cc5a980190356017409984f3248e05c491293430a96152429b83a5038205a40b2878708da138409e83b905ae10540a48121032643c42b485630b9a40245e58163086f52441f583df1aa110561d2805100d641da1dcc36700d6117a09ec53500ba13cc2a58787268600640999225248e02cc0d581f716a604f4181836702ae0484a7740d782a2524a054c5e9081101761dc80b3003214d45a991ab00ba0fc429b87ad015206a40d183690382035c20f87530c3a069c1c581e3006a3d321c5c3bb288a0c662d38798834f4d8c2e640d78a6a02cc5a980190772017429b87ad0152068c0b28169034e102406b41a78ac215b450440d791aa010c21c40a9828602a40d381c906d21e448e992e50ec902a60b481650326035c31180a881af1dac3b687210e3e10246fb86b68153474c972876c80bb0ee400c80b30a6a017420a80d7071610dc2a2836d0152069c0d4816502420c621c5c5350166006402e91ab14420e2c0a4812123a20ee42af83bb0b0e404ca49438b806a0e2c0ed845f80ce479218cc319081215842f490090875035e20a91ab0a6a02cc02e83b9003206ac0fb8db50a96118c21b836d01ad10de0b392250286068a20ac05d077202cc29a87bb212a45fc29881a302d205940ee92eb2156285a02ec05d06c71eec1b1440781b2375a201c223215501761dc8019016614d402e803520260e2c0b4816508064bb450b9158880714d4059801900ba0e2c0b49059006a0ee4971920b035607dc8d5806723ca100c57c846304ca035c328438b834640ec0a6878b0a95017629a920b077202cc00c81ab03ee2d4c8d5805d0baa08942c381d70b9a40242cf8407071602a406b846308050e2e29a920b016600640d581f723560cac132843b08c60e2a203cb530a9615240ac879b08c63fdc19584151dc101761dc805d2156101c00683bd1e99101e85581e10abe0eec486405d803202cc29a81d903ae402402e80a902d209940d185110872101c80181c90f16203c2a581e50dd501760eb81d9201214d490583b9016600640d581f72356017452d94930806118c06b832b04ca0e2a201c1d703b2402418c843b0bd209945a0405d83ae0764804853524160ee4059801903562d4c8d5822b05ae0bd402e854b0f1605240a092070392064c0b18be91b46232c1a29477065a13b45e641638d6a232c6c08f0d05563a5a0a4d0b7034501760a781490352068c132816502c62be421c84090042159c1dd805c877302cc00c853516a646ac9a3909f08da43442a6916d0a921e1c3c48ff308be117452d8403086e003400b812f00a20ee4249922508ea404c21d858d04ca17340f081a90dd7053c11544758d6a0db40d4814f05a6481c347857326be076a21bc46d003214d42a6878908ba10147f9845f016645f40d181630042100c0b381a922da43449a3836d04ca010c89640198a6a02cc0df81a30242006423680cd01a20c641d3917c82e302cc29a81a303ee13cc0b8441597d21ad44ee8415086e3ba41e38eda886f1a6c34f8b50882b1bac05040198a6a02cc0df81a30032021c7f8841525ce10e220ac535016606fc0d1812120250c6621b931b0865006629a80b3037e068c18c81f701aa015400c4319816614d423d8549029a03b200cc535016606fc0d1812103862d4c8d5804b003205648098f4d018b08942ea4019838606fc0e380c5009614d405981a31fe200641b483190a62048419581f723560994809843b08c624340f0838b89ce491c5a986b507161054050847516a21a7c7748b3787963b6a486c5871e99006618c8535016606fc0d185311fe207dc1b6919101aa015400c4531a686053c863401980a606fc00c8535063202cc0d18ff106da14c497285350166068c09088d58872164c8ec45318f5a0fc429a92470166068c5a991ab081e14c420485670ac215b42e686b7166d14c6298872319de1d9218cc3190a6a02cc0df81a31fe246ac1ae91c514422354486840924721cbc194917d092a0154923490d8a6a02cc0df81a30242404c48649cf89da281a486c535016606fc0d18ff106ba4b9421c48d58ac2474218cc535016606fc0d181211fe207dc18c835d27be486c2b085f523b10c66122824d255209842b091d883ef14d45a980b32356273c08f812111aa07dc7f880cb01a62e9c8e28b3a83ef273c0fb814309e614d45a988d502420c641c280b32356) (ReplayFast.packedGroup 6 0x146423c85f90c3624dc0c7879d29b625e29f3d1ab08f200741d18013074e10c4219861b016d4f66088869f11f508a62b8801f0aca0e8c00983a902461adc11441f7921e07dc02f93af12de25dc3148469017a0e8c1d283a927aa25ec3cf8f4d0b5e15ac329914f11a64fd44b953d5874a1eb4299854b248e2d4c2738973140e25e20fbc90f03ee25da9e9d14d12e507de9d7896f0c5211a405e81f701be1f543ed887311a6453457f897312f24f0e36584f127f107de0e581f712452dee1d383a90e462dea297c52f02d14ebe32193aea77f258c38c8c1512e94ebe1d283a701a611827e8c3a307523f42716c3a3075238dc7c484a91c5938de1d283a927360f247d684a71c6d4e6e7eb84a71ca13f467e88f8f094a3f7a9ccc63708b105a60b485109b1f0e8c1d28f951b1e0f5c7ba538f874a0e9c313862908c225f29c5c46f08b14d861d283a7017602f49b0537fa35602d42138b128edf034c3b7537d92b648a44c5536192fa1dbc4a14f2da5f62f2c08290248b7f157c2b485bf1e594d2e38c91430f3a1a6444c940ea67b1a24248533785f202aa93fc34b224929a68928a6924fd4cae3dc930385e2419297fc46f17711d668a78bcb1f0d141e3cc850725e91d463ac87510f314bd63428496a23f0d7488f46d78b4e1b5c94c447789e64212064c0c908ee03a2957c4f70f661c2c8e28712a543169c3659298a53718dca6045e58bca179c3cc528ba8764f9a8c3c639230d4a1e2c486810d7149d6310860f0ae5493e3c39064a49b1ea438952438ac24aba91cc109206948ae3408496a43f1e4c3c48712a43b1ab4357857285e71ed4179521586a22f0a905c259219d47a63b08a20a3b309649d551c58446496a8cfd1d30e21462e36584e0a2bb17ac8ae505f8ada417a8c3c7ab0cd945be12d932aa2cf1e1c3c9866c99d70c1c6758234a2bb4c7412380850505455e5e5903ea2a7032431b847708b9453e09986cb09ea13828a5c2e316ad3f9e1958fe721991f463e890c8a2933c646eb82551d05417e11d88f490770ce4144905f107646ea898c44d26b944be2b485630b99437610390dd00a60a0222fc6cd08bd275e36084ed13ad44b617d9098a0334064849500d84a6180480690b2984f1ed46135125a4ea29a4a348a64a23b12d49b8510d8e620dba598c2bf05462cc262ac02f18a944262b485630ba544163db861b08f219aa881c0c7250e1edc924847f085e19aa84fc4692271426e063947aa12f19cc079911ca10703e40918143224941de7378e8b060e3a8283ac58925fd2fbe0198bee82c71e8c423884911c6233c0b186eca0d71e840af851f23e1418605e924ca05f1c943d6916d238a0d84213876aa023073c05e909b26893fde1ab909497cf0d945f34ff3a69603b27f2c55f0ad21ae27edc339056d3f66042943285e70bcc7e3c6cd0e25362e28184909a7f34fc6c54beb81ee2faa7ddc79329560b4a7c5c5c30b9215ca054c433015210ea7b9c57d0af215fc7f2448b89163dca7c0c5350a913dae1c287b70c721e62796d1090ccd3a1e1518b549d0b11349c04e4d805605fc04e4e4184c24a22713c70122a537de0199367032a40ea6eec63127b123768ab8dbb030637220efc25d03bd208e0e9807700151d063d082e711ba211c3a0884489173ed42528faa861f19cc24542b785ba0a2438d869b061e208c15b483785f6055a187c827106e0c3a3b9c7730ee2120c26784ff13e3226c44743cf88c60f3ca6d89f09b6b167c1dd4da38a5240925d1cba30e8536763a1919f2895365e8cf838e99730b84a0f472f82e61cbc1924c2785fe0e4a50ac59f2531208641086e6879f0f3c9458a1507b2329a50aca15197130963d685330a8d116e22c845b0f26070c2724b8788b2116c3c78b86982b05cc8c54b7b8a5a143a50acc2309e6332c50a85270a7614f46128533182a1a646134a1589e628542318b7b08c613cc665853f0a7a2fdc29f853d180a1a641f88c068e571c9c39585729b0b18dc22e4c2388c6536a50ac53b0a7a118c50a91b11845285629e853b08c6332c50a8c25182a14ec29e869907e2309a50ac53b0a7a41ac2358a149aa714fc29d8bf89a33093c5ed4d13807602da67cc86700f533a625a8d1699a3304c631c18110da31264548524807b00f480445e38f66151a1ffcc631892317461a856919a101ee29f853b00f6178c1ff4cdd85664a82668d29b18c9302e60c8c0b11090f3e2c983cf1995304e29f853b182531266318c4918ba49b46324c45997a221629d8d52890b14ec29e867309090f3e2af8587079e0f741ed83d9078a311468c8cf92532134c689853d0ce614ec2528485110a1fa40a68151190a33440179302879f161c2af8ce9079e0fa41f28cdd187a339427992989b03053463b487f8a7614f433984a11b0221fc2424d818a761cdc25085229adf005c8714d458a7614f425286731a8a23426a9c7370a4535168978484983314fc29d85df07ed304e03c83f89823060429244878a7614f40798486981f0fe4605c85b11492fbe07f802097d719ec1464be98a7253925f3c7af07252f9612e921a97bb141424b84930d9e480a1fec5df07f92f6e021901097b3408c7ee858723a208940ad4bd18db61a6435a8fe0979f13d40a44bcd806a013c99b4bc787061b343cc4bc183ca0a0a5dfc609230d02ce3d380b29773)) (q (ReplayFast.packedGroup 6 0x1c544c983a5127617ec90788f911e2219445991430d7a4e4c4cd453784d214cc4d4852713421c6444d8519134a0d2c0e68537127617ec8c2453784d2226c0e6853313520d2c09e852713421c6428c897707460e9ca3f85f9230904f6134889b0a4e26840af853313521c644b7851912ee0e8c1d38917039604f421a85f90a6e03041a591848a6f264c29b89d4827b09a444d89170396149c4d0815f0a6626a44b78519012204f4060853704d2226c29389a102be14cc4d4871912de264c4ead3d9014109a64bb899307460e9c86880c1086210cc4bc89a904d24dfc497834b0a423b0a4bcc01d002645b48c88623016d25de4c985710aca15ac4bc86b1135225dc4d0852f125e1484293897b81560e8c1d283a9287a3f44716814d1b56363c1f183cb1eed25e65bd89a112ef11b44c2899301560e941d4894b13360ecc2418fab0a823eb428e8019125d25d61e48e0285ab0e941d486c105a9248e1d283a90d821b0c491496f8f3e1e744d2495f8a7a14ec4cb495988f649244ac4471874a0e9c238495987460e9c21980af16250b5636182d4927f0e941d486c10d86503a49ac9972452257a055c4e7127e139c0559233294509a61d183a708622c4c1348432903b18a484f44c78cf62072262c1bd02ad08be2b280130f760e4c17d81e0815702ac4b78975126a14642998527132a263438c815f09da264ca6d8c2712b211ec23c846d01821314488899112fa0ddc0e687a7045d02ae49a8571003e159400993690a66131c14e81e105ea02aa4b7c96f126925d6274893589ce24fc49a4973895e3b424acc32b069625624b8c3b32329258e3d38652898f13a427685191326265429a85271f0e536c4b184c712b611ec23c846d02be1c641bd8129122226444be81cb0f3e08be05e8629045d24d649a8535125124d64c584ef1336536c23c898b09de266ca6d89990a6611ec236899d122625fc3cf81cb017a18a48f591cf216a24d417e80c092df14d44b1c4e9124d226e29a892e898f13a44c644c5874a0ea426284c71ea91fe694e883c845f14ec0dd87f9116e226c1174959984e03023f7c7ef108a0e224a7c969182a265a0c4c1cd02be06224a4c7190f421d0a49fc3a507524fba49bc09523e102ae27380aa92472524914894e923f20c4176490f8d9a0b3a45cc0ad1285207607b8307051e207485947f58aca004c0f087f5044e22e247ecf5707923da23f8c18d03961fc245cc3a3074a524a44fd27f14d11fde28f92968feb0e8c1d28ee08e8b0bd414e47158c5618a44c293af128913fe3c687850e1d132e1d183a91c563e4c72784a71fa9130e3c6876685ab2584914899c81830b54060919112f50b56060897b015a24fc1be801d0746004c1d3890f01760b544bb84cb0122130c9fc89750a76006449180b70396057c311843108c611b406e91e112de1f5448f887327a5132e060897b0a660b544bb80c112f60e8c1d3843308c611b49ea896e89870304299897a85ab03044bd853327cd08be26184fe83ef0e941d393988183030400c892281831fd4056893f06fa0e8c1d381f712f21c543ce84cb113e0cfc4b188b3117223c441c822f126e03040e5890f08f602bca3f84330bf214643a240c1913e07dc4bc879d0fea132c056893f06fa1c544b188b9107248c414388fd02ba03041d383a90fee049448f8973025225644b889750a4e143c3c6844905aa0bd48884971815a24fc1be81f712f21c543ce87f50996258c47e889f02ba03043fb8971123e0c140bb87310a3e50424b8c91f12e6227c19f81f712f24d1c4ba851f269625c24b1c53b0a7e25d49a3896e913f227c4b9894b826650ca44fc94b035a227c0fb89790f3a132c056893f06fa1fd438a83a9074e258c60a89750a7622d444889d492971fd41d483a712c630544ba815f03ee25e43ce8715015a24fc1be84cb0a7623f406087f7123e25cca068970923f0494a19489f87520e9c4b18c1512ea147c0af87f503ee25e43ce8715015a24fc1be84cb0a7622dc43285010f06204c45987ed074a25bc063846d12ee4e944878af90f8a424a3fac3a707521c6c9df44cb815a24fc1d283a70c4e18ac3188977271625ba060c0ad127e0e941d380bb0182243c4b7847188e24e920fbc0ad127e0e941d380e512ee4f0c4b98971099625d40fb9143121e227c23d8877274a4d244b744cb8a4e2d4a0fbc51f0e32057c29d81cb015a24fc05d862b0f3e0df41d283a70752450c241940d113e226c3fa87f9102621dc19f84cb21264d147cf83530f89039623c94da818f0e941d38637271502b60fb80e5129607dc063856f28f602b22b7c639220502b60fb80ad213603941b98937074e248c4bd8351275e25bc2b2856f074a25dc31285fb1eb63d7c21f847b1ec5097e49089311fb6247a072cfb70aca004c0f080c722fe44b4072878904be456a84dd19103ed02b60fb909b222607dc06380ad01c9493e1788131249e0b42a19c3a5075213cc26f53fb8f5e41927dbc0130aca078a7bbc3a3074a0ea47db8f77093e3eba0fbd3fb03ed503e48f922912514fee8c08565002607829fcc3a707524b3a846c0bd08d218a484647f587460ea445188990fea23c40c490c102161a6471584f712f14fbe09984de8e2b0e941d486c30d822564914897283ef07dc48787b708f24f9c38a853312f6149c4ba91ab1246) (ReplayFast.packedGroup 6 0x302134c3450696006448e41f7890606be26781b32231031e0fb80ad02d215c42b286b101560e8c1d282d5018e15ac6c3935527b6053413481ae85ab07dc05681690ae215943588161027a0e9c1d4898712ca1a6460a8fc91302120c4a5897e83ef02b42b885650d62058409e80ab074e0ea423c846d130615ac4c389650b6a1a6460a8fe11302150458240ad82d2058409e83a70752226c4b38995182a1e744c6853b0e3207dc056897d275e031c4a189910c5625e2056c169027a26543ce83a9074e05844b38c15131a1c641bc85710aca1ac405689571f7d02b621f8169027a26543ce83a9074e05844b38c15131a1c641bc81f70a76226c48585710aca1ac41cc83a507ea116c34b869309ca3e8427d8fa50a6a249c23886290c5e18c4222899110020b544a1856f10a202b448883ad26e20d2c01487f088e307dc1d483a702c2259c60a898d0e3214ec09e879d113602ac45b889510f23fbc23844e5876611c64a5898a88b702ac1d28fa908860f24985443f82d204f44ca879d07520e9c0b08967182a263438c83790ae2159435883a3074a255c7be437983ee0ea41d3816112ce30544c6853b113604f423c897b13210b5634b86930ff907de1bb837d1171062e428903882d3252c0b4899508c60e941d38019124e062c4be81f7274a2644235891083170f3c4c583a9074e05844b38c15131a1c6409e879d113602ac1d9846508ce2644488856f12860df431888b711661fcc44a884309a24ff40d6895b03164cac060418b87520e9c0b08967182a26340af851f027a0d2c9db818903160b5c175810b0122469c49941698ae215943588169087e0de41e284a701560e8c1d283a905aa122a1bcc169074a10fc2b885650d620ea41bc443f82d215c42b286b101560e8c1d283a9094a12ec1e283dd091638d40a68d9886f30f147d842d587ba38ec0a68da082d30de429a837905aa118c2b885650d620e8c1d283a7075205a44ab8f971efa3e3427d89810866031c05a8b1286f30b5423185710aca1ac409e83a3074a0e9c1d4837908e2139428886991262509c28e8f891eea120c21f899d08b6261a288c3a307523e5c7c684fb12561484a1344e58ae215943588161027a0e8c4b6896b0d32146c7cb44718ae215943588161027a0e8c1d283a7075230545c3896d12ca1a647be437985aa15c42b286b1027a0e8c1d283a906f23e347b88699087e261c23880c7123211ac4d34379874615c42b286b106f20e9c23183a51efa149c4a585110906260423880c709ca2452288c3a3074e118c1d28f7d12fe11c4063891309cb11aca61437982c204f41d383a90d3225b460a89a3090614da16ac5710aca1ac41d389571de10ade05583a71f7e3f142a08fc284bf1b0c17086e882c3006415b813d02c2249c34c85710aca24d43588305003e0e8c00983a902460a7c48e833904be3d4c927836e856f24d40b080191261058609e8379126a0adc4ca84e502ba0b540b087a30f4a269c06084bf0a4e268c29b80ab0ee604a4995896085ab0e9c1d487170e3a4fcc4d14161827a0de449a82b7132a139416a83a5074e0ea40b08987275e031c2369347128e269c22d895f134618ac4bb899c82c304f41bc8935056e265427282d502ba14444d384bf0a4e268c0b08947015a18e42b78331123224dc882893c82c314fc1bc8631116e21940b045118a7e04f41bc8935056e265427282d50c5222dc43285111232256429389a302c3058429bc94b1339144629f813d126a0adc16a83790c5222dc43c80bd129645344ce44e585aa02ac1d283a70752146428e89a30a22143c9a38959097e06f43c68717130e24644d384e50a7e18a423487a3133a30a445b42b7926a0de409e83a5074e0ea438d879d056e146428f852112b212fc4c6889b12222644288850f268e06f40df878d12fa4d849c784e50a7e22dc9fa898a856f0cfc09e879d0e3624d418280ab0ae2007c29b889b12ae0a7c4a68743056e23dc4ad88e30dd20b9c92780c08a6f15c42b289350d620e8c1d4905302ee14da49acb7b126909a62548268926b0de409e89350a761c742188463128a11e44b7889b13221e8c4bdc62912f316d480d4977a81605824b7c935086225bc29984790a3a15ac2b885650d6e25ea4b7c945086204f429984790ad6252c00c8927125a24a42da83b31eed2516218894508da249600c8924928b10c449a813d01560e8c1d283a7075225144be851d0a6611e44c1856b0b6a36cc7e08f95029a38da4a2c46d086124ee241897e913704f41d283a9113524d649a843187460e9c299843312f210c249ac13d126a267c4c6853308da15ac4c085b51eee0ecc4a58996926b11e41d183a70c2e24be2998430922f120c9e5489b8d821b0c9be4715874a0ea436086c3126914de00f8013024509a61d183a91efe12ec7e4413d827a12fc29985271342252c134899a897f49249f34269827a46ac4978993135214842b885650d6211e4063898507460e941d48483228622744448269097e0ecc7d884bb1ee112fe1d283a7075238f471f843f1c6909a609e8479018e26143db899301560e941d4810b097e153c0a683b31f420f746cc413d84d214cc44d89a9027a24ec1a98714827b25dc29b80c1210a04f486380af22691c5629b80ad128a0df413485331352149c4d087190a7625bc44d8519134a))) (q (q (ReplayFast.packedGroup 6 0x4d9a659c6cb09ea1c3a63ecc7d1966392c25a8e289967127c2508e3098fb391c7294b8f8c6e11bc22e901d27bd19fe3668b8e8cfb02f431491ce8cc71ac4573867d0cfe196c331879895cf2b9c3584aa195622a8405082e1154931863ce93e88fdf07341a187ef0f791f9602c83be8007002400180988c97192c3f24c55809e08848b84c298ad2158c2e8428f8cf60a3a5f7c6db18761a9a5e7c675057e4cec80f8cdc977f096c8534b9d8ce64a9a5c3c70902a92dee5ba83b316e12da611290aa967700cc0914b2781e24ba2589c85b10fa33da582c587043a4202556d05902a529a615f8bea942f16842e8449989321022504d31703450e561ca8302861f0ff4004830e8d531aa42ad9014940f15e401783ac93e3315481c49dd85d64aca4ebc56103c527562b181e29353005403749a78d921b1c3c989652495269624b86810e3e1da24d1c3810f5a1c9418c49a18a6a48ca3a1c69f0a421d0a0fbc8f910ca23dc44881f681af035ca66499f8c0e184c2b948d78cea15ec39c85e10d52235c80b881919d513761599096826f137409b84de933b1c8c9d4499b8d961c3a4c3c51f130d26664a28154932f160c35c49958b02189202cc0591edd063e28f818e932702548cc499192da068a4c6c08d0bea09224c5d0f70341034606880208e931c6c3a4498782be44649da93b689bb137490286cf053926163258ebc93071e4c3c4870c930344fc57f43198b460c62470c80326a6002c136903c910f221c47044fda90227c427e497f85ce51c49284013802648724bec01324e916fe00985be92f7004c8f749798026417a4bbc01317dd25be0098f8a8e57004c39543af80260eba4b6c01323c925ae00994dc8ca3004c328479b80261e6a4b4c01316d1259e00990048b8b004c2e2496580262efa4b1c01329312586009933e811f004c047463f802618fa4afc01326ad0196009806492bb004c5ce495b802648d24acc01322f91906009864092af004c556494f8026446a47ac01311e9253600990869297004c82b4947802641a24a2c0132005250e00990068043004c0104573802615ca49fc5b5248924f607886750ffd02a628980a892771e3c336493983821e6234bc34b0d2d24d63158962913f0e1c44f493386be46fa498c469202124b61a5906a92571ee48ba49298f46275a059c1cf0165243605e890c924f033c59349258b06534a491c6891b15248639193e4923b15fc88e4919839e522a298c4f70a61245e1e78c7c922b0f3c6594913879e3382488c3cf1a15242e1e78c6092030f3c67e48f1879e342246ec013222922e628f93d68dc30b5c370489ba8aa3e9a40ec2e728a51ff636894308feb1a0496c47f18da224023f3c32d28d11ef60e6909c8f5f172c9f647738f5a470a3b8c41922a51d260ae93d88e8f04cc5e74733942e0daa38ec7a113b91c5e05e84148727073c3d383928e2b0bac2db83a28de7073c40e46e98e461da234bc51f12911a4e17f86b48ae3059c1b681a88adf1d243b887468ad7134c52d4565805e15fc3f345378de61bf43cc452f8cb219845a0451194b6139636b88fe899f12dc2538f40899718e47dd44bf8f261e24385448b8d9216b222dc46f08b511c600987290e5a171222dc6370f6219b43d883010c6e19ac222c61b2045110e46e8e44887f18dc08e443188e6536a1fac33f16f90ea63d88666874f004c0e180cd01a205645f78156874b0e941a2834315010e965c8834b14a90e8e3d392f287330e646bd83d71ea10e661e583c91b050e4e8f5948a86f30f5c79742d58f624b7a15bcd73079235da134c3cb07c63cf2055c6c5122d004e00980ab09ee1fd2114c65f1e9905a62a0843882c314cc5a9413d88f6510a063c3e31d1103061bb815f0f7902b636682d2803f1a741738b3a803b0bc43d7835b0725004e4a5801f0862004c00e801f16f604f41d4846d0a6611e44be89251302260c2b5851d0b6a3f5a00ec013003e2dec236897d12762602009c463003e2dec09e80ab002614cc23c94c30ad6006400e8a071315007609e85b50451004e00f8161027a007400980ad0766262c1cc8969245a464429984791272244c817856b133224a405b85b50a3a02546f940ad87520e940558fab0a823eb400f8b7b027a11e400c856b1f5e16d44c8899f0a3a24b200fc161027a0e941d383a9015a031c00f896d182a268c4a5899d0906030423c89a70ad616d41d98fae8183007c1d483a702c225b460a89a3015a252c4ce8483018e05a41d283b31f41007e0568161018214841d1801f018202b429080191255007e09e80c70a7e1e7438c80ab0ae215943588169015a1a6428d837907ea28244788269056e110c45986c30d82007c16a894b12b90fd60608519015a146c3998521027a1a643ce80c70a7e15c42b286b102c202ac25f856b07461c544cf86290b6a349c98543a3874e0ea460a852f12410306060801f8ae215943588169015a04f434c826912960e8c38c801e8747031c0b083b307330e9c1d4894e803f02ac2b885650d6205a4056813d0d320de415b80c704d2110c3ce853f0e8623c400f88b286f3347469185411a19007e05681690ae21594358813d0156007c1d18013075200644918123127e132c88081110a82390a134c0ab07460e941d4848b045f3ee42a08fa881830cac134822f01810b56195826923e6) (ReplayFast.packedGroup 6 0x1844302852f1d1121ae8fc822a8d373dbc3cc42d583ca203c02790911fd5039e8c891151dbe2a3c8c4892b153611fc76f9189222a475c54482d515320bc45458fdb151a0d64512869b0f720dfc924924108ee444c851814f10d62a4c54880e727c12a3e23e8ff3044a50847f991151dbe2a2454d8303151e2a6434d8383068a492492087b709e6054435a913b1522039c07693b11eb93fce866806d1fe54336a1092490f6e44ec8894b0b95da433457247718ee24ffc5854741868a1d02289c4190a2544761059022a2370c5c14d51199fd6081288ac20b1c51444e334866d08520c22888c3731d41221e44384bca2072d047ff50eb85ca0bac05050cd869628d2859c78f0ed51dc61a283431491039e924859f0ee2039a84fcdab273a441a399c73306e5080e0f28203213b203c875507f86323e5276fc24f1dbe38a2812ce7307c6350a08dc4a3023529768178a510692297219dc33b14a11b4e1978347149d0f0e14e936a81cf039c83f83c28b5b1b4c2d6448f891e4092558c38103912a865588aa0a137004c3b3509789ea5112514ca2f14520b8451550878abe448a26ec02709b91dc63b883baa0f3216481c40f9928a008407c8156a0d73adc1f08d4e95432a8405082eb229541a61f18d60a08b3b146a783e31d6d40f67628d4f0422396a7f3cdc71d66095c7504f619fce45848664edfa07a41a4216847d208a3b7c9178f61295141a623e903d049e19a42e390a4a07b11f412780ed044e40f282fcca518720f8c66050579ba641361288e7e9ec317047b0504588fa093c7ee903da3f219a2817c341069a0d3c5394ed39e120f6c76949759c1e25d4702429185220db280fce731b96095476c50118af215d476c500d9cde3acc12a8dc6a00f0f9476b4bab85a23fbc3c387931755400e2789002a00b2d4c21194da973f50ec5cf5003881e2484a4745c5a3b617127f7c6d505a13dc636a84489c4b2d447ee92849a7734ec1ee8d3b07a23dec71284a91ee13f5e04493909f73149c97e49f1897627c226dc4db0f31256e2c08fb880cb01944ad80ea9bbb2cb45ae8b851bba2e527eac5830e9e069a7e8cb410d653f262c391d09f8b4d7c8584fc38f261e24387472d8e521cb44b74fc18b0e42c27dfd239207d3ede3c68fb69f5b1eac7d687989f771d7c2c48fb98bca18927dbc5f70da93ec66ef8bc69f5f187430586d4878701641e14fad86320f04367894e9f5340fc52d4fa78d0a438a202c40508b90b26164885c92771e1449d49d7848a091c00789d69f4b455c81a4fa1a3a6056a7cfc09514b119fe3da867e9f2b01641e04f8b803603527c4cb410d6e157c36c42cb8596078c006801126020efa165c55f0ac64cb41df42c985960b241154cb98d8632e26f3d3c50921377e3c6831705a10ebe00a83ae9a5f377c69783e31bcd3dfe3d48bc69c8f076c0ee800d1c8d3df687582069bbf377c6f183d71a5904de82d81369ef312dc63e4f7798fa12ec8804f758bce1ca42b943af801a0eba7b7d1dd0da615ca7b4c855140d3d8e2b6824a9ebf004c4c14f47a32e0ca439685729c7338e425b84b91e7138e679a84bb1e8d34f625a8e1e9a730c641df4d379a6e38bc69e83cb1c7134de69b83e3079234e269bcd3707ae389236ac6d50da215ca2f8c5f10f313d6e37a86ff0f313d66189868e9eaf457413f4f558bd615ca7a9d45d13c93d463a9875b0f313d2e8b7856120f13d064b5876a9dbf071c0754db781d6071c7b04d9f810a03526c9c78b0f2e199a6a4cd491ea20f4c7a54d49878e0f7c7ac4d4792864d725decdb71ef2364c1e48d9e818f2ef46a480c71a8d35261e483cb1a913a263cd870c9afb050c0e44399873235f47a54d319bde34c46f04e53a33a078a727c9832495392e2c693189c8f157c1034e459c6e1892721c1e5101e476c16585e50ae538fe3d48766875f005c1d741a5837e069271dc78d0f0a1c32540ce3b06920d1c5404e3b97c60d4c5364e2d8f1e24943b442778b0217ac13b4d7d9eb20f8c6be452f8c221eac297874b1c5909de312838504ee168471d4e3d852e15ca71dc5cd1c6f1e6c4a64e358eaa2d02718c6350ca138b687585729c57051c0e4496d92da0722714c47d2836161c9ee4df38e6e1cf47644ba382be1c645d14db382ce068a57ac9470ec92b8657a8ae115ca342e17080a081d3071c07449398f0e1e4c33548df83061cf452e48b1815a0b4c2ce85cc912f3abc0c08dc6873b0e741d08ede911b022c043903a90d71ee432a485da3b60a72286c50d108317c4204450b8a1624e2416c5e120191ffea6283908f9f01e40c0802b013a1f3c08b45158e561452317c5df073e15ec339904d209115761c084710f31046e079818100562c4c3ef811a861f15ec2ef839f09f619cc458855d10d62174187462d82de16ce0b580208613521ca60922e858718ac57f40f58d821e944208d0b23060b84094862f0c5a225c446882d109a237c161944b244e1bb433a80f5061216cc3ff4dab870604c40e44d99860213dc3d986cd0262117c95f87129b1f4b846d34d8ba41e45a488c4281848605bc8da82809b071604a6b4d7b86262f2a693c7ad0a52152a691c4db0a06141468ec79900b24dd2686c7ad0a66152a685c53f06f613b40949309230531862908c609a1304cca314a69854e29a267ed10719c34eec24a4cdda08a)) (q (ReplayFast.packedGroup 6 0x2ef65de839894e351845fa4a2999622e9416e8be08c0f181c51442e385c629c20e3c1bf038e41fa530c0152639064e23c8193245d181e30382eb05be298270bc07d1af935c615182b11d3d32c60508b7305c22d6a3b3c76705660a9c70b47679c460a9478f45c188a61f9222bced51aba0f2c771419388f2064a0cac9470ecd064e6b88e3903ae3fa42e094a913ba32c49cf8f3308ae047c814861b03260652814c05903921f940668020832b047c65894a904d640a40ca843aa05301640e480850041115e7998d711c7217047f48cb113ba52a40eb85870c364e7c22b81bf26cd115e0e487e508ae452a71cc58723a22f646b885c11c7132c66528cb107ba30e27f4d1fb04ce52a41b387b7220a40a4a224f339ae217040ad8e39a95237a69cf81529bc7161c0f14d71a04635c49b78aa111fe1b442ce896512711b5636a88fe9aeb3fa4699c011270d34c607e934e8a0f1b2c6f443799a620de469983df1a590de61f083eb1bc50ade4d88a0d0a3e284a134c37904d20ada26ac4d50a0d2a365468d751c723cca58ccb190e19456e5a08a208c6718cc31a8f5e977b031c1298bbca2331ec42ae934e9ed73b2476387371d8536861e28da09e8b374c1f18d2a9e7738446fd82551b7535c67518d711a993cde6e38e6f04a23a8271cc3cb1e75386ea2d946f135d34f671c8e1b1a7a38826b8c3dd1d510de679b83791ae117f62f085fc929f38d43a58319129d3856392836a9aef0aac15a8e149ae735cc9d6923b1aee079440790ad0f6e3dac88c4d779ae648ec96e936f11fe2a846b98d771e8a35d41f18f329aef35dc79b83eb1ae135de1ef83e11aed456634284909ae7436c0ad4a8d9ae62a346b845f7810609042fb497b8c7225ea667cccf1b6905d600b8174a23338a488c4daf977236ba7d0cfa10e212ace5598abf05b22aa28abc59f1f2945569b9815aa2a70a9c0504fcba6c615ca169c6d505a536be9dd83bb26ba169c1694d8d9f96454c6d783db1b19454e1f483dd1f2143762d090dca297499421a46d98f320c6436c4175802a05d47f5513f8daa0b3a355ced91d6e095c6e545f38bde17cc81646a5863605d22aac6ab0aaa1a920c7c5fb0f3e063a34ac69510012c663648b188de31bec378894d1682265a6b9c3e1078e35ca89dc5fb0c9d2c66363899e95234f0414f43a5874a2a445b946e18ada1b82540ca8116322c041a58a3ea26b10ac2a64f4782d63d1a385c7950f161c2a893c19703913ede3c98fb698fb0a7ca0e934e95274f0401040c9819231f425c8a92a2471ecc3d686b49f8f1ecc7e34e098f2a1e2c38643d387a65142312c5890bca1d2c312450b9c06127c70440c38a16030a88dce0f1e2e0ab474d5115a73a0a7c18d826a95633fe4341810502022ac414d464d814216ec32651139bfe3ad41568e8aa21f1ea438650078d061ae2769d0071da5440601a90cb22b2164438845f1a83a2d022f6c5ed0be143362b09158a15f21049ac8bc69edf3dbc017802d1b75401e85790071d9d42be1ec8f3d87be3be2797c353068e2df21e9c3d31e6e0f1c79e43d387a60f7c797509d8ef646122b2d09d1dae3c5c70785651d35316625d8c58a13b083c72b8e5d1bf2159473550918ace15842e8502f9c0e12e477e4ff380a24dd27c6c78d0f0a1c2a7bcceb51bfe12ec7514f779eee3de410794e89ef337e472e84a71cc13dde7518dff094e3aaa370c5630c491b7637094851d621b7475a4f6f9b9600ac701495da42625724b3c6d512cd1c5e3d087168abb1ec42ae464b8aea192a5e7c2b3179d264e1a3899289bb12a426e4f5d8a424f8a46bc13128511d2615588d686730ce43a4401f89d6007a3a1c3510e8507de28d81f68183073406046d38da650623b8d02f0ee11b4e1a086d2858711ac161425f8f4a097a2b2c4bb0ac924fe3d1893e92f315844bc4a9b8f4e2a6a4e7c465139d3d2e016930c9dbf1a2c88d4e4f84b6508a725c25b1e950a0612e8e4a8197032c1404135826a45e271ec46922a9249e09789269c630c4c2b182590ac2511c1254e2983ca42726cec53d215d1fe60e587f8818314ec0604d9386a24f6249bc347126d2f7628e934a8fa309543e84bab820e2f7254dc5b929bd059627a816493bb529ca4d43f582d60fd2171c9dd174a0b8c5f049a9801e26a2441d26711062faa549c4a31ef23e322e2c7b10cae1712548cbe306a229b2547c79d1b392a361ea8f2e92ff1b0c4bf4a8b847a0ca22dfc5cb0c3216fa538cacf29762afa1fac3f5064d250e96691b920911f9e00d816f264d181e53882e314bd171e72d820f1d8911fe360881c88fb358c1f08eda87eb08fc71e832485ab0fd45b140eb8fce4852073c94309c103268808f77221e31f2032c0c908fa0192064d0590191030e08192f480cb510c16a847d01ce38a40368775026203ac07680c30072019407e860717550b5623e80e71c5201b423f936f1dbe2b843d885cb05aa08aa23fc47d08fe01b406485c7214a03b2303c6071272112223fc47f222a3b7ca10924109e61edc06480e722762a446da8ea4819311f43db80c922264922064c66922a6106c0644a898e8e04cc27a938102b10b56893866d05aa50ba495c6cb249923be4b587988a5f172c47785bf0a5e21aa2dfc7ab1b2616fa477c7ab0cda38c433445bfa47616fc72788ef002514be0f2880f0f56) (q (ReplayFast.packedGroup 6 0x2e9693082e505b62e926b3ce0f1ace34d209ec13d1b0d3e0e39c8f738bc21a8a7a2cd8700da04f26c3d3891b0d36de95194ea9b0f361c2c390a51e89361e7a290a50abe2f6c23d8db71b0d3d3e35290449e8b11ec0764acb8be232524eac01113a92b1e5658acf159a273c5634ed39da61e6279acf35099e387a70ac7651c2a1db279ec7010ba9382e2af8e0a9e673dcc7998f9b0af63e62799c5750aee3e72798c22b14b60e62772ce0f07c634d2351c57b0d451a963b886a49a170f64934805c976b4dd47a64b0b85b20b9c5da4af79a162d72126d0cd04992976207808e8d4b29745854625a5da09aa24cc2d71ca50cde57b83371475041e08384988a131e343c28624866b0cd419d44998116142424c4089870636ac9e080890d49058e2da8162879b0f347724f2f80760782795c2111e2d17de2fb824104d504de9028136950b07d48f14a5d9e5e297234dc60b0d352176542885c9e3f12d424f8f069cc308447304f1b9a5608446e04f0189463cc2776c41f1dd3186c0634e87857e3a1a4dac51b13691cfe3ce873e8b670c8495285b29dc71b746c180a09dc307f47214d499e0212947894afd8c363522306c60d1c6d1d265fe8a1108d230722dfc7011ffd14be2df852e8bdf094c3a4434f869e2bf2247c0a522c905b60b6848e86b30d6486b45078f66141a13cc5ef04f11436045850c81eb13b407a48e183a22382164c78705913b4e3c38f889d83072c8bd498188d62602744c7571fa938b63c48e2c9747147c5d1430f89420c3a66ec03919b9198e2c186629ca7035c7a6493d855a24f26cec37b1b392f463988bd08b8f171c7504e198f52426a2aac8c90aa936f634c8a4897871ba40c281831b7929961418f57037e439a19ac34d0da60cd4532434f86820cd41a78bc29bb3163472946e99c323cac0c08dd886771b4c5b1833b15c914a63d685290dd109e613c93de9cf70bd43ba4d9183ea4eea53fc2e714fd0c9e7ba83269b0736446c147678ece3c6a1fac29d07ea0a6a71cc03f26cd388e7508eb505563a2a6c8cd911c260abc7644d9185620acc7004d839d423ad415a8dfe9acf08446fc411b9b92380475d8ec302363afa6a4d28d018d34be8178ef69767283c2328a028d9f1b3c85e44c79d3e3c1c74184c71de12db673d8ec11dda3a5c2638efe8e170e0c385830291fb352447e8f4e966f0044962856925912a161c08298880b00840668404818f031c4d0c58d2625227e769889e92e712744b9494f8f0e253c5b648b7994a32dc1ef8cc0913f3bd479e8ece8c4337dc0d045479dd22cdc6b1447d9e8a372a063c13d018d115e118929e87b33b841ec83e117650f666a883d51d9508160ba820485ab0f246b340c784ca031c22b83d905aa175222bc0c705ae42541ec85d51b061c2438186230846109c23689a11dc211f422b906b0e7652d40c288b713750f6611280c7a45e01742a080c704ce053c0d440c780ba150431180c7212a097444f814f0a8e29ec822423192a63642063c0c71b0e38e41ec40c78c46031c00c8e88818f388c136824f060a08dc2138621150a4bc40f083991a5e031c69b802300ee08c40bf90c501393a2684a80eb00ba0e6471cc4f313eb27d406780d30779388e00c8623212a188412e8a85073208640eb80eb1b4b23d48cb827c9b3753b47874d91950a2ee42af93b2818b1c240624ae78b022b9a3aac74b0eaa069a13ec8dd04f916b648493671f16048a26dc68509b5151e35a912320861c142d685469b1b14d40d44d899da23b6c2508ed49887539c25194f89633028c058895913310cb6595832d16692a164a98bb911ea53fc13e4a7b874a03ac34480c8913f227c6514a73837e06824c5c27f11ea09f43c9878f11ba03f4a3c4923a17a1e544c543d99b1a0f6449183df07d63622491c3d91f060f846d248b7950a29cc1c98a7a913f0dfc1c080ea85ab1c246c18d9a81d70b54892889f01d50b5644f82d52249034631588b6819b033406845e58bca52cc3cc45038c7e140a2d6c46d0be1140e1db85ac87cf329465b83e107be310a0e3c923038e41fc282948e87b30f9c1ec83e51b21136e878850309b62c626c7d2070d761a2c911431f83920c7c54846f394fa29b44d886f314e935ce391933c996329f423589b0976313c41de49c1958e2c8c4e04b198d0a43a24c5c13309c21e1c4a74689a5c2369c19183210d124ef24a7c78d0f261a6a3d8c6bb053a04b40aa46338c66369a328c1a921ae4c52319d2e1179518466d3907d17950ea66c7900083ff07fc098896902a50dc64ac81528327064c3d88bb106e218cc1d486190ca21844302848b1d1235cc4a743a983262ec41b8863307511c365518a2706622a921b8c19317620dc490f8637212e3d321b8c3710c3632c21b8cbb106e21c3431b865906111c360c98bb10f620dc47118b1886e3064c5d8870d06e232c44c1898b177b4dbc1b6498ba3a64bdc4c543719762064c3d88fa109ea1c341b88c2719621e3c3cb86370c7250941c58bbd15c60e62711d15b1ae7474c942470d8e1a186c0c98bb1045635cc27a87b1070232c43c7863707163d32658cbb10752064a386cbb119622ec41158bb103261ec491d91ff0e1932c6115915e97eb4e847de8f7b07ae3e6a5d8cbf50c362ec25fac1930b9613dc6b94bb18326172c8114a29945232c417382d91761) (ReplayFast.packedGroup 6 0x146429386991482290c36083b30e32120c0fb873f099a17e4449866510c616bc1f74285947e0224522925309e6290436087b708e6153428c84ef035a4d1c1f88a4314921c6424181f70f3a1a6439f85f90cca16bc0d7c6e511d2225443281ae8113022451d835b050a291c3d185b505e50d6e0448a3b147e1dec314862b147a28cc2369347169a1664a6d908521a211dc52183b107e6291c27385191482120c27e42f3947e022451d8b5f058601a44d58653119a234c430886510f20a1452384ef07de0ec41ad8a3d017a453452084f305e634346de435b947e06b423683f121a211dc22c8a490a3229ca142d4db08da0a12179c86111c60fbc37283b10d7a4e4a142ca3d147e1eec1bf81ad09ee0bfc5a9852714860a145448db5148245641d9848309d23eaa142c2ff147e13dc03489ab05e6141c51b8a4109d24fc2044c2c300d226ac044846d147a11d449885b507620ecc4948a46811301a44d581cf16be28fc16181ad29b60fc45238a4909de16d434c816328e611d437582d705c2289451e8a33146e4d1c06981f5050a022488342c5858a07948f142c380be01a44d58a3f07d210c45228061144a205c52384ef058629041b382d705f6058c51d42c38862291402f8a3f07d20d6c03489ab00c2289440b8a4714921a6403489ab127e239c46782c3146623a4445889509de13042688a3727061e1c297854c89a302ac8c18a43268e28f2260c5270982290c08580ab1cf628da260c5190a4e13442604817948a28fc03489ab29b636641808a3706ce2904274846d143628f21adc06913563d8c02f8a3f07d210c4522835b05ea23545208d99148e0fc4297c46d139e28f21adca3f146e0d6c18082fb148e28ec29787e514810d6e51b8a3f0f5a06b41b38a4106b64a140a9815b21ee04b427b8fa7148e368c2978a431476120c84c8a350fba1a7416e8f4286b70d9c520881706b60584523435b946e28fc3d681ad0db614bc51d837f213228d4881835b0d3a0b7451c9207289d205e51f8367146e1eb40d6881714760dfc84c8a3506b628e4903828910ea291c3ee869d05ba3c7243acb5309ee1d84388481786ce290451b852f148e13dc8cf452f80d226ac27582e102c7058c48c4431947e017c03489ab00c228948c48a3b086229243f28a4110ea205c2978a46902f28fc03489ab00c228948c48a3b00be10c452487e5102e290243ac06913560c045238817803e28d23f2c4f31a1910c603489ab231228ec0e78a3f08620d9c18082f5148e28dc51a84ef12fd10c651f8a4109d2205c5238b5309ee536c21887af0b960c0465b90ad083a1b243f28fb2902f28fc52084e9231228ec03489ab28ce28d21f4c0691356118ca6d8a4716be29143db923f0a9a139c279851907ba299403083e9148228f4512918907e24d1c51d8a4914861e9434c8483110e4912408c85107591f7635a874f1da513462418a42835b2c3452381ad09da3d3c52041ad9022291431c8a330c6e28f403289ab1c822c3452386270f263d3c52086c1076625c49f8887510f628dc44888170fba134447681ad03ca41ec96d8f6380c228927a7c811278e2912408ce41161a291c313879315fe234c43c8069135620444e7934514820ec49c94e4194ca28f431b8a4516bf11ac03489aa961b308c5864a6588ce11945324b0d8c4e0394522806909ee26ac6708a3d017a0584524879f16be487c2d78a890ca62c345204b5f80d226ac16b82ff16bd338623694da971f11b48424b5f872628ea494c7471481204651e8643146602ec3218a330c6e2914313879328aa290457f8811119a0794471892905ae23fc51b82dd146929ce52083f30802290c38c91f494cb291403289aa929f0a6414d801b1ec51dbe16786830ae51d46a4189348d371e248594663802a003c037c06900dd0ea62c08e3711950e5e10e82270325098613083970c864b4ca1b439784c239041cb869b1ea20ea42f5921b27be00544a78460875327d43b743978bd62e3c98c431d8e02198a184cce107510b261569378815309748af825d0b1a089411182192502478c164931917b6078c0078011263a1d4418480a8859309745ed92810446089497282c9072e4112164c25d0b1a078c00882190bd62d7c31c9281044608941c2866114ca0c74164879894cb2f6c10c902723ae4b945398639044608945328f4e8ea309742c693190e4a107c10c8223044a078c00691e3070a1eb469c8f4c819714e40d440a98e4a032c8f183850506299416481bf0ea202a417a905a872f086411291870c720e5c8138a730d493e76008801700dd3e6602580d49f173b6c6b183e31e2d3e268348ed8962f2c542da8b169347268c1df469b8eb61d4c34d49218b46419a369d405160d145649094f70a290cee4e5854129790cde0648541226d0cd63698335066e0cea6f9c73b1be63c62772cf110e723c4a37dcee51c0507c62cb81f08be3267442087648b9f1c04679413d8b9e265c37d85f080db054444f406980da01a409e4f45a51a227a036d28d00d902be2778cb880db11ec057889e80d301b403490ca8e170dfc8e2870a9b0f1c4492686b89757265c3a6902c81db491c5d593ee81d30c1488640af88f6361c05780e91b0e11ec057941526da4d3427b928d08f63d1403280ed0baa521a076cd87015e11ec07684f325c50b8e6db82e31d61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda20eac0a30072048c07d81f901fe0c849998f47049e2bac01c933306461cc409180ff0036254c11883e71f46075474d8d4b07ae3a420eac39d03aa1124289847108c20fba238ceb108e239fa289ceb31d0211c61518307014249bc5aa43ef8aea0fba230c5950b623a9415180a0889319c433a867b0d6e3c1a1f7d04b21ca17642ef84091ced0f9e1ce8e8d1d8e39c47628ebf1d7207542f0857526510c8e07586b51d423a347648a29054e2d9c12143218e56144c28b40a383320644051895900b2249a067c0cf029e08168f6814b07d1033e01c835d0072432c1f382632256096c13380cf0e2238ec0a183231c7e4a3484c9045033250ec66e80eb037e3d3402c8958819f0f9c131909922560cf412d8267033202441f78421019e3cbc2af8167085e1db4261819b0a5a11243868205064110be05a80ea86432a84a5b416782ce0c820ffcf05094a128476c842b1e21033e2108039019e0284210909903fe2a8483b8eb1154616dc5b541ffa20e11240ff84c301d510866b88e2287df353c7508ec51d92084c36f8ad9158627147f687a72336418454f89531591033e2d980cf11c90fa6855805c87cf053401c94ef219642aca49433d84ce4f3c01c8587067a40241cb43c380720d7605a9332869f3edc2244283a3821a6c4a641eb8f0e1e343c9881681cf453c073419981220d3c1ae8419033233340f58ca5050610bc6518cc9193e323c6628cab0afe0c1c39c882c86bb1e2c048834f03320a0c2a68ccd03d632942138ca31992327c65d8c8f198a12d42f74359833630ca0ccc091069e07ac1318198869f1e2c2109134867b00e486542838f2e1e2c89591d304ce0a0c333866b08420e5a141d12b0506089482c832f8b9e4af2141c28324f60b6e0a688b6850744ac40781e50456053c93d83e6833349cc0e0837f03321cca121c0a116c20b845be4167870206fc0b38e3883cf07f436a419d805a079a0aac58907d21d5209ec58129ee256c2e64137826e1252090c34f02422df4576832f16dd04863988ae3067a0d245b1411f85b620ea058ce8f1c060ab476d408589ee021408f80b120b20552058c11f09ee02140588bd8823f021427b811f02ae0484058c35d223e3d9c0588944824313dc042811f0e224c440ad411f8602047c82a8085023e051451b9224823f13dc042811f02aa04b48bb82ff06024cdc0b38e4703ba429c8ff856303423e3425f836107860a0c8fe411f82aa04bc58c911e810b02141809373023e13dc042816706ba048490b83250e5228847c6412185f20c040a587b10ac6420208fc0850242221a042c121023e13dc0b38381010a067400a862120760fbc446807d027a117c7c386cd052631546c387110b1e162421c413d8702059c310903b010a13dc08f8121033a01f47f8835d06b20334446801507de090c8e5846124be1a1c27f84710e5a04f2343c3810fce4dac2b4856d0ac61a0c3438fc32232391421c462184860e040b384f7023e04840ce8ff514820d745ec84618e22430c85d87e684870e040b384f7023e04840ce823d17b2467a0cec95712c50216090811f09ee059c1c0819d147e2904521832520b63fec14e86cf0e223f0c1218085019a48948ab812f146a1182121c19b033a048408f816707022374121862112c502160ce8a41024202149128945047a2f62042c06921c202147cc4a4387021e3c86184ff0e522eaa520c1671b1e0c8251fc121023e13dc0b3838100d2117c7fa8dab1fd623740668d9f18aa430c9114a3d9df2355c51dc3e314734a34767495b8e0e1bdc4ad4a3786ba482251ad2ab011a2a4a519c62d21b128ae855858720b223b2472d19311c92896339933094371e9417593a2888b186c2228bdb072d070e0e18156942f186c85049ab969e298486e497fa51a0e5a01ec58f0079155681c82b30aaa21524b8ce0b077d25ae211826a92d3087450b494b8b064ae2498c17f011124a636d86b691db1754885819291d30acc4f848e78ebe2eea46ac58929c2504c7ad8bba859f1b5c16748cb80d253ba393c59f01fe49b426984930ac61c9c6da84510c0522be11088a7809e00c40374895809e01ba445c6cd221d02a60548be4910f0894865487b8b0e08942cf92d4901b01dc40687cd1182432404e833f19b521d60458e2a8b831704893486390c636e46ca83df1b61218e43183e107c63f82431cf9b07d63e4a430c86106a20d2c5524861944e0d1451543299eea3d547218328902f1e6429b92011295039e90086b712961a0407346e580f240848dc91cc855335dc1548e2086d31c848d141958f52170c2e4819481972fa42c1862301960da437287a90b86251c90c46e58dca33ca3a5c2bf16a9130e3c384c28e7f2e9455946eb83820682065c369016a2fa489580ca8dcb18643d58369016a14e45f480cb1e8244aa329d0db072f08941cb43f58d920fd2302c76d0ed6382c2c889468a5f11b497e44fd914e0eb2268cd891e3e3522266c70523bd130693e91b919b510c6033895887df04fc4b442c78ac6157c16343e98f56160c3a586050cae38d47e543a18b061e644b58fd086b701a401a822729dd0bce1d08b9c8587057c82e42859d5e37fc6e38ea31d1622bc75a41ada006232a044c089148a06b40728a46835b28fc0448a450f6e0b0c0d684ef050a28f4532847907e248fc2a68a4909e6) (ReplayFast.packedGroup 6 0x16bc644805100de0664650880f07061e540e281d903824b0c64f82a5057e06ac0d087af16b906861c18199194207049618c9f054a0dfc40782bf16ae06840788ca5013a0f6c618857906ea18ac3d38245103622fc146855b0ce219e433b8c690bad09160cc8ca103824b0c64f82a5101e0afc36d809d041e247a0d5c383013a16bc6448051014225c42da81ab16b907060cc8ca1013a16bc0e08cc8838b0664650809d0b5e0e0c1bf81e315c216447044199813a16bc0cc809d0b5e417a0e0ce09256106864078383070a19b20ccc22302a21c2a04ec1a1065e3294407838103820e0c1c28cc11946323c9548cab013a46bc9398247048a3314627856d0036095c1508c9f03320afc65091ed0cf5066612b838107060dfc5778af106620ccc372409d870a0e049548cab19463294407824f038a0664627802d00f20e5c0bb809d0f961f4c40c885b118e4ad418192b7193e328466282bf0546177c1fe901517d613e4664925d19690e5e0e291ed194607144078ca1256a2cc464f41c5860607141819284838b0714238839702ad11c605a86ea872f01a46518397098e393c6274397994231cc034838507024aa4655838306fe4adc7278227198a313c30385170e0233220d0c32f070207041bf839708e233046518cc51c4a099c0d0862301d511c619792b5101e0e041c18cc11946327c18183071d0e32821cbc22d065e17e41cb819904d63d848e992b51982328c6648c9f06061084238467b83420224263c4c718e519b615f82a516491886033806b00410cbe1978397998207145568303844a0c0a197ccc1256a327c034832b194a203c1c1837f0b0e47b4840905919420e5c61c82bf07ba0cbc5ab862113bd0cbe660858721024ad464f91ed194241641cb82a7065e332231ec4bb179d0c0e0e2838306fe47b482c8b87060518860e78383070a0dfc5928b570ea22d722f8d3630e2517be26992c08b634ab404c807304e1169e0348038819f01a4067459580d226f22c7c58f10f6089485590591dcd163e78590591ac2089485583e11db1145e12b85df00f240548dc8e4c880f101c77e451384ae137a013c02b004e00bc69644df8e7215ec35444d5888a0472263c17f1945128678b86751d3511c639c857b0bc2336c45e9017103219d46754461856e26ec28e8a1e88b317c421c42738c5609ca224c46329b6028221bc037112910c60348bcc885f005c008806e8187070406142c38a3a0b0a076c4f301d90c7e3c8831e82cb01a40b244198f5a26721f7c7b7205505be0b78a8a87cf0cac53d43c3843a408a1dfc4d51f4d0ebe0829114863f1a2c18f43a983322e7a1cec59f199d0da62c186f086bb14cca714171802605c21accdaf24090d3e33684450cd509de4d387ae84933f6412441ad835a09dc9e74279a21244a213bc2770cb644145a8936e84ef46240d687b90cd618d49a091e6835b462497591d6834f0fc4944834f0c3a1eb4236835904ee069c29980190bd60d743c9878f124a09e4716895f0b36431c7eb836b035a3d621aed2890f5a11b41ac82770bd60ea41ae9362834f1c240d3940906bb1c947ab4359a51217ac8d794bf0e4a4d8c1d4434f9a1a0a0219ec25d23f10c8626b89f4861b21845628aaf068628c2166cbc30dd2376c0bf8e1e8507138426f85a7077d07fe2ef83fb086e216c235904083ab2f7c23589f683374a3421a4195805639340bf8009022906462c3896882cf0ebc037404f809e086c03741399ed637cc772408182720b3201cc039029e065401c8167032202048e890a703324d7c7f58e1712b106560a6803982ce02048538039014a10c201cc167014a02040c880391f922f6c0cc895900b23eca0b3c0811ae900e6040803902ce34cc0914167814a139c0408fc9214e2f6c218805c81f73a3476482a71d4102060678263225a0202073cec31d320c1c73e40818102033c0a7822323da028e946805c810302d40518081019e076419e80392666048c484801b01fe03ec0b380e7032a453c380822b251a2e4a0cace0b0d6e0824897822a82cf1ff47c386b681cf4a3407d8039019e02d4091801b03b2028c07f80e71212342a07dc0b5019e00e409180fb014602040cc814d044e498c81d85ad2926114c44f40a3816a00e4131825b01460f0c0b38ec91d423a341538e71067a0244085812301fe3afc0ca84a50942422c2158ec2832b2d944f28b73171a295418687a7107a073c8e440a380720d7412d826302ce098c210826701462d945b9833306622e4452a819b0ed9028e13184210102096c13381951d023c6474e81ff01460c1c1ac8b6f0e763c420cac2630842096c133824f032a3a0c74f830703aa1db420c8359098d07560758b6f03361cf4789419584c61084040842f0147033c0ec833d04b6099c131824f033200e43b6945f033610ac20c8359069e25cc5b68425029a16b422c929f045606544e8408184b6254c13680cf03b2082c131824f0072028c4c5897911ea09f404086810ad203ec190840903aa39c475d8e5b115a202c40292d704623ae20eac0a304b6033c0ec803911ea15a46d2826704c60754141842e83ab00e44c5827f0d6a14cc34d40a3819e096c0ec833d04ce098c10e821b03f2254c01c80a302464ccc07f8f4703aa453c88b828301d6353c762832387ae3ae2141c199128e0a0c70c84190c7a)) (q (ReplayFast.packedGroup 6 0xcbc78a400383d240f4107826d1cce011465f8cc3041642ac85f8213005215f412b90b910a2216442a885310061fa43e988c9118220340ca8d67210244ac2b182490e72144c80a85530556155c2ad85db0bba3a6c35086bb0f460af40f9800301b24062001c7d30136000c2d8809902f205f440a881300e606ec3c186c1025507a6048826d1cce083c10590ab217e084c9758f152172214440c81e9042239fc82382328423082c0ed800f03ba15849b98d6723fe09b4718824b0422128488d830526ed08ce85c88590fa600a403092ac83d342e442988c110b21f4c42890170afa01140e88cbf198600a41cd824f04b239fc45088090bc208cc2fe8cdb10460c1438d826f03d21e7c077901b100219dc338829f1d3509b6107820b21560f8c85f4213841e0834a5b82131ace12ec25884a70492398c181826c8427083c10694b7041644ac12484af029e398a106c213041a399a136ce611e05083e1058d411abe083ca5b90ab1aa209b46b1912b1ace0b1c25884a71ab63564181c68119290b1e6af820b1a82083ca5b826d1ac647fc85582c71dd23582163cd5f041609b46b1925900763c6c8ff824f004644ac6b390ab1aa215e485c885110b2214c80b87d311820b1c81e82591a863d2c40485fd04664ab466d864b0396060438d90c1017640ca163c20b2156354485c88590fa61fa48ff824f032909b61058d5f215635441368d6709760b1c008803b1e360d146b090b90606214c2ad86710cea19cc4608d4b1ab20a7c18288091a8635ec81e837584ae40521a2cd5f0416350410794b7066742ac197cee922bd0c0e6af826d1ace0b1c01d8f1b041635048558d51097615e41cd859703a242e4428885510a620649538801119223046a185df1aaa0c0c86a81dd060a0b246a58e31207a0ad42894303849e0c0a163c20b215635440f081db0b1a093c6b082c71a56096c1318d431f0640f2163c20b1a82357c0f0858d1ac2076c12790ab1aa212ec1cd85972172214442a88531192230416392a71a860c0e12c903d056a137a163c20b03b607842c68d612156354485c885110aa232442988c1058e3564127855b0cea40546a5903d1796096418288091a8509b66a08d5f041e52dc0a7826c858f093c6af85771a82165c33982f31a86096481e87390d4216dc2a9426d84160fa2124cd631e5639aa108ce571a96084474d424784320b1c0f042458ca24cca0ffc09d049106260338152824f049c0c48b5706962d820c4c35106862eb2093ca5f149a0d1453140c1846e3692005d0b5108a236442588650fe6210c3d081cd06ee14ec8d48719031245aca3e8697120e00ac1cf8079209219cc0798943117a216c43e83fb091202f406084c9024e22cc005863112810756233846b17f5024e231806907e207540498a1308ce091c5ff409388c60754181846303aa46c4293806901262834233824717f1024e136824508c607548d88519247e13cc3db94db07e20064034837515020cbc0ff87a1012507fe034846329b607543db923f09e646c428c824504da0dd400c83f115020cbc123837e8127072c38c815f216a24b48c2893710962114049886511b2119c0ff916a865f1c6419783cf08c628444ed8a0b139a27dc3ce86c1039a42d449691851096210c12a85f910ca41c4459916b23aa189c1f98a03066619921bac463048a0cbc13681d52362146491f84f30c8e536c03483cf049e186c1f791050c4e0e0450889f7039a0dd21c0c3cf03960dfc1ba846717f90dfe2338bd286eb1e7438c834b216a46144258843108a219445988d922d651f436086bf0d2e26243174333873a4e62136c46303aa01a400c89b108ce091c53a4245835a075623181d504da0ccc1ba847708d6119c1224375803201a4658833308c60fc41ba846b183d0dd61ba837f216a2f7a1bfc46b06650dd619981d506ea11ac1998c1b268e119c5fd4375908a236442588650fe6210c23194db00d20f3c0af87190a3e1404a3e8af907e640743a4879d08d6263c5ef8bfb06ee0d2c34b8441241e22cc35f862e866701a42318375141a0fc450994db14221e745078019136207545d985b50b320fcc8b5889d1146238c426833308ee282c7a99244866701a4509833313610dd6034934717650cce03490b513ed075603481d5141e1194199432f86ee0df459c41d588c6536c1f8801900d211ac2338cb1168e2fec60f8c1d06fa02ec9a3879d1836075423194db183a11dc60f8c1b0a3e1c641e7832f11f22e341a890d2865f305c3dd8c1b02be072c0dd812926062eba0eac51f0e32057c0e5846703aa0cbc1a5892d235224dc42588450126219446c850103ff241c0ff433388c60fc400c80691362280c5099347056e28340af87190666282c27984770266153c1978787109613844328ba68667118c0348a0f13b618ac1be83f11426536c508879d079e1b0445a88e300d2283c23194db14223d4c49f432fa16a0752150c2a106071edc31c834e85b716ec50d42a1967e091e31b87b7069d09165a38bfb13ea2d3211fca2d012a2a5a11ec09d018e23520e2c23f047a259a0e0c95f130503461be80d0835710944b541a19512141a07dc42101f5066677c8ea91dfa4ac4703409da51a0274652819907c630e20ccc09d0b5e22dc0cc824f029a4c440e08c7283330664639809d0b5e0b6a0ccc035013a) (ReplayFast.packedGroup 6 0xd0c1c48379908e201c10b42a184ee2a74005801d22aa08047ee800284ef002c0b0827700162d2ca6d82a108f22d1a150c00b16a61464a6d846309ee1ecc56f806913b617ec00c8a4b084a02541a990630542234c2d7913a85431c4c20e842306f24a846f2427780160a8413b8b468543145c00584f729b64d0459c82a11a1a2d2a150c06913b60d2c591846d167d080e1728b2a81f7080c001400b85422d2423984f316861b040058b4b0a122ce427c806913b6139c16d8a9d167e02f43d280191496119c4c98adf0396186459582e7103a0d0c94985af0d2203ec9ca866885b7073c16d400b96921e7403489db05422cfc05e84670032292c2848b3913260d2c5918b470f6e11e40ef854d23322d1428c800a8a1311cc2798b4305422cfc5a489cf035a2d1a239c473230211cc5a482a1153a06b45a387a3167e01a44ed8b470cfa00640e58a4a88e70a845a4847308f213e659c8b3f00d2276c5a384f90b6a273c16b84751686017c1b3447380d2421491f8b390a1213e2150cb490542139c2768b4308e62ce423685490a9e30943c38b4b217a120429a934714962d1485a93b528f911ce15084e7171d0a862898b4708e610f415045178032292a289c06913b6144c59c9181153a018432385d5169216d48638f0902a2357a289c06913b611ac5a481630a130b9c59544658c5211948c743418682295218dcf5f063514065c693211839014e02980a083ab07545d944f996722d1c59f839313b5138604481cd0396272226fcacd13822afa26dcb7116f22d5ca788b7489932c8c553409d813a17c20f5c09d03d504f604e813c82ab02740aa44c7813a1c9a25fc09d0b81128604e8874891f02747ec4489813a1f72238c09d11a90e8604e83a0863b027418e4459813a2b2a220c09d1c71108604e860c838f02740e343fd813a136a1f4c09d0b590efe04e83be878702742f243b9813a34c21d7c09d0db10e9604e8a90873f02748ab4175813a05d21b4c09d06d10e7604e85f2872f02742844395813a17b21c5c09d1f750e1604e85c4870702747a840f9813a03e21c0c09d1d110dfe04e8f9486e302746be436d813a38aa1a2c09d1f590cbe04e8d38864702747be431f813a348a18dc09d1c6d0c6604e8d1c80b3027402c4303813a0c62171c09d0a6d0b1e04e92f4857b027484142ab813a17fa13ec09d259509be04e8df684db0274a1d426b813a2d02126c09d0715092604e91468467027489e4221813a4d9a109c09d1101084604e9362841f02743fa420d813a476a081c09d0205013604e804c83e7027430141e9813a1e620e4c09d0391077e3db84790a4e15320edc9bf08ce2af20e0cc1b183e2f7c4968a7c82430484863419b95522e3452a89e516fe1e8c0e5867c82e30274a0e868482db006c90086b702da1022090d09502420bec975412182e2048484a836507e211b429987bb05f644cc0ed800f08b105c684a836517b5048684a836505f647fa029cb8d1716273c5bf401d803a0be4366819b02e1007600e8c2700a604843ac845f0336077c0e0405380a6077e218845e80a7014c00e8c27010a1a9422f82f903361c4427a81c19d8a353c52d832283370f0c22f40539f0e0a4c510401da68206ec04e9341003a07a4098845f1f0e0be436687a90ebe3d440ef86570382527c14a8293077207ec110836b18fa123c1b8401d88be3e1c02982930786066c33f801d1441066e22f83c300a6021417c86cd06e605c627b924c80a74d0404e813108be3e1c17c806906da0dac3d4853903e606fc02981710f1e1c7c3a78e3b0e42066c9a7896f1f3a1dd20b8c09d0f521b345e38e29120a1d940b8863b251628220f9c09d0f522a4418f940083d304c422f8f8706263ff499281e906da0c7c7bf41e99f0e1ed49a88daa83bf0be4445867f03770dcc042836c833702747d88d30832b3e1c17c86cd0f6613dc298870f1f8e0a4c4cb41798f720d3a0b3c09d12d904ae31380b9178103ee30c923b013a18643d588ef0ccd026e04e93631c5208aa04cc09d09a61fd2001c20b0006026404d93130ac641548e28151006a01a47ce816704fa1e4c3c484bf23b208dc46b83948137082c0018035013204ac04e820b0006431c04c91e3006a01a407d94ef215626a47ce806f02ce451c4a288dd04fa1e4c0ef809b11fe4abc9c99493029a150421c81071eee0b8a07dc0990416000c8f1803500d226a47ce806f02ce251446e827d0f12077c04d854d1f72066a04cc20b2156000c1059055000600d4105806929de02640a694928133082c001803501320994131819502f207842b183af013a01a48a34099800600d41058069013253bca4340b581f6028204cc09d0416000c0ca803500d2026405a81bb029a05e48a3831b0c4906ee105800300d205f601a94ef292502d6105806902fa171c0ca803921f2426405a84250eda52f41d2409982fa42642e38195013206ec05a84250eda03aa0ddc09904d6082c0018069135209320cac20b24b6000a0bcc20b000601a42b2817882fb000c105840305ae00d40348179a9de394a095c0691f3a25ea06cc2bd20b5033e07788e88137392c727825b244a463204cc20b25da000e105820f215642fc13680031ba64a048998bbf0076429c78a903d1cfe496412785e104921ce406786a31acd000e136820f04160834a5b90ab0006))) (q (q (ReplayFast.packedGroup 6 0x332c13b8069006201c462d8ce7097200e463b4071806201a413b8173199612d4100803918cd00c613b80cf006200a41968069007209dc067803100520cb4034891500e2332c29d818b04da0f841e5885b10fa121420883a52072341c690885500f622a464e852502ee393a136c0cf006200a4665857f1021062e0388ccb19060c7c64340cf84ee24540b980711996316c676818b19cd00c613b891502e601c4665803118b633b467380cf0317302c2088cde819f00c461e827719ce332c25684b91b023392018c277199600c425a820105120b22018c3f900d209dc01880cf0072320a067c07104ee348448a802f05fe0fda018c3f900e2332c1fd802f063e311c0188d25019e346c1e3835b19f5033e0388ccb005e0c7c0188d25115e32340678cfb00921efc0c540cf89e62852018c031199600bc18f807107be0f2468d8cfb00a2051c0a8826d19a6033c01043fb87f201a448a807119960ffc20083fb00723204643888510fe229463f885b0792306463c805918f5100603483f90072416461b43ff87be0f1c1fd83ff007230da1ffc03906b631e21fdc03919090fe6665806904ee24540b9807118da319c61a84b510fe221419688a5005e1efc42d8c1918be2f34625804907fe31741ef8e8518d50fde2088d02863f15fc18f43a5999615fc1d688551152245417f88851a22340c67a80591a2d0cb6665857f02e601c46368c67063f13f444242ffa60e306213bc91502e610946284173922a332c0b9857b04ee0bfc0168d45075a0a8442a88a9110a0c7c67f840d1a210c7e665817304ee0bfc016857b075a2154454888510a21efc18f832d081a345c1ef8d1f06ea0f84620437586b601a45e68cf50092322a196c059081a33d41e58049188210c4645431f8af60a8465642ffa51a0bfc66f827702e601c4665853f063e339c39b88851152230c4798c970a5e10642008bfe863f0fdc17fc277199605cc653841d0a7e0fec43688a9188909de665827705fe0c7c164928d19cd0c7e17f817319960c7c19683a5083a03fc1ba83f7881a337a1bac53f0bbe0fec42d88bd26d20dd466a43a5865a0e94259841d18ed0e9620e8ce4865b15ec29f84bb095e320407f83a5081a3404807873906590e9612b832da6d2336218fc41d063e00b42578d451a1d0c7e672849d19c50bfe2a082fe809314fc29e804885ff32f413bcccb096a080e9468ca680f301e429f853b181e092a0b9c071198d041e74283e1188d0166269844d077a041c02c4071865a329c1018071199615fc0b982a1094a12d413b89110402344417f8cf524da134c2b4846d07750bfe1e5828884ef108c48a417382e63142101c071065a09dc0b98ccb0406329c2bf82c9054231941ef8c6b07c23f7461a42c9895e33a2101cccb02e60cb403884231216244c478857f095e0a82038c071065a0c7c0b98ccb18be240466f8c7b0406108c681420385fe1cec9738cd680e30cb418f827702e6332c29d845b00e2080c66f84bb08e5080e665817304ee0c7c1968071040615dc22d83a509f2080c2bb8071074a128422d424b8a763042038c45b0a7e14ec62d8c5f0976108c81c8c6710a2215440c885b115201ec1fc83f70a4a313403885d90306092c62b830506260b24629420388b614242788c5b18be31ac2c0865f084640e4633885110aa216c454807b04063134398931889e3142429d84f119be11ce21190391a0611cc42a4509897613e625c842319cd13c6250857f0541128629d84231826318c67344738302312222dc90b1202244c2bf83a589760a82196c31f02e6332c20f832c86f314ec61f8cd118810cb62c5890b12020cb42148910865b14ec609886d1152499448b84b918210c7e207891485ff14ec48e84b521f90a86609886726e10a260a68c4084ef05cc665825d18a22454648841f194e09dc25a8423197909de2bf891504ee103c656427799f24dc210bc4f10f66266a101c53b0a45080625a84bb190505ce213891482cf2294292414b810e12820a2c4f3217a480c3d98b53063e536a087d225074903ee0e78902819701ac0338166818701641de400b801601a44ed80cb05ae0bfc59c81cf01f60e2419580c281f701a44ed800b01960c0454e82ff16720b5c42587db121a2cfc07d845b168d03ee423880700c216e410b40c3821e01a44ed800b01960bfc59c81cf16560c0454e82d701f6021452583430712212c3ed890d167e030c3138637168e11aca50410f89ee002a061c00b01962cac17f8b3901f60214525834300d2276c1808a9d00c2353c034800b01960c0454e82f90402043c06186f90005043e18080350491030e00580cb16560bfc59c80fb010a292c1a1814b1c0205143d98173168a06fc00580851496032c595810f00d2276c17f8b39039e0b5c1a18389108a2364423882b060a0be459981e901861c948c58b4b16861a5c84491ba81f701a44ed800b01960bfc59c81cf16560be459982d7166a0cb41448389108e20ac8dd8b43229e2f2c74640cb801613dc00593411672032c5a587a100d2276c0e78277153a018407d85af04060de41c8420384ee2ce41018a9c81f709dc0658b2b16722a7400582e501f64b745a385b91d6103ee38886c71441032e13b8a9d00161ea4065924d21861b3407d40cb854201a44ed8b39039e09dc54e80610b5e032c5258b2b05ca) (ReplayFast.packedGroup 6 0x2e843d480f5172a13d43a386cb19661c4c2cf8231073a004a07acae903562e8400c8a5900d227ac0e7836f16ba0fec0f28239236603d441488270c86254c41c8843126608b45b58a6702ba0c441c6423986de2d748638b7905c208e21fdd1e301eb01a44f58b85017a073c4a8846701ea08e611c80a086df2ba411dc1f512f2076436a4239835605845d041ab85fa2de4180806913d61cc43d0801916a613dc3d994db14b2118c2368b85017a1094206899315d206ac1b7823703b2075c060808f179a05620d5c301035608e411d81d903ae1e6c4b182270e250846155821107d90fe63d287a1185d01662298058856f0adc230852113690fde50b819287db174c4bf85cc87a34ee42338b0e840f200c40c8559242105d60ba8206879f13d487143c780d2284a1dac59f0749079e2af856703cd0ebe13288e6874b252c4bf8e26874300744d5420384060f746d043758c360dd21bcc4bb1dad01269cf804886eb25fc33443618e5a430a19fc2870e5d0cb60f28002863f12549dd905a86371874305831a863b1eb42a542ff8032048a164c069026641bc85e815700a226a44bb42a187963812144c3b310be0fb2141c683144103ee3d280fa84ef03bc310424582da4ce2101cf851ef60f446ca420196261f2c94a41b7889e3e620dac701036a382c71341b5836a11140db8479127106de3db87010742196c2a641b58a66172c35a41b18ca6173a0d2c6af0d5a19047bf41738c7e3e620b6c197034a05b41af801c82db1d7c0b993050d06065c35787570e9e06945e3863f0ec205b421c41a58d060a74008928306be433a0cbc6832669062e26b83ae82db1d843ab8683053e3cb40b641738d0605cc14f8011235905fe0c08e0682e70d7c5ed416d80361024857856102d9050622883ba81a3050409f814322a9032e87a90f3034a032a003c00701a1058e00387ea820f001c3fd40cf8eae1d3c0f4407f89262754248407b87c6352a03ccc430a16539a038c993036a24da02cc283077901260cb84be800f001c10140319f52115a003c0312502001a018c007122a331c0b1841118ea32b401782ff084a12dc65e402d80fa01fc1b6400780f22454206807902c624541018007005a32041ef83c707c2321463c8e85186d00b60039343019e058c48a820318a20f3c3c0853f08da11e4016807114ea2f4c0248bfa805b245423c846d005a001c9a18079040631441e787810a7e14ec2978bd7181200c4024c17f030245441ef8d168063033c1018c5121722154454853b0a4a3d2c64d402d80f22454016840f000e080c68d83df1a4900b60038079122a080c2078d1b078e041c67d4007819e01e448a8c51040614ec65e8007005a060429288a5115221f442a807b2172103c03c891519f6016468a402d922a151403c8163040600c463c844d031630dc1f18c850b061c042cf8db50b9a174c26b865b0741001e628820300f2058c48a803102e6001c642840f190e42e40248850800f3144101802d0a7e14ec29e81810a4a229445588a90f7e1fa442a93710aa2001c1da418b922a151403c8031089a01449ba904f17620cbc1358d530e461ac2067c203019e062c25b84a71a2e34440d88cf5036e05cc68f41b78406062c25b80cf1a2e129c68892770061062e06781630406320c640849f18fe06c463c817303163212024c7bf0796012461b936518e106c603c80591229062e01881630406320c24f8c7f0d02033c2df8c80819f058c0c5820280f3058c10181b1019e01e40c5c4b10956320a03ccc510362062c60988690f8221b445480cf02c6080c12283c707c201e463c835b186d01e603c837506f1062e06784e70362058c1018c510a76340c63d818b030214944548855140e0f1c1f08d0519e20d6c1bc40cf8362058c48a8c51040600c429d80cf1a0631ec6808181096e14944548855140e42e468282771a0d033e0d88163122a3144101802d0062304c43688a9036e080417f80cf048a09de380865f04970554573424584063144150857902c6347c1258c84840324540d88163040600c41008c83093e31fc1228c8507c630dc1e4809918f109160d8891504060eac1228030840306c448a8203075600c425b84a71a22080468f8245863a1c040aa8438840324540d8820300620f8c62083c919ea026626992e308a602620dbc1630406314468b8c81096e092a0d8c5270362245429f853b08da2fe20d8c1b1036d062e0b18203031631ea0dbc9150a7e14ec236853514f106c648a80310efa14fc29d81b703621ddc100876108da30346c98b82840324542a08163040600c41008c81093631fc2368681092e0f7c1e38017190a437c63c4201840631440bf84b119b1062e2588d0082c700c429f853b0a7a08040b1925d1802453c2798d0d0d69058e01881630d0243a427981451a4e1ad20b1c1630402042c2938c1500324b3c287818b0f1a13cc85e420188da24520a2c6cb0289058e48a846d02c5062e01886910efa14fc0db81b10eee14f45fb8a77180e062c5e24163840200c41e7853f0a7614f4136824500d2491c5a98a0517ee30045c08c050d6a077c09084ef18062f54173816284db0064484424596a625c2100c40d1229062e19f88fa810b4c5c3419333048a0d8404286b482e70f2410140cf990e348403c8d0680f7128c24340718a564faa018d28d02e6)) (q (ReplayFast.packedGroup 6 0x272154c31105510f363d383f88283168c0a041e785ea079a1dcc25509810ed625d8554875f187c21043978abe140a1c7c0bd17f50d1e2498d3e866313dc35a418f84d61ae2070c0e11ca238bc24f8e4881c3038425b939a808f011c00c8a2e808f05dc02383b515b1011e023812115ba0cc454c818f08f611b44e2908d1591063e023812115ba0cc454c90d10a4e2b5c0c7839686630cc456e804700d200640d689c5145e2b640e5879f01422b3c19c8ff715750cc684780479586006451781cd07722b643d38331008e0e3a198c3af003228bc561834706622a649168aba8793427489c404787924a341e68046875f0ee400c83ae879b2b0c1dc8ad90f4e11ec23689c523d62b221e4c3b915b211ac1cb43b9a3560ed65678a2f08f2077c1f8923f15ae2b7427384f315a6450c241889d11123d7405043af95ba28bc0348ad915860d2c4e2846b16462b241d2c46d01590e5e03489c486d700641b54369879a3c221adc3bb07310b761ad8ba916f20b745f8435b96162bda194c1cd039e26b218bcfa9121d0b3e5da922e85631e346ef83b905a1033627f824b2185022e066802101161172125c5c306d108363408de683e738541b9408b811607220b8c171092d026e9e68102809b003403493970099010e1258dc7201a093c79b8e6f1d5e16348e88043083e3a8c106828d1d6a0a1448e885103ba078c8fc885b0022026ca0986e129ee53840f9939d053e0a7443585450651026e3a9875b0136103c30593f71d4e32a4755428d8b1a0e5c1d7875f28260b8a106cead1d46093c8fc83e11a99010e806865f1d623cdc127820d20ea4c440219488841b4034127861723f2403432c86611e6e093c2c691d10496107c142820d03ba2ef44cf83170135092e211900c83e31e846cb894883db107c05641b582722e420d8c73709722e420cbc1b51e7905fe01a803f02b5041609982c909c50406895925b02b502b6946804680ab1a0c0b686b8808f011c02a9059113d01566ab8047294a3bd2027c4450495011e02380ad02024a34027817f09a64bbc282926b00aa0dc2027d28d1d9e013ca4b4047a51a011a080d28d0202011e703828d009e065c77c897f043a089472f8ea903e2011a080c101009e0a344bf80411d9e3bdc2c391ed032206c47548e5f1dfa12d408281ed03e23a4c15f8b5a851b4a341464163817a22440b1428d815a013c0cb8ef92952161c2b5887b0326535a145c5911e5d041602781971df247b4754803f0b0e0a9c15840ad815a3bf4779804f020a381c01f928d1d9e12940cb8ef923da161c14585a71b9e42e44288819051a0ac674981e1160a25fc0f8428da3da3aa45348b051cbd0a2e77d80ad1dfa0414703804f251a3bcc76784a5032e3be48f68ea925ce3af41588d570ce652a42c3857f0052167c5f783ec820b02b4080928d020909c6380897f1c16252a0bfc04f282d04060278a3c815b013c6ab80ad14763be2056c04f251a0ed4a54404f82a24a34754814d1c0e3b3c82c8ef9006a02b474981011dfa18f40278e5e82033aa40a68e07015a164401a81e1265e05fa056c14d1c0e02b477e810124b502b6767814d1c0e41640568ef883e33aa42c39059295207b42c38ecf0b3e0d6c1d283ed20b6355c77e86db0e0e3bcc08280290afe12943398e07007e474407e92070d76093c42e8305018215b449086451dd610f40f886a705621f1475e82591cf107c661d8ece83db2774a5488b10333167c9cf41979d9e0f8c6ab40ad9d521a442d784bb25620404388934100d2051c5e680ad0e7d05fe0238e5e820b3b3c77990591aae3bf42bf8105295205ee2c3859f07d9041636d870909ba3aa205fd28d245d011e74982a505ae03c410581e5057e011c1158d5726be25fc103882f05da1b6c9468a94808f089c77c8e93008e3bf431e8a38808f16bc16b81e50456011c74982bf054a498c76783c91dba0b3c5ad40478b22041410d8e5f04463aa4113820b24c63b3c2538ef30d0247a44948ebd1d9e00bc77c85791d2632bc15f80f1054a165c176882f106a20cc4018819215222ec0f881ed0516044c2de8047017e18ac0ae830702f6041e083881304e10416749821b1cbe089c77c82231d52042c082817f24c62c220bfc2231d52089c77c821b1cbe3a4c08285911dee0afc152930f032e05fc72f8ea91d260afc07882a524861acc89f86710d022d841468ef324c6207c4418ecf2152147c4aa41979cbe3aa474982bf054a2f9c0bf80a10dc63bd47058a29240207ac3b7417f921e2d6a082c10b1dfa34bc5e74101844e088c085821b006a041408094db0331040675485910d06040435b4105844e088c0858105032e0662082c17f006a433c3418591044e088c10d845f053a006c08284011442430c341816d07ea4932200c0690d720db43a6817305c505fe36d821b044e3be41118ea91dfa15dc159831f1de603cc2548a2511b642a49468ecf005e0462080cef702161a0c8678401055e3af4982907504b2373c0bf8efb1cf200ac3e88305053e0a6c08080ac88031a0c77b8a21003205b475e831f03063bcc2518a5487ff122c35b43fb8b02527418083ec873b16041f6436f8d4a4442188c2b1055e384a0b9c64102e508e675081831d5d08b679a84cf1e01080e60e8b0317bd05fe0bf8dce8357159c2b083ec81eb080c4f940138356) (ReplayFast.packedGroup 6 0x93c8e68dea80ab025c34180d1005e1fa408980ef245603b42c8828300aa1adc09b8ff9206e113c7bf40ed8d0647fc2c891e90c221adc09b8ff9274e117a04bc7e9022e042c1d5905301da034401787e90226002408b80b90fa6025c08290a6812f042c1d58421097600bc8e6809702763c648a48d7b02cd04ee7898d630846101a076c0d10fd2045c08583ab027603b20b3cec91bae095c8e6413b9b4e00d403494bd0a0a0922082c25b04c618ca076c10b0756414a068c02f0fd2045c25d8d2902160eac07680d11d3e041482940d181a203b401787e9022603bc08b84a71a52088c10d803502763a5434081658b221adc34083ce827716441418055219e07ac7fc92fb03f607145194135891e1882068c7e9022e12c40178d29094e03b4111821b01a10416111821b063d03b6076802f0fd2044c0778117094e12c425d8d2907560414431859102760f8c6b581351b5104ee2c88f291fa604d6141868325821adc7fc82f7125504163f48117005e34a408980ed020a03bc253810b026a04ec2f7815582aa0b546b6415587960f8c792413b9ad20f8c79341358b2213343ba8ff8820b129c25d810b1d3e041472a83e31b5904161d5849509a62fd2076c227005e1fa46948117097625fc08583ab01da087411285cf1d3e0c7c82940ed844a27b2068ce97063e3bfa05cc4b7022d011e00c8b3a806700cc00c8a2c806702e456880d1008e1b0456684eb00d2270c0e58aab0d3a00cc560834305ce4a4a068c03309ee2b040688d0d032a2ad2068c033158213dc5668aab01a2343456d40d1868604449db869f108e209415d40b9806613cc56087e515b602e48a786cb0902041416b8987028a2b5205cc0331582011c05c82e7155502e603489c3039600cc56087e515b62b34290869906962a3c3bc84ef2525014e1ab8c26806700cc00f805306a6048456d4053959a014c023817700d2270c019823f0396048456d879d0a421a645d18ad515561ad40888e130a4e03447b683a91be9014e0908b5300662b6c5558acd0a42007c1a9817700d2270c11f8111031a1fb444c852715aa450c0b28ad08067425403489c303960d941ab8adb15562ae49a080470f3a0ce4566400780d20fe404983a505ae28a401981cf0126017c32387a70172037c3ec8849228a1f6c46987d510e641c46d780ed00a6002c315893504e6424c92a8db70aea079496d86bd000e1cd4185882d1c7a2bfc5fe40ed89e64812029c2d7145200cc0e7809300be191c05c80df0fb221248a28053158e36dc175847517f9014e1958019145204c416b806b270a014c54085331f5e4702029c2d7145204c49c2879303ea257409a8a7f00a502e60498a2902620b5c05c80bd03920e946d78bfd01da0b9c029403380d227dc01980bb017a002c5e98b4d0a221b5c2798d91059100ce03489f7003229b40e58be100be04ec5e9846d02aa2a143218b4d29e614440198d0882ab002c315898082772f843148980815311e4056402b8056031c09d86f50e061bfc1c580a8827700ac063815511ce02a601580c70276162476291d303c64bdc00781a90886374c054904d0111058e034866e82ab06ac0aa8994827700ac3ae823d084602b42228c9924f21c1426a843f02760da2015c42900561c1420f85e2809f03cc27d8b1302cd00ae0b1804f0056188c5ed402b88263bbc93d8e0f085a374c0158e330b124a4478184a301e63464100404f8e06013a0b1cb691e1d050600c87a90ea60c0c15c83c1001a4c6c3d4875306060ae41e0800d0ec6058c15481411f860ebc8fb42b98f5232ca154c7a90ea60c0c18d414187820aac0a0845504ca4be421941638a66058c154937b25c6157c2b384f312450aa61b38019077a4d74123c90902a5058e0b184d3063906ce973815a82c70eec1de85691add04a60bf91f6824b167c1ce40ab81fa0bfa04fc247001a2cda00fc2a9163601a44e98b15003e118c00c94db01122c7c36084eb013e2c843ce83d1268e2c7438c81f70e862ba204fd42d003f007c00c8088803f01a44e98b1505522c6c04f8b21024205845838b1f003e2ba204fc125162a0aa458d84e901562c7c04f8128815701a44e981cb162a0aa458d8b5329b60074293846d15e62c74587837b0156057c0b14129962a0aa458d84e9024a01a44e986c117ba2c749a38b0f271a02f41d9888f1126236443b8c610ef6112a092cb1500d2274c1548b1b037204940d9812915e6007458f86c109d60ae41788b0685731e7429081cb069642d4a0f87f910960b5c08587db22410aa658a84f302660aa43dd9343057205948a78747106e0cfe44d83fc857300640448ae902220aa458f869d218e0ae470981210d250ae615490c705f64dca154c019160e0aa458f8b53003a2bcc574808905b21fbca0342a9960e01a44e980190112072c3f28b210da6148485a8699108e07c44128b1d05522ba41b9811105ce0cfc15c444fa1de532a154c08916422c1c3d081cd15f60ce4574417185521d9a04dc09b02e10e4617585b70e2a0e443bf882085e30bc486344219b76375c25d8dca86f33c5c1bc8e0e86eb42ac1ba8bda881b1b7402344018c364b921fcc9e514220b9c4fb4243848629c416c82e7176d0fd612b8930840f03c415f8206862315042a2828d824238520dbc2650519038e07181b6831304bc0c4409d8d92)))) (q (q (q (ReplayFast.packedGroup 6 0x236036802b064227d48f184d9076e2adc168846f228246dc149899e80db186c01580d1005602346d780c308de01b2061ca5b02fd01b6015808d1b5e111430d8a8500da030c0b39035207e3efc346858d0ae617a46c281bf238e0a7a046c0c30c3605fc2d58a5b17724a7c22b80d30bd611bc6c291b7011a11bc2229167127642f40158613133e4fdc24683250c4242b20bfc4450056186c435417985224832061c17f03664a6c0bc80510056163413291d103820d140e184c501860dca0d9c02b036505fe0bf92ff038905fe0bf802b0c3645520bfc02b02fe232a0e2c02b088a08ac13291f883831e3c3c2834e837327ac7cf801e835b29ac4d741ab8eca3b7c3b641a584260e7a0cbc02b0c1218547f78ee105a505be132816e832b3e741e7418da906193a0c4c05520f103de07b828e826f458c09b41878b0a0fb20b7c59d0b360e0ca7b415d80322962084c1090c410516889811f85660a9c6fe4105a2921b7c82340ed80f228a2041c0831a25037e1168dfe81bb09c40cb40db839e07344db40c7817a0276314906d172d025e2d0858707d9014e4848188803b00749a08096803b2e3400e8033183a0ba4029809700d2283c09085010d6a149c2ea8db7268601846dc81511e91014e04b81211836307c38c801914fa147c5c6835102be025c00e803300d2283c0e58061013a2fec0ea80bd01be3b043ea87d7012a226446c8b1528fa434c2408c1d229e06540298c17175e047c5e4409d99c2007428086b50baa36dc049846d1f9d025e5c6801d006601a4507801914fa072c5ef834305ca0e2442587db121a2fec04e8c1f012e33849a380c6813b006453e8bdf013a2e32063c5010209025e00e801914fa2f7c85a884b0fb600cc0348a0f0a3e03b200ec0c7003229f40348a0f012e007c04a81cb171a0d345a994db0a32118c831884b01b62f7c00e838881b70bf4063401d818e025c16c801d175d031e06d8097018e1cc400c8a7d00d2283c00f809503960e1c38e81c110961f6c0499347071e0372063cc1f012e007c00c8a7d171a0d34063812117bd031ea168c1d003229f40348a0f0f4a031c28c8070812f025c06dd18117bd025e04b81ab1b322ebc16c8b8c812f025c60e81452972025c60e80db108e238c3d28145182e006453e9227171a140404ec3430a66031a04bc161171a0c040a28c17003229f40348c1f276e211c5a994db1b3213dc3d9882b175e46cc8dd943503ca0a1c5e48361013a05bc04b815d0b921074546806700d6188407c80c119c24f320aec41d07a5051600c8a7d02ba453c240813b183e261c0a28c1a82bb13cc0ae8d0d183d05765c6801914fa0d2c398815d0216307406d8847104a4c8415d415d983a036c42587db108e238c3d28069141e2e3409184f31a12017c10f82f511362ebc68685010d86307c12f86e71fb60f945e4884f001608dc13f40db8f4a006453e93c91719031e0c68069141e073c00c8b53063a1eb42a68a7d09e6118c60b80c70122025458a8623251a11b40d5843917f60e341f980bd0766212c43c8446818f1eb42a68463003229f40c68069141e031c00f8993017a11b45fd40c78f5a15342318069141e06348cd800b063a139c5a98c1d09e6305c36082db0066006453e81cf070e27d40d5838d2526211c425869110561fcc3ed81a5018e0d7c06d8bc9171a017c0ae9435030e2ebc0858e7a834b118c27381a5083e1db20d5cb031839069660e8069141e211c425882b11c61f6c06380db00be0e642d782030dd9031e0348a0f037202f40638bfb175e28a4162418d8f4a2d4c60e410583e2306a076cc1b121a4d1c5fd40c7817602f40058a8517f500ae4d0802a80db17ac4c693df1b0900ae082806900da00ac06386231dda10a44758548805706ac2368427031a4a342998121003201b42c481a5005603b435b402b8ebe1a0435685f900f200ac2218b1714da0d0437941ab87e20636238806d80da2bf45ed406d86660bec03683f100da14cc0d294bd00da14cc0c681a5829e0c720c6c0c716a211b4063806d0f5a006429981650bf21bcc21383330446366c37d818108f9059619581650ed105de04a8b2e80db031ca7b801907f60dcc352817708da01b46bf417782ee13cc0a8835a82ef23f49bd94b082cf15a40fe839682cb0cd439286a482771ea418084f50e8e453c00c8cb312561a04357824b0c7e5304839890902b504de234907a824713cc91e40c38426048c0614105820a186c8af41239b0a072420b841b26b504160828401035a185c30d8137084e108c0914137835a100408286170c3604dc4bf922e826f10b421481238ae2068a082c617020a19844bf8122820b25fc082865902470dd49174105869e25fc0d68105022e186c3524117883e411202cc9090442048c07f8058820b186c1b940ed88462d4a068d4c922a902e673e8dd104a23b0a04bd299215a0dfa02ac7e9022e00bc6948055094e3a5401787e91a5202e408b84b1022603bc02a84bb1d3e3a6474b922b0d020f3c2c8852d25210156068802f0fd2044c0778117094e02e441f809700aa03b4141873102da04143418164820b3d948ff92fb049e0c141aa40ed80aa025c34180d1005e1fa408980ef0b220a0c35b8ff903c21d3417181a5001a169422f4055812e034401787e90226002408b84a709621f4c02a91ff0516) (ReplayFast.packedGroup 6 0xf3c08180cf003605ca03ac5e111a220244298305118231ba002c04b0416016494680011ede10c46fc802d20b2383c0328e1107b602b42bc8dbb073600d407c80671322001c2c88443087238040a5873d04ae18841dc808901de37ec2fa807511a20674428800511c2023406080e280eb01a403c81030d0202640b983ff21f50196016803501f2012c033928d000201644c8800720b206dc221833d00ca38046dd8e0f1bf615e4128807701120674039c623250e01e2032c0f900960cf402c8001000e06dc2218069006a019c946802d1ede264482c8151096e01942078cb10159019625b80651b8e374c6e48a07055e059a032c4b700ca281c017885900124b42032cec51d623bbc15790570f9d00be2bc8065033900b601a804b00ce4a3400080591322001c76a80590096380c6e5818120b23b5c7b7806f01f2051c01a802f005a03bc07980f1026a3b443198e8e805f482c83a8e731db240443e880e9077100b602c8e031b96060407c81511d463dbc75b82af02261f7c3f187e110061f344189323009639cc02c8e0301f205447518eb7055e416476b84311cba165c6e5806f041601a4988815d14a226b4127825d0b6a073c7268ed905da001403a80730c920b0406881ee8003001c946804b00ce416407c815100b200d4218806901224c1401680cb0c42020472780ef049e099c05b80011dae380c7398e5d1db23b54845901103a617842cb8183055e1cf446f891b20964704519867111fe0a6c52783071d1d000607c8069005a00d4025805902a2001c98280cb0102099c127862101de393c2c8928d00ce4164218839b005e38047078dfb1c2237e4706873d2022074c2f085972096336c33888bd118a405c42b800100f21ae435b87a9027635cc3b540018bc2383c46883db000202b44ba823509ca05542298307156237f2017d305016e00bc06980d701ce060c7388ec51d8e17f48088a07130a2144429841110b6230475d87f719b5039e0178ec31e1e0abc08440d7822212dc03c8e6519fa18cc3448e9901ce1d2a069c0c3096e01e476186330d120abc0738a4e818700bc08a903110aa281c4688f14816f37fc7578eb11d4608e425b802f0f86281a003c0f9000e016494694bd02a20084940876d0042360c0da400780b24a34a5e801d01f2416403780b702a234248028093000e02b46ff82851d5e371c207849503023a9c0278eaa816f52f400e843b297a054468484f708da4b8c00394cc810301a401680b680df4604025c0f902a2431c82c8431000600d40f0856324b601bc02580f900d2034c9769059028e054421880d70202020447f909f021e130c18680c281af42ac03480d320b2035a080c03503c2158c855925b01f201640348aa1032a414c39f40f9827e01640b581010232416490f87112622164486181c3006a03e4a6d92af02ae1e6c2fb82412502297208cd28d02f216440be81192402248a0bed0592926382c94c4179827e05ac02c90591dc504060b5843120b2000c880810082d74164034822302d504fe034813f044641640b5c40302f90406080840c827f431c00c813f04b234341b9413f80b2055c0108035011e13140e1905904263d14898840b292501669469059029a006409f803500b2227a0aacd09077904663409334815700fc0554109823240c47b440a58dbe1cdc1da4083a7562f6c2c8942b059d01f60aa8f231e420f5c6b2404d80d200ec13190a50ac6008485393971a66393c17d87450e65012678a8f170e6e3c3a01ccf4d245e012402e4021a18e00841318bdb1f820dac18294af00d200e40108dff04c62f6c751839b260a3ad49408eb31f823ac48538f33043639640e8859707b602b421284111d5e3a9c1ef830f0bbe3ab4755893d1d1600b4084402184c642942b190a717b63f04034803b272e020c10d8019016e34cc727807d00421ccc14e836d09ca524a010d3fb04c6429c01082fd037500861318083009a429c10d8bdb00d200ec01c930502d6067ca5e90c7014a00840bc8a2882d7098c0bf408384c6020c0b5817fa18e0dca0b5c0a500d200ec01c89608107098c5ed928100d24c1400c808302d602b400c842527f61eb40f9416b88c624ba0b3c05510b104760e7818c808f03fc023405980b2524a083ce9d1b8a09547364065849e4c4201bc11d006e11e4056806500da25fc7ce923f029a0374083411d811611e491f87b7028e431ca6d80511542132c33540df9a7a4b0406f4037806e40242c293d081f301ac03380f8820f077c0498d09068d034e01a94ee813f086404f40d186fa041a061d28d299d022e4bf806d80a24f3a02dc7ad08da1532028c05100b6118c91f40518c3601b402d846300a22f6ca43406d8c2625fc32b865d04224bb4850878d12fe195c309802b032623b42ae83a080b7186c8fc81ed00a208a405640518c36457c4bf805100562ee443540518c2e01b4015863700b64bb44bf808b0b5611bc08e893b0c36267c52d84d70ad6014403584050d6a006c34787f1052e46dc94f408d82d60db2045c05b02fe4bb202dc02b011a25fc115858d01864744046802b018600fc03685ab273e016c31b825d12ca115c0188197052a198404540c3805601b42d58de8811b18dc046806d0056160432e8211024a179c1c28317156e0fda046c02b011a4e9c0c9858b24ca104c23791a51b09)) (q (ReplayFast.packedGroup 6 0x12ac24f8521096e2ddc5be84190ee605841c080a10b6a0fc405a8ded1b7e37bc0a7814d06ce33ba05ac72308224b3c3f2820c81532dcc00c8a51008610f4007806916f218a40618469017a02d428e852116ee2df420c8773251a05841c080a10b6a13bc7c88289015102d6946804300d22de4061801914a2072c05a8b7d0f3e19f45528b7308d210f405680cd084a15046f084ef09d202845ba8301034103365be8b7316a61ad45b38f96816b2dcc0348b79008618a40618469017a4a342998161014216d427782891f1e02a62798b74811b010c0348b790113273c5ba404380d2010c1d28b7080d3030c03480a916e101fe80f8f3b09764522039c1bd037e055c13790ac80a301441e1402f8f0a00ba02dc53300b501be028902a80d301441f740658056163a02cc0510501015627b82f91fea41647e340138602004a027c4db0185012e0748ddc806f062c0f440358f1e0332017c78f0561006e85b9177034a0f62004c00f08da02b401590c7003202d427b804f0012006c028943f01b60f3400780b509ce13cc0498035268e00ba01acc2b185e1b041739321252500be02880db0bf21a7c3a08a83185a044445c401b8012003c0288bf1011a29bc5f981cb0f3a4d1c5f6871902be364c0494009801e02d42fc846b01ae006c02a806f005e4d1c3d180090a3e057c6c584f30126120c02c401b88d6035c00780b509ce17e42798093268e00d4071801a806b01cc01b80350b6a11fa00dc69f0ade23dc47c88e30fe6006c025893f00c9006e0e687bd0e82006a027c463001e02d402880430892536c2798093009e11ac06580b901ae01d45ee93470059013e00780b509ce01442fc8ba1172a29649a38b670d8214841a58b9b03ee15ba021c0c308d62de2007c0b500a200ac007928d008603a402780d3003213cc04986b5026a1a74231807f05d20b9c03480f90222014c709814d077a03d203fcf39078a0f741ed8f3f1af24e047a4404f9846003a021d42d001f01fc00780ad01560974015826500860c24311840f0846107c84c92810b1a17e46c69007066e0f9c221886f1c023b0c75f804f1d75010e028841f00022ee40c88f4c801f02b405a85410a8a006401590c7001e163498792e517b64a0403f80b500a217e402180891e9a16bc06e813d02ca151c04782b3023a044a047cd350542380a044cd2b1b960f2c6e640439b5e0b2a007c13525ca00ac6ff928100fe02d40568541001e0dac18a83130346010c44b8088801f2f6c940802b016a15048fb800f001a4b9402881a9059a0224021836f263a069c4d18e5280ff00ac86380b509ee02b40478051081e02d420f84230002163401584f3003203ac8af92e500a639ec87b81550a2a01fc134807d94520b7469b807d01c20a9493840eb80021634015826504ba188c3078f7102362a840eb8f3100a616cc075411b800200aca57408f881e02d42a28423005601440c88001250216348028a2b073a44bc0b78019023609740eb88f5011e039c0a9411b8056431c02880b501ba4a048fb92e5027a059400881710a52269408d411d823a01d406184650101047632788d30fb604745288b7115ca072c0bb4125803a033c5bf8b2316e502d609d802b016a48dc36386c912fa04a205ac0b520b2049407ed28d07b102d609d80fd005604a413287110dba02d2094c02b025104ee09d875d063904ee80286b481fb00ac0008ff5005604a431180010056163402882810276099409f856901fa0a64856832681fb000407e815a827f000401586bb02b504ee02886e11bb104d601590c68233000411540a988ce02a208ac97f21b501a603481ac822701a40dc40db80d2036a04dc0690135043e0348140821301a4194410380d21382080c06909bd03e603481da81df01a40cd40e980d22cf2073c06907d1038e03482b681af01a470d40d580d2393a069c0692441034603480d4819f01a44f240cb80d227ba061c06913c1030603489de817301a44f340b780d2271a04cc06913b1023603489fc810301a44f1407780d227aa03ac069135901ce0348a2280df01a44d7406580d226e202cc06913f1015603489fe809701a44d9403780d226ea01ac069143100be0348a00805b01a44f4401b80d22872004c06913f5001e21c839508da1022000c00701f20004946905902a201640048d090a82150c05680930036421c94c94868037414c0e39486801313dc07c40078a660002002c151006d000607c8151006e012c033905901f2054402c8035251a001c0008991005a00147578f0f1c1a006c78881b7067a110c00480b910b202240398a0680370164025800520b23c3c07c81511d5e00b401a8067251a00044c8800700de0f6c056801b00f20264a68401b8af237447068a0710b2214c4608009219e482c1278e7d101203a466d40099c1a110c76182af00a9001601680f900964a34000800720b201642188065000a12dc00484430872030c0a58276801312dc01a920b003639fc6e1818101860024017401b806a433c12784b70736074c00d8dd31b8237542bc8a070b2e178442888531002230433886010e62288200dc4b7030201dc7a5802f1e290016032802d00d200d407c804b00ce4a3400080591ede2644003859100de41642188dbb1c1e38446fc85790b2e0014867920b049e37ec95d867100ea01e40f586b90d6e) (ReplayFast.packedGroup 6 0xa41278fdd02f62f6c35580d90796373412b8eb88023093c5ed801101c203740008027049e3dbc00d8045223a008a022d05100a601e2011c0e5012e00a4022901f00a6008a022c0e102f603741e580451b9a014c12a8e74808b0f2c0bd8e9118b2151a011cdcb1d1e397410380450f8e1f7c03180951a51004600080ab004e038416b8011251a008c1bc905300fe35ec03c80e704560f8c1eb856b1d95039e12781dc80f301e46a840ab8002009c2c385910b260394011837925623e2a013c0e501c2093c16b802701ba025c2c391d11b763cec7098df900a6441c08f8dfd057e030404a80191499009e000824f004e474c008402780020394070824f05ae009c8e893730156050c00c856126be110407181052292454c0834027a51a000437d40238046009c828805300f1009e9468027004600a407280e7217221643f48b2707c6411c0298e9a81cf374c9588dd680f3352c62c8d6280474a340728ed7203e3b6c02986df22a63a3a008c0e501c2093c2c890cf21462f6c1228011004601e40738d511dae407c6e58e031daa3a3c15280f1164e1f7c40c885b10fa0f5c76585ef1da233dc07b8ecd060a435203cc6ef00f1039e1278bdb0df60394014824f219e008c46888590fd216441228b271a960f8c74d40e589ee0382071c27503fd038612780e11f92093c0708fdd16a2056a070c001049e2f6c02e40db800211f206ccd2b04ae353a069c7ad0519003e236800e81a3093c23e83f5208903360658061155d019e3d994db16a6019c18080cd085e3384293905901a23fcc97182c7229d034616b928d1ca5033602784f70f66338406683bb049a36d47f28f8c809f13dc099804f0245033694684f707b1019e27b800106ce0564097928d1a150056006801500ce258a062c079162252f2004c3f1001102fe05f80c5251a2772062d28d295213dc0bd4005800a0492061c005018901f6002807c817b0014074401d800a0072019c0050065026e002809a803f001400f4013800a004a05dc005020102d60028b168163001407740a9800a0642053c0050c99027e0028c28813b00148484091800a0e02025c0050095023e0028a58811700145ae4089800a2cb203dc005170901de002807680df00145ca4051800a2e82026c005173500e6855801b811200e482c801b009a051200dc03920b202240268d830036014404782b3292901460028053004206442c3817b0462066438386f711623b7c155892100a210d4087800880a30014490805102d1006e01c9059003501360028587044a031403785d08073022400086fb245e017415982b5295e411401580291e6600e47b7847d009a014c04f807b1aa239cc76b8e5d011622f4479808d8a82366a045c59710060bcc96380d91da101ee23e82b3295e00ac1cd903910a221643e9807b1abe411c7338e7f008a49f4086882280f740e4428839b00520f8c8128d4120a2074c7b985e10b2e1a52026c0890df60ab488d807b016100e6000804d2162157c01c4089a51a02240008f8a80a709640294089a51a161c82c8089000a535c2a34089a0b2358c9468edb044a08746c18eb51f8a39ac044808b07c20f7478681690159022e77890591ac6161c709800f087a09847418e1d10e21f2492b846d080d022682c8d631db60f740568547089a05ec2cf8217077500f600285d480170014005808901ba096c01d85a7000200f49178f4d0a8a08c4053846d1a8e11640a94089800200ec2d380a7133101be2cf83d8801700ec2d3800b00de10ac4e590530676150c27981c7000252a2037d0132979002e131909504b6099c037808902722d4c1e3800b17c6308401d85a70122029c049894501f600048d04089884a024c056400b878e02ec05e800b12a62ffa037c26306b901b6a6d817b008252a2032c01901cd00a601480011ac100a6037800500be01b41d5802907c20f741f18ee71e1602b478a80dd098e3c64782857f094a0eb4428881900ca06447598e6914d202ac74e406d80da02240328f1481134a340008f8880db01b478580011ac20f84037d28d1db101b694680051c223acc0008f891e2a037478c82b31dce066476c8587032227c462c88b101e63a7482d8f04800b1edc0378479015a45cc3db808b01ca01b4884809303be48fc2798279000a04546da84911a76061c31a834e80d3021c06840538626253c4eb8e3103ba0bbc1b5404f96a61ecc0a4833f2315010e0298b7d16e6030c00c8a51039601a45bc80430c5211a421e804f2016233446988e30fb621e483d934500be0ec45bd83d527261d1c1b386bd01420b5ca01404f80d22de40298b7d0f3e030c00c8a510396010c05e804f07d604da027c06916f216d405085af0086030c00c8a510396014c5be879f0cfa2a9421e80550602141c02740538186014c0b080a1008601a45bc87a30b6a024421e800f08d202f4946853308720fcc04e4053808601a45bc80530a660584050831d09e60222029c04300d22de4061801914a2072c5be879f0cfa2a9431480bd087a02345a987b300aa13dc180852716ae014c01a8b77065e1c640af87471b3a2dd2046cb7d016a02a45b980a10d6a2d9c277808d09e63f7c2128df0816b2dcc061806916f2010c23483f116fa536c05086b516ce13bc04684f31f9902a60548b7300322944021843d001e01a45bc85190a3a))) (q (q (ReplayFast.packedGroup 6 0x2d9c00186b5000a082c030803d000236e2005c0130086002c0088363003d002e047800300a21484009804326822d9c35a800701423c4c2a084ef1e19001e05680130086434428c908509ce4d040508003001601443ce801d16ce14d4293808f009a11dc38c806f0586003c241889d07b6001a009c0130142000c0334013805a00ac0098027070e001400c802f002a2184264402f870e0014001802f07262c8c1708126805f2d6452980af16fd005600c8013001600b42da802b002a00bc4e78a53069642d48a888450ef623646308b7e805f00145c08a5706962c8a016c02b0db600140098027070e000c5578b890726273c1218015173100ae009800b0749004e00980a1004e00cc00180510032023c1a5802b03ce005403784ed005a02f403d83bb0766000c35a801d16ce14841178fb4805b0064047800300a24d1c0268bdd0039005617a84f3206a0d9c1ac8fa5002a0e9c035862d1b5500ae00180510032023c050808b015e0072009c00300a21e840138033000a1b6c00c94db16a60154224808f0a3201c400990b50112212c3ed884f00be11b4027801d009613a40374027800a073c01390eb05be00ac3d38ce100560154002867d16b100ae02a808a804f00140158027017a16e4030802c804f3384013402b804e338400280bd00c200ac016c0050006014438b807a8057001403081cf01661e9c48c91eb07462ca43ff812b0829009e002820b039e028401e80a71926211c4038061065a0852002c0052682010c03b80030196006403a8027276e2124467802b060216546708a9b010100ae002802b0172013c8a780471a1100ae002802b16a5009e0028055018213dc5a9934100860b5c16f80730b2a00d401380b90057149c002805501821b14067801900ea4d04021837700ee000c065879f005a3384a0686290101009ea6d87b30e8e1b2c18c40058006032c002801900ea14840674005800a028403b800b0006032c8c085950b6e00f406786b516ce13bc7e780179fc615045e8400580ee002c00180cb0086005c05b85fb069200141e440178086028400180cb003201d408480cf16ce009c00b82f5015e030200bc0a10006032c5b38016804f010c03b800301961e7c00583910b29005e02181090006035c03a80770016032c27785b528e632e43a88595018208ec04c400b88921e8c23580030196002c05c80bd0b6a4d1c0168093001f13b436086db16ce146c24181ae801713cc235800301961b6c23180cf16ce3e04842807501ae010c29081090a92149c0f8802c800f222425e400580320422001c53307e2003c00187ad02c21812001c0030c46004400f80030056431c00c81030bf20cac1f8846316a6001458080b50319001600183f1083e1d7c973833a800704843d6854b000600640028765083207cc02d928d000e002c21c400790821434043827c800b0fc423687ad0a96000c8de928d0e9e093406e849880070cac1f887ad000a2d4c8de854b251a001c090846d002e1d3c06e824d0232000c55080bb04d2053421780de802f0fc4002800708da048494687ad0a9646f45a98765083206ac00b8439108214340438371006e28a414240178032002c0694007a20e23fc0b690fe800b0cac1f88019000e005c20c928d024211b4069803b03f21eb40eb809b00ca032400d8004802f4a343d6802f02c202440138017237a296ca6640278f5a1d3c71481610032242410491bd004e09ec22040178f5a1d3c7148161005e014c00b820920ca28a48de812d004e09ec11980c480a71eb40b0809102da00bc1f8906508da2ee48de92c1000201f2003c02f0f5a0064003874f1c520c8c8768057048d001e3d69065005e1eb43b28725083243fc55b928d00a600f4550800704d1014e3d680190b5205d2017c131005d00ee3d6801915ea07648638e14805f00ec168816d0f5a1d94017800102a5001e20c83f10f5a198c4538437000d00ee01d859121fd00ee87f86cd0da21ada01bc7651ae60322013c7570911008600780088023093c00885a701c2008401b8027029e050c7f3900d23a24dcc2b081191fae038c1b84027800200442d380210216009c01d40458b4e10ea01dc011006e34642d38021005201e412b9044806f00441278fc880434c7c008c24f17b6014c127803b25ee038406e931100520044022801901a10046029824f002247fc97b931100420bd417d80e101ba0394947836b1b660dcc3ab874f0106394c13580368043008407040538002093c5ed80e1049e014c5a886fb049e014c5a88f8b049e014c5a8803b003602fc014806303620232031c019049e0c42029c0111ef2054c049812f015a11b40aa949480770044015928d1bfe3a8c000815b0076006c75a8f79012602b42138541112e062201dc02b251a00440ad802181ba52ba008c2d700224a3486380010042056c8d284f309ee1dd4004820f084603b2011c4f707d90086008800105ae431c946800908460cec5a987751451004616b80110042008c0008053002200ec1278de28047004401d824f1bc6004401480010076093c94680231a6a357c6a880bf084a357405290cf1ac5008e008802904a600ec12780231cfe00640b14023802200a4129928d003203541f18e7280230044011806300f34a3406d40638052000412b8053a51a4112022ce0104ae36ea011c01101ca) (ReplayFast.packedGroup 4 0xb3c0c740138022004c00482050026002401f801121961c42009c005007200461808010801f4a3400740118002075c00c801300120042009c00109ee056a008d0e10441003e06e801a8017006c0024009829e4a342d380010012003c0058003218e13dc35a80bf1e9a366ca578f8b08fa1b7c008904525ce00a439b824308da36ba008c0030e76061400c8a86801305340a7928d0b4e00fc007800b1d623d3400480852256001474d822b054600c49058ec48013002c004928d001e3c3c76b85a71ba6118c0088f17096a247442c88530fa6230400a80290092000c863902108da004a00acd5f0b4e374c012800325ce016408b93231cfd00260078009251a0112007c14d0a8202fa005c00b00420004036846d000201b42d3804102d20fcc00780c3218e000c2318587007e02a406e85af23a2004c09c8259057a09b44c58068802700745f183c717fe1e9c063400f800201b42a2858701ba010426880ff077e166c011400b8a820534036400780060cc2002c0050026460402140058026010c9a080a1000a001c00c846d0161001600980432302004c0219341014213bc00585b50f76000c01e80051e12033432a8d5e800b0014009804326820284277800b0b6a2d9c00c80030d6a001c513803d0a42005a002c01300864d04050800b0b6a)) (q (ReplayFast.packedGroup 2 0x4008803d000e0172008c00d001600f40008011000a002c01c40118012028a005c0010022002c00480fc802300340bd81d90002002c004926500b9002e005800d00061ad2005d28d001500360098011001a4a3404f809d01ba160c2b9859f20b20f62006c01302c2004400085912156078402e800d0dfa) (q (ReplayFast.packedGroup 1 0x32000c0050032000c0038011251a00048224007800e0dca008c0070ee1003e00391fe801b001c5ec400b800e4dca004c009001d001e006800b2156) (ReplayFast.packedGroup 0 0x646040004003800a42ac007800b0035000600280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29090 : (runProg 6 (evenMask 217) (s29090,get4 s29090 0) p29090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29090 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u81 81),Z4858,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1899 102),Z5823,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2778 u38 38),(R (R Z7084 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R Z5177 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z6151,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1440 76),(R Z5366 u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2319,Z6611,Z2319,Z2319⟩,⟨Z3111,(R (R Z7553 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨Z689,Z4632,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5560 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z6834,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3244 63),Z7749,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3561,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1006,Z4901,Z1006,Z1006⟩,⟨(R u102 Z1963 102),(R Z5852 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2798 102),Z7117,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z275,Z3739,Z275,Z275⟩,⟨(R Z1287 u81 81),(R Z5222 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2142,(R (R Z6354 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2986,(R (R Z7501 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z496 76),Z4144,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1494,Z5416,Z1494,Z1494⟩,⟨Z2367,Z6695,Z2367,Z2367⟩,⟨(R u127 Z3152 127),Z7588,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4704,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5585 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6855,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3268 63),Z7776,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1059,Z5082,Z1059,Z1059⟩,⟨Z1980,Z6015,Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z7155,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1349,Z5265,Z1349,Z1349⟩,⟨Z2159,(R (R Z6390 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u63 Z3024 63),(R (R Z7517 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4341 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1511,Z5487,Z1511,Z1511⟩,⟨(R u112 Z2491 112),(R (R Z6765 u24 24) u88 88),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3199,Z7674,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),(R Z4777 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5661,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,(R (R Z6918 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3320,Z7809,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3654,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1111,Z5125,Z1111,Z1111⟩,⟨(R Z2029 u111 111),Z6075,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2899,(R (R Z7314 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z379 u24 24),Z3859,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1401,(R Z5327 u90 90),Z1401,Z1401⟩,⟨(R Z2238 u111 111),Z6543,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3087,(R (R Z7534 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),Z4468,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1536,(R Z5520 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3222,Z7715,Z3222,Z3222⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4815 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1833 36),(R Z5736 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2707 49),Z6996,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3413,Z7847,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u81 81),Z4881,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1923,Z5829,Z1923,Z1923⟩,⟨Z2783,(R (R Z7089 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5194 u90 90),Z1236,Z1236⟩,⟨Z2107,(R (R Z6238 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z7458,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1453,Z5371,Z1453,Z1453⟩,⟨Z2339,Z6635,Z2339,Z2339⟩,⟨Z3117,(R (R Z7558 u24 24) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z694,(R Z4649 u106 106),Z694,Z694⟩,⟨(R Z1627 u24 24),(R Z5565 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),Z6841,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3250 127),Z7755,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,Z5060,Z1016,Z1016⟩,⟨(R u102 Z1967 102),Z5860,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z7131,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3746,Z284,Z284⟩,⟨Z1294,(R (R Z5228 u90 90) u106 106),Z1294,Z1294⟩,⟨Z2146,(R (R Z6366 u24 24) u88 88),Z2146,Z2146⟩,⟨Z2990,(R (R Z7505 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z5423 u90 90),Z1499,Z1499⟩,⟨(R u112 Z2377 112),Z6710,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3163 127),Z7624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z723 u80 80),Z4732,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5605,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6869,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3291 127),Z7781,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u81 81),Z5087,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨Z2860,Z7160,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z5290,Z1371,Z1371⟩,⟨Z2205,(R (R Z6398 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u127 Z3049 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4372 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1515,(R Z5492 u106 106),Z1515,Z1515⟩,⟨(R u112 (R (R Z2502 u80 80) u111 111) 112),Z6790,(R u112 (R (R Z2502 u80 80) u111 111) 112),(R u112 (R (R Z2502 u80 80) u111 111) 112)⟩,⟨Z3203,Z7686,Z3203,Z3203⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4788,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u36 Z1821 36),(R Z5690 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2688,(R (R Z6948 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3359,Z7822,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3663,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1122,Z5137,Z1122,Z1122⟩,⟨Z2040,Z6090,Z2040,Z2040⟩,⟨(R Z2908 u88 88),(R (R Z7318 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3863,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1409,(R Z5337 u90 90),Z1409,Z1409⟩,⟨(R u36 Z2244 36),Z6559,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3094,(R (R Z7538 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4492,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,(R Z5527 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2531 113),Z6812,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3226,Z7724,Z3226,Z3226⟩⟩,⟨⟨Z924,(R Z4821 u90 90),Z924,Z924⟩,⟨(R u36 Z1837 36),Z5741,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2732 113),Z7007,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z4887 u106 106),Z980,Z980⟩,⟨(R u102 Z1954 102),Z5836,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2790,(R (R Z7093 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨Z1273,Z5200,Z1273,Z1273⟩,⟨(R Z2130 u106 106),(R (R Z6295 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R (R Z7492 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4024 u106 106),Z478,Z478⟩,⟨Z1471,Z5395,Z1471,Z1471⟩,⟨(R Z2343 u111 111),Z6659,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3121,(R (R Z7562 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨Z702,(R Z4664 u106 106),Z702,Z702⟩,⟨(R Z1631 u24 24),(R (R Z5571 u90 90) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6845,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3256 127),Z7760,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,Z5072,Z1044,Z1044⟩,⟨(R u102 Z1971 102),(R (R Z5899 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 Z2826 63),Z7136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,Z3765,Z290,Z290⟩,⟨Z1301,Z5236,Z1301,Z1301⟩,⟨Z2151,(R (R Z6374 u24 24) u88 88),Z2151,Z2151⟩,⟨(R Z3012 u106 106),(R (R Z7509 u24 24) u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4188,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5430 u90 90),Z1503,Z1503⟩,⟨Z2384,Z6726,Z2384,Z2384⟩,⟨Z3177,Z7646,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R Z4761 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨Z2652,Z6877,Z2652,Z2652⟩,⟨(R u127 Z3295 127),Z7786,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1084,(R Z5104 u90 90),Z1084,Z1084⟩,⟨Z2009,(R (R Z6047 u24 24) u88 88),Z2009,Z2009⟩,⟨(R Z2883 u24 24),Z7167,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,Z5300,Z1390,Z1390⟩,⟨Z2214,Z6483,Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4411 u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,Z7694,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4794,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1825 36),Z5707,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2696 u100 100),(R (R Z6955 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3378,Z7833,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z194,Z3670,Z194,Z194⟩,⟨(R Z1153 u24 24),Z5146,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u102 Z2060 102),Z6107,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2912,(R (R Z7400 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),Z5341,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2274 112),Z6571,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,(R (R Z7545 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R Z4528 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),(R Z5534 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),Z6819,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),Z7735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z941,Z4827,Z941,Z941⟩,⟨(R u36 Z1844 36),Z5750,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2743 113),Z7030,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z998 82),Z4893,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1959 102),(R Z5842 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2794,Z7107,Z2794,Z2794⟩⟩,⟨⟨(R Z270 u38 38),Z3733,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5206,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2135,Z6326,Z2135,Z2135⟩,⟨Z2977,(R (R Z7497 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z483 u12 12),Z4048,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1481,(R Z5402 u106 106),Z1481,Z1481⟩,⟨Z2348,Z6679,Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨Z1659,(R Z5576 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6850,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7766,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1052,Z5076,Z1052,Z1052⟩,⟨(R u102 Z1975 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2841 127),Z7142,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,⟨Z1311,Z5255,Z1311,Z1311⟩,⟨Z2155,(R (R Z6383 u24 24) u88 88),Z2155,Z2155⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7513 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4292,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z5457 u106 106),Z1507,Z1507⟩,⟨(R u102 Z2394 102),Z6739,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,Z7651,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),Z4766,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,Z5655,Z1810,Z1810⟩,⟨(R u36 Z2666 36),Z6882,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u127 Z3299 127),Z7793,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1107 82),(R Z5112 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z2024 u111 111),Z6062,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2888,(R (R Z7308 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨Z1395,Z5310,Z1395,Z1395⟩,⟨Z2224,Z6515,Z2224,Z2224⟩,⟨Z3068,(R (R Z7529 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4428,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1529,(R Z5513 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2515 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,Z7702,Z3217,Z3217⟩⟩,⟨⟨(R u82 Z903 82),(R Z4799 u90 90),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1829 36),Z5729,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2700,Z6971,Z2700,Z2700⟩,⟨Z3395,Z7839,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3686,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z5167,Z1171,Z1171⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6135,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨(R u49 Z2930 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1430 76),(R Z5356 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2295,Z6591,Z2295,Z2295⟩,⟨Z3106,(R (R Z7549 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6828,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),Z7739,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z950,Z4853,Z950,Z950⟩,⟨(R Z1893 u38 38),(R Z5818 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,(R (R Z7054 u24 24) u88 88),Z2753,Z2753⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u81 81),(R Z4876 u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1900 102),Z5825,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2779 u38 38),(R (R Z7085 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5190,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,Z6155,Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1442 u90 90),Z5367,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2327,Z6615,Z2327,Z2327⟩,⟨Z3112,(R (R Z7554 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z690,Z4640,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5561 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6836,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3247 63),Z7751,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R u82 Z1010 82),Z4903,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1964 102),Z5854,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2799 102),Z7127,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z281,Z3741,Z281,Z281⟩,⟨Z1289,(R Z5223 u90 90),Z1289,Z1289⟩,⟨Z2143,(R (R Z6358 u24 24) u88 88),Z2143,Z2143⟩,⟨Z2987,(R (R Z7502 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4148,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨(R (R Z2369 u38 38) u48 48),Z6697,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3153 127),Z7594,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4708,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5586 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6864,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3269 63),Z7777,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3614,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,Z5083,Z1063,Z1063⟩,⟨Z1989,Z6018,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z7157,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5266,Z1364,Z1364⟩,⟨Z2192,(R (R Z6391 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u63 Z3025 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4344 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1512,(R Z5488 u106 106),Z1512,Z1512⟩,⟨(R u112 Z2492 112),(R (R Z6779 u24 24) u88 88),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3200,Z7677,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),Z4781,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨Z2682,(R (R Z6932 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3324,Z7811,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3656,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u82 Z1119 82),Z5126,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2030,Z6079,Z2030,Z2030⟩,⟨Z2902,(R (R Z7315 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨Z1403,(R Z5328 u90 90),Z1403,Z1403⟩,⟨(R Z2240 u111 111),Z6547,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3091,(R (R Z7535 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4472,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1540,(R Z5521 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2527 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3223,Z7716,Z3223,Z3223⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4818 u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u36 Z1834 36),(R Z5737 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2719 49),Z6998,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3415,Z7850,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z4883 u106 106),Z970,Z970⟩,⟨(R u102 Z1951 102),Z5830,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2787 102),(R (R Z7090 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3713,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1256,Z5195,Z1256,Z1256⟩,⟨Z2108,Z6279,Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,(R Z3946 u106 106),Z459,Z459⟩,⟨Z1456,Z5372,Z1456,Z1456⟩,⟨Z2340,Z6639,Z2340,Z2340⟩,⟨Z3118,(R (R Z7559 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z695,(R Z4652 u106 106),Z695,Z695⟩,⟨(R Z1628 u24 24),(R (R Z5566 u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6842,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1021 u88 88),Z5062,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1968 102),Z5861,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z7132,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z287,Z3749,Z287,Z287⟩,⟨Z1295,(R Z5232 u90 90),Z1295,Z1295⟩,⟨Z2147,(R (R Z6370 u24 24) u88 88),Z2147,Z2147⟩,⟨Z2991,(R (R Z7506 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z4172,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,(R (R Z5424 u90 90) u106 106),Z1500,Z1500⟩,⟨(R u112 Z2378 112),(R (R Z6717 u24 24) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3164 127),Z7639,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4752,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6870,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3292 127),Z7782,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1074 u81 81),(R Z5095 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2002,Z6039,Z2002,Z2002⟩,⟨Z2871,Z7162,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R Z5292 u106 106),Z1382,Z1382⟩,⟨Z2209,(R (R Z6399 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u127 Z3050 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4380 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1516,(R Z5493 u106 106),Z1516,Z1516⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R (R Z6793 u24 24) u88 88),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3208,Z7688,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4791,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),(R Z5691 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2691,(R (R Z6949 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3372,Z7824,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3665,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1126 u88 88),Z5140,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u36 Z2049 36),Z6091,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2909 u88 88),(R (R Z7319 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3864,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1412,(R Z5338 u90 90),Z1412,Z1412⟩,⟨Z2245,Z6562,Z2245,Z2245⟩,⟨Z3095,(R (R Z7539 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),Z4496,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1547 u90 90),(R Z5529 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2532 113),Z6813,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3227,Z7726,Z3227,Z3227⟩⟩,⟨⟨Z935,(R Z4823 u90 90),Z935,Z935⟩,⟨(R u36 Z1838 36),Z5742,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2733 113),Z7022,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z4888 u106 106),Z990,Z990⟩,⟨(R u102 Z1956 102),Z5837,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2791 102),(R (R Z7094 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z258,Z3721,Z258,Z258⟩,⟨Z1274,(R Z5201 u106 106),Z1274,Z1274⟩,⟨(R Z2131 u106 106),Z6306,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,(R (R Z7494 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R Z480 u12 12),Z4028,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1478,Z5396,Z1478,Z1478⟩,⟨(R Z2344 u111 111),Z6663,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3122,(R (R Z7563 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨Z703,(R Z4668 u106 106),Z703,Z703⟩,⟨(R Z1655 u80 80),(R Z5572 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6846,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3257 127),Z7762,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,Z5073,Z1046,Z1046⟩,⟨(R u102 Z1972 102),Z5954,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2834 127),Z7138,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,(R Z5240 u106 106),Z1304,Z1304⟩,⟨Z2152,(R (R Z6375 u24 24) u88 88),Z2152,Z2152⟩,⟨(R Z3013 u90 90),(R (R Z7510 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4228 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1504,(R Z5436 u106 106),Z1504,Z1504⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6728,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3185,Z7647,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z731 15),Z4762,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z5640,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2661 36),Z6878,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7788,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1085,(R Z5107 u90 90),Z1085,Z1085⟩,⟨Z2010,Z6051,Z2010,Z2010⟩,⟨(R Z2884 u24 24),Z7169,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z5301,Z1392,Z1392⟩,⟨Z2217,Z6487,Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4416 u90 90),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1520,Z5508,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3212,Z7696,Z3212,Z3212⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4796,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1826 36),(R Z5725 u106 106),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2697 u100 100),(R (R Z6956 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3380,Z7834,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),Z5147,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 Z2064 112),(R (R Z6114 u24 24) u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2920 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,Z5349,Z1427,Z1427⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6581,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3100,(R (R Z7546 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z660 79),Z4532,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1552 u90 90),(R (R Z5535 u90 90) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6820,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3233 63),Z7736,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z943,Z4836,Z943,Z943⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z7031,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z999 82),Z4895,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1960 102),(R Z5844 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2795 102),Z7108,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3735,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5207,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2138,Z6335,Z2138,Z2138⟩,⟨Z2978,(R (R Z7498 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z484,(R Z4135 u90 90),Z484,Z484⟩,⟨Z1490,Z5405,Z1490,Z1490⟩,⟨Z2354,Z6683,Z2354,Z2354⟩,⟨(R u63 Z3128 63),Z7567,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5578 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6851,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3264,Z7767,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3593,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1053,Z5077,Z1053,Z1053⟩,⟨(R u102 Z1976 102),Z5986,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2846 127),Z7144,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),Z5256,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2156,(R (R Z6386 u24 24) u88 88),Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7514 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4308,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,Z5458,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6742,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z7655,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R Z5656 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),(R (R Z6887 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7794,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1108 82),(R Z5113 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2025 u111 111),Z6063,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,(R (R Z7309 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z375,Z3848,Z375,Z375⟩,⟨Z1396,Z5311,Z1396,Z1396⟩,⟨Z2229,Z6522,Z2229,Z2229⟩,⟨Z3071,(R (R Z7530 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4444 u106 106),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1530,(R (R Z5514 u90 90) u106 106),Z1530,Z1530⟩,⟨(R u49 Z2518 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3218,Z7703,Z3218,Z3218⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z4806 u106 106),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u36 Z1830 36),Z5731,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2701 49),Z6978,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3397,Z7841,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,Z5171,Z1174,Z1174⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6139,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨(R u49 Z2932 49),(R (R Z7406 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1437 76),Z5360,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2300,Z6595,Z2300,Z2300⟩,⟨Z3108,(R (R Z7550 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z683,Z4552,Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6829,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),Z7740,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z951,Z4854,Z951,Z951⟩,⟨(R Z1894 u38 38),(R Z5820 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R (R Z7068 u24 24) u88 88),Z2768,Z2768⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u81 81),Z4877,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1901 102),Z5826,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2781,(R (R Z7086 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5191,Z1181,Z1181⟩,⟨Z2104,Z6159,Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z7444,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨Z2328,Z6619,Z2328,Z2328⟩,⟨Z3113,(R (R Z7555 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z691,Z4644,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5563 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6838,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3248 127),Z7753,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1011 82),Z5057,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1965 102),Z5855,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2801,Z7128,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z282 102),Z3742,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1291,(R Z5224 u90 90),Z1291,Z1291⟩,⟨Z2144,(R (R Z6362 u24 24) u88 88),Z2144,Z2144⟩,⟨Z2988,(R (R Z7503 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,⟨Z1496,(R Z5418 u90 90),Z1496,Z1496⟩,⟨(R (R Z2370 u38 38) u48 48),Z6703,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3154 127),Z7602,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4724,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6866,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),Z7778,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1070 u81 81),Z5085,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1993,Z6019,Z1993,Z1993⟩,⟨Z2855,Z7158,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3816,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z5267,Z1366,Z1366⟩,⟨Z2193,(R (R Z6394 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4364,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1513,(R Z5489 u106 106),Z1513,Z1513⟩,⟨(R u112 Z2497 112),Z6783,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3201,Z7679,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),Z4782,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1819 36),Z5681,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2684,(R (R Z6946 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3326,Z7814,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3658,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u82 Z1120 82),Z5127,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u36 Z2036 36),Z6083,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2906,(R (R Z7316 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3861,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1405,(R Z5329 u90 90),Z1405,Z1405⟩,⟨(R Z2241 u111 111),Z6551,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3092,(R (R Z7536 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4484,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1541,(R (R Z5525 u90 90) u106 106),Z1541,Z1541⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,Z7719,Z3224,Z3224⟩⟩,⟨⟨Z917,(R (R Z4819 u90 90) u106 106),Z917,Z917⟩,⟨(R u36 Z1835 36),Z5738,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2727 113),Z6999,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3417,Z7852,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,(R Z4884 u106 106),Z978,Z978⟩,⟨(R u102 Z1952 102),Z5831,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2788,(R (R Z7091 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,Z5196,Z1259,Z1259⟩,⟨Z2125,Z6287,Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z465,(R Z3996 u90 90),Z465,Z465⟩,⟨Z1464,Z5391,Z1464,Z1464⟩,⟨Z2341,Z6649,Z2341,Z2341⟩,⟨Z3119,(R (R Z7560 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z696,(R Z4656 u106 106),Z696,Z696⟩,⟨Z1629,(R (R Z5569 u90 90) u106 106),Z1629,Z1629⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6843,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3253 127),Z7758,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5070,Z1023,Z1023⟩,⟨(R u102 Z1969 102),Z5866,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2820 63),Z7133,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1298,(R Z5233 u90 90),Z1298,Z1298⟩,⟨Z2148,(R (R Z6371 u24 24) u88 88),Z2148,Z2148⟩,⟨Z2992,(R (R Z7507 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4180,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1501,(R Z5428 u90 90),Z1501,Z1501⟩,⟨(R u102 Z2382 102),Z6721,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3165 127),Z7642,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4754 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),Z5607,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6873,Z2645,Z2645⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7783,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1075 u81 81),(R Z5102 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2004,Z6043,Z2004,Z2004⟩,⟨Z2880,Z7164,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5295 u106 106),Z1388,Z1388⟩,⟨Z2210,Z6410,Z2210,Z2210⟩,⟨(R u127 Z3051 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4396 u90 90) u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1517,Z5496,Z1517,Z1517⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R (R Z6794 u24 24) u88 88),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨Z3209,Z7690,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4792 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1823 36),Z5697,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2694 u100 100),(R (R Z6950 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3375,Z7826,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3666,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1129,(R Z5141 u106 106),Z1129,Z1129⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6095,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨(R Z2910 u88 88),(R (R Z7398 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3866,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1418 u12 12),(R Z5339 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u36 Z2250 36),Z6563,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3096,(R (R Z7541 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),Z4512,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1548 u90 90),(R Z5530 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2534 113),Z6815,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3228,Z7729,Z3228,Z3228⟩⟩,⟨⟨Z939,(R Z4824 u90 90),Z939,Z939⟩,⟨(R u36 Z1839 36),Z5744,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2738 113),Z7024,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),Z4889,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1957 102),(R Z5838 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2792,Z7095,Z2792,Z2792⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨Z1277,Z5202,Z1277,Z1277⟩,⟨(R Z2133 u106 106),Z6310,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2972,(R (R Z7495 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R Z481 u12 12),Z4032,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1479,(R Z5400 u106 106),Z1479,Z1479⟩,⟨(R Z2345 u111 111),Z6667,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3123,(R (R Z7564 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨Z704,(R Z4672 u106 106),Z704,Z704⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5574 u90 90),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2597 49),Z6847,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3259 127),Z7763,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3586,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1048,(R Z5074 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1973 102),Z5955,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2837 127),Z7139,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3771,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨Z2153,(R (R Z6378 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7511 u24 24) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4232,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,(R Z5447 u106 106),Z1505,Z1505⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z6734 u24 24) u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3186,Z7648,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z732 15),Z4763,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨(R u36 Z2664 36),Z6880,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3297 127),Z7790,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1086,(R (R Z5108 u90 90) u106 106),Z1086,Z1086⟩,⟨Z2015,Z6054,Z2015,Z2015⟩,⟨(R Z2885 u24 24),Z7171,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z349,Z3832,Z349,Z349⟩,⟨Z1393,Z5304,Z1393,Z1393⟩,⟨Z2218,Z6495,Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4419 u90 90),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1525,(R Z5509 u90 90),Z1525,Z1525⟩,⟨(R u49 Z2511 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,Z7699,Z3214,Z3214⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4797,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1827 36),Z5726,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2698 u100 100),(R (R Z6957 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3392,Z7836,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3683,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1167,(R Z5165 u106 106),Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R (R Z6115 u24 24) u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2921 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1428 76),Z5350,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u76 Z2278 76),Z6587,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3101,(R (R Z7547 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z669,Z4536,Z669,Z669⟩,⟨Z1553,(R Z5536 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2542 49),Z6824,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),Z7737,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z948,Z4851,Z948,Z948⟩,⟨Z1885,Z5752,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z7033,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1000 82),Z4896,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1961 102),(R Z5850 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2796 102),Z7112,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3737,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5215 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2139,Z6343,Z2139,Z2139⟩,⟨Z2981,(R (R Z7499 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R Z485 u12 12),(R Z4136 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1491,Z5409,Z1491,Z1491⟩,⟨Z2355,Z6685,Z2355,Z2355⟩,⟨(R u63 Z3140 63),Z7577,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,Z4692,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5579 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6853,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3265 63),Z7768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1057,Z5080,Z1057,Z1057⟩,⟨Z1977,Z5991,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7146,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5260,Z1341,Z1341⟩,⟨Z2157,(R (R Z6387 u24 24) u88 88),Z2157,Z2157⟩,⟨Z3018,(R (R Z7515 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4312,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6745,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z7657,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5657,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,⟨Z3317,Z7795,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u82 Z1109 82),(R Z5114 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2027 u111 111),Z6067,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2896,(R (R Z7310 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z377 u24 24),Z3854,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1398,Z5312,Z1398,Z1398⟩,⟨(R Z2236 u111 111),Z6535,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3085,(R (R Z7532 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),Z4448,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1534,(R Z5518 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2524 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,Z7704,Z3220,Z3220⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z4810,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1831 36),(R Z5732 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2705 49),Z6991,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3399,Z7843,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R Z5175 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2072 102),Z6143,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2940 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1438,Z5362,Z1438,Z1438⟩,⟨Z2316,Z6603,Z2316,Z2316⟩,⟨Z3109,(R (R Z7551 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z685,(R Z4624 u106 106),Z685,Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6830,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3239 63),Z7747,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z952,Z4856,Z952,Z952⟩,⟨(R Z1896 u38 38),(R Z5821 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z7082 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u81 81),Z4880,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1906 102),Z5827,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R (R Z7088 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2105,Z6163,Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z7450,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5370,Z1452,Z1452⟩,⟨Z2338,Z6623,Z2338,Z2338⟩,⟨Z3114,(R (R Z7556 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z692,Z4648,Z692,Z692⟩,⟨Z1606,(R Z5564 u90 90),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6839,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3249 127),Z7754,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1012 82),(R Z5059 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1966 102),Z5856,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2806,Z7130,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z283 102),Z3745,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1292,(R Z5227 u90 90),Z1292,Z1292⟩,⟨Z2145,(R (R Z6363 u24 24) u88 88),Z2145,Z2145⟩,⟨Z2989,(R (R Z7504 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z530 15),(R Z4164 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,(R Z5420 u90 90),Z1497,Z1497⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6705,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u127 Z3162 127),Z7620,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4728,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3273 63),Z7779,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1071 u81 81),Z5086,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1999,Z6023,Z1999,Z1999⟩,⟨Z2859,Z7159,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3817,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5285 u106 106),Z1369,Z1369⟩,⟨Z2198,(R (R Z6395 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u127 Z3045 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4368,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1514,(R Z5491 u106 106),Z1514,Z1514⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6784,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3202,Z7684,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),(R Z4785 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1820 36),Z5686,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2686,(R (R Z6947 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3351,Z7816,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3661,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u82 Z1121 82),Z5135,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u36 Z2037 36),Z6087,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2907 u88 88),(R (R Z7317 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z401 u80 80),Z3862,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1407,(R (R Z5333 u90 90) u106 106),Z1407,Z1407⟩,⟨Z2242,Z6555,Z2242,Z2242⟩,⟨Z3093,(R (R Z7537 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4488 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,(R Z5526 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6809,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3225,Z7722,Z3225,Z3225⟩⟩,⟨⟨Z922,(R Z4820 u90 90),Z922,Z922⟩,⟨(R u36 Z1836 36),Z5740,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2731 113),Z7006,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R Z4886 u106 106),Z979,Z979⟩,⟨(R u102 Z1953 102),Z5835,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2789 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z244,Z3718,Z244,Z244⟩,⟨Z1260,Z5197,Z1260,Z1260⟩,⟨Z2128,(R (R Z6294 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2961,(R (R Z7491 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z476,Z4008,Z476,Z476⟩,⟨Z1470,Z5394,Z1470,Z1470⟩,⟨(R Z2342 u111 111),Z6655,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3120,(R (R Z7561 u24 24) u88 88),Z3120,Z3120⟩⟩,⟨⟨Z697,(R Z4661 u106 106),Z697,Z697⟩,⟨(R Z1630 u24 24),(R (R Z5570 u90 90) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),Z6844,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3254 127),Z7759,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5071,Z1025,Z1025⟩,⟨(R u102 Z1970 102),Z5872,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2823 63),Z7134,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1300,(R Z5234 u90 90),Z1300,Z1300⟩,⟨Z2150,(R (R Z6373 u24 24) u88 88),Z2150,Z2150⟩,⟨Z3002,(R (R Z7508 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4184,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5429 u90 90),Z1502,Z1502⟩,⟨(R u102 Z2383 102),Z6722,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3166 127),Z7643,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4757,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5635 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2647,Z6875,Z2647,Z2647⟩,⟨(R u127 Z3294 127),Z7784,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,(R Z5103 u90 90),Z1076,Z1076⟩,⟨Z2007,(R (R Z6046 u24 24) u88 88),Z2007,Z2007⟩,⟨(R Z2882 u24 24),Z7166,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5296 u106 106),Z1389,Z1389⟩,⟨Z2212,Z6450,Z2212,Z2212⟩,⟨(R u127 Z3056 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4400 u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1518,Z5498,Z1518,Z1518⟩,⟨(R u112 (R (R Z2505 u80 80) u111 111) 112),(R (R Z6795 u24 24) u88 88),(R u112 (R (R Z2505 u80 80) u111 111) 112),(R u112 (R (R Z2505 u80 80) u111 111) 112)⟩,⟨Z3210,Z7692,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z766 15),Z4793,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1824 36),Z5706,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2695,(R (R Z6952 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3376,Z7831,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3668,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1142,Z5145,Z1142,Z1142⟩,⟨(R u102 Z2059 102),Z6098,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2911 u88 88),(R (R Z7399 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1425,Z5340,Z1425,Z1425⟩,⟨(R u36 Z2256 36),Z6566,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3097,(R (R Z7543 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),Z4524,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R Z5531 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z6818,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3229,Z7734,Z3229,Z3229⟩⟩,⟨⟨Z940,(R Z4825 u90 90),Z940,Z940⟩,⟨(R u36 Z1843 36),Z5745,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2739 113),Z7028,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4891,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1958 102),(R Z5840 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),Z7096,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3724,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1280,Z5205,Z1280,Z1280⟩,⟨(R Z2134 u106 106),Z6311,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2976,(R (R Z7496 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z482 u12 12),Z4044,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1480,(R Z5401 u106 106),Z1480,Z1480⟩,⟨(R Z2347 u111 111),Z6675,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3124,(R (R Z7565 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5575 u90 90),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2598 49),Z6849,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3261 127),Z7765,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,Z5075,Z1051,Z1051⟩,⟨(R u102 Z1974 102),Z5959,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2840 127),Z7141,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z294,Z3773,Z294,Z294⟩,⟨(R Z1310 u18 18),Z5245,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2154,(R (R Z6382 u24 24) u88 88),Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7512 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4272,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,Z5456,Z1506,Z1506⟩,⟨(R u112 Z2390 112),Z6738,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3194,Z7649,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z734 15),Z4765,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨Z2665,Z6881,Z2665,Z2665⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7791,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R Z5109 u90 90),Z1096,Z1096⟩,⟨Z2016,Z6059,Z2016,Z2016⟩,⟨Z2886,(R (R Z7307 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z364,Z3842,Z364,Z364⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨Z2223,Z6503,Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4420 u90 90),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1528,(R Z5510 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2514 49),(R (R Z6799 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,Z7700,Z3216,Z3216⟩⟩,⟨⟨(R u82 Z902 82),Z4798,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1828 36),Z5727,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R (R Z6958 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3393,Z7837,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z5166,Z1168,Z1168⟩,⟨Z2066,Z6131,Z2066,Z2066⟩,⟨(R u49 Z2927 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,Z5352,Z1429,Z1429⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6590,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3105,(R (R Z7548 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5537 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6826,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),Z7738,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z949,(R Z4852 u106 106),Z949,Z949⟩,⟨(R Z1892 u38 38),(R Z5817 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2750,Z7034,Z2750,Z2750⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z4897,Z1004,Z1004⟩,⟨(R u102 Z1962 102),(R Z5851 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2797,Z7114,Z2797,Z2797⟩⟩,⟨⟨(R Z273 u38 38),Z3738,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5220,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2141,(R (R Z6350 u24 24) u88 88),Z2141,Z2141⟩,⟨Z2984,(R (R Z7500 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z486 76),Z4140,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1492,Z5415,Z1492,Z1492⟩,⟨Z2358,Z6691,Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z7587,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,Z4700,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6854,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3266 63),Z7770,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3604,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1058,(R Z5081 u106 106),Z1058,Z1058⟩,⟨Z1978,Z5999,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z7152,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3811,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1343,(R Z5261 u106 106),Z1343,Z1343⟩,⟨Z2158,(R (R Z6389 u24 24) u88 88),Z2158,Z2158⟩,⟨(R u63 Z3023 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4328,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1510,(R Z5481 u106 106),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,Z7659,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),Z4773,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6898,Z2678,Z2678⟩,⟨Z3318,Z7802,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z141,Z141⟩,⟨Z1110,Z5116,Z1110,Z1110⟩,⟨(R Z2028 u111 111),Z6071,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2897,(R (R Z7313 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z378 u24 24),Z3858,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R Z5320 u106 106),Z1399,Z1399⟩,⟨(R Z2237 u111 111),Z6539,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3086,(R (R Z7533 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4452,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1535,(R Z5519 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2525 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3221,Z7710,Z3221,Z3221⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z4813 u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u36 Z1832 36),(R Z5735 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2706 49),Z6992,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,Z7845,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R Z5176 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2076 112),Z6147,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2943 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1439 76),Z5365,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,Z6607,Z2318,Z2318⟩,⟨Z3110,(R (R Z7552 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z688,Z4628,Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5559 u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6832,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3241 63),Z7748,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z960,Z4857,Z960,Z960⟩,⟨Z1897,(R Z5822 u106 106),Z1897,Z1897⟩,⟨(R Z2777 u38 38),(R (R Z7083 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29090 ok29090)
