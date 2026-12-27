import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s41719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 107764085456946) (lf 57349)) (node (lf 188431) (lf 100066497396790) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 7896017197248293535772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 882780300131205128) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 3342673) (lf 15838576728) (lf 110511187370117)) (node (lf 1548429) (lf 119860458971226) (lf 1548429) (lf 1548429)) (node (lf 1062962225558880396) (lf 119852807749678) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712114419) (lf 101161445851192) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 3375485) (lf 945857082992246840) (lf 14161191059)) (node (lf 1098981675319574676) (lf 963869282075574288) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151174) (lf 9150512901047276126260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615723) (lf 9127559176) (lf 8389615723) (lf 8389615723))) (node (node (lf 48932092846089) (lf 89620399128600) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 6863008534118911098904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 117661435084864) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 882782498953134092) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3424567) (lf 12348751928) (lf 1597575)) (node (lf 2214830097) (lf 112162669617210) (lf 2214830097) (lf 2214830097)) (node (lf 128107132035271) (lf 112160655540252) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 945832893937762316) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3359067) (lf 9002857875967457067046) (lf 11476787339)) (node (lf 32439284424723) (lf 1117010366271782998) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071971074416656582) (lf 138552156323886) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147507) (lf 1044943972181205062) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931263069331460) (lf 10939293742) (lf 8707773033276978577468) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 113263120072720) (lf 101717107957927) (lf 101717107957927)) (node (lf 189124053770264) (lf 927841584031465526) (lf 189124053770264) (lf 189124053770264)) (node (lf 68727732084845) (lf 909801897425715208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378259) (lf 927831143905607708) (lf 1946378259) (lf 1946378259)) (node (lf 103916399665309) (lf 112160387104792) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008067021611204) (lf 13691846768) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326211) (lf 103364025614356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 111063828348996) (lf 13221568645)) (node (lf 30239724199943) (lf 113262784528448) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 112160655933468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323209296) (lf 81370236551188) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918820095354028164) (lf 3342691) (lf 936842186887659562) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 837753097467133968) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728595) (lf 918834391621746740) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 100066497314832) (lf 9003056046445689634876) (lf 12147925125)) (node (lf 66524816023607) (lf 702645107840745496) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846287716380) (lf 963870383332311094) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104664527037) (lf 666609716570521612) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 13690585123) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 981896879154085912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 138551887888496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 7674692292762348781588) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 13556744266) (lf 11208351879)) (node (lf 15637880969) (lf 119860190535770) (lf 15637880969) (lf 15637880969)) (node (lf 8634058123378647646346) (lf 109963377033262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 15570108511) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389073414974177288) (lf 3482023) (lf 7748479288848530505784) (lf 10035389073414974177288)) (node (lf 11363716799950966136882) (lf 85769423388688) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443400389) (lf 1116991671687970868) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445145505848) (lf 630578720528236552) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642899) (lf 819744752580083736) (lf 9003056057440805912656) (lf 14429642899)) (node (lf 1116994424628740248) (lf 927825091356901400) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942183) (lf 981896881435787322) (lf 942183) (lf 942183)) (node (lf 909407) (lf 747674509863337996) (lf 909407) (lf 909407))) (node (node (lf 103914386186389) (lf 98966985769012) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221259480481796) (lf 837755296490569756) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117020816129425608) (lf 8043744299713359953998) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490077) (lf 11140825126) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 115460666966066) (lf 90119)) (node (lf 1319067) (lf 112162401181750) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 819740898383806492) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329750628) (lf 945830694914506760) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1138699) (lf 3277139) (lf 16375513180) (lf 1138699)) (node (lf 129754989936780) (lf 136353133387896) (lf 129754989936780) (lf 129754989936780)) (node (lf 61028331806795) (lf 13691846702) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662517) (lf 891820484734795844) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 1098979471933538360) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1135006070465789968) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 9298122882434240004148) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 7453250292487068925960) (lf 8255332411) (lf 8255332411))) (node (node (lf 84122774184073) (lf 1134996726496591896) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 7600878297068635340824) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 138552156323904) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 936825694481678348) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335443) (lf 3309881) (lf 134152767569976) (lf 1335443)) (node (lf 4362346513) (lf 102265521045562) (lf 4362346513) (lf 4362346513)) (node (lf 114912455598217) (lf 1116978477548437532) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210991) (lf 1044912086343999500) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3178845) (lf 9002947947960004640806) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 119857707090010) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 1117005965339246638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986896951) (lf 111056580591679) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516339626131) (lf 13691543619) (lf 8560226102284798001212) (lf 99516339626131)) (node (lf 100617327796375) (lf 138551887888400) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 112163609296950) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558125) (lf 9002956938666584981512) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644179) (lf 89620667564060) (lf 3959644179) (lf 3959644179)) (node (lf 12685058205) (lf 83570400428056) (lf 12685058205) (lf 12685058205)) (node (lf 7986798663) (lf 981897981886939214) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 114359142055956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 882786900221427845) (lf 3178821) (lf 127556503011396) (lf 882786900221427845)) (node (lf 10847144912192639614982) (lf 119859854393408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 8043708243428550230044) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 11946156082) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3309929) (lf 828760194145517618) (lf 3154255887)) (node (lf 1482805) (lf 927825091356721168) (lf 1482805) (lf 1482805)) (node (lf 12470512453668972421186) (lf 837768491032854580) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440393833) (lf 129749620555839) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910023) (lf 13423108112) (lf 108857825886278) (lf 1677910023)) (node (lf 66524279119897) (lf 702645109048705048) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 112162668806202) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 103363488743436) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537051025429) (lf 117658683621422) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 7896134288639582126104) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 113263388786766) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 936830092259754004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13959364688) (lf 13356032135)) (node (lf 58827831894059) (lf 13423108208) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 102258876825646) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867123) (lf 909818390569893926) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 3195253) (lf 8707709980683172020280) (lf 1204243)) (node (lf 101716973740181) (lf 4295344144) (lf 101716973740181) (lf 101716973740181)) (node (lf 16376283332) (lf 981894682009878580) (lf 16376283332) (lf 16376283332)) (node (lf 136905775456441) (lf 7674512142180183867400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253401) (lf 109961363611672) (lf 127550328897624) (lf 1253401)) (node (lf 67624059232299) (lf 1116976278525034520) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 9298086856935755857978) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 6936804511016068513804) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 109964250480692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495621) (lf 927827290380156956) (lf 13490495621) (lf 13490495621)) (node (lf 8255266859) (lf 981897975981359182) (lf 8255266859) (lf 8255266859)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 129754318340146) (lf 1106053)) (node (lf 1269911) (lf 981884785264377910) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 9297978754052024352796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127639757) (lf 1062924286098661384) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 3473751) (lf 6936804525309719674918) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 981897979403911246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028197556239) (lf 13422690350) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641205941) (lf 107758515585092) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004465171) (lf 3383707) (lf 891816086218522684) (lf 29139004465171)) (node (lf 65424767508503) (lf 1116992771199516688) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211594469526) (lf 1135006070466281524) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980599003) (lf 7748434226463977652232) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094446217) (lf 819744752848519196) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504349) (lf 9297978751853001097240) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 1135020364117164096) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1044912086343942156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3440955) (lf 114361826410556) (lf 872488965)) (node (lf 1335331) (lf 13423108160) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 963880281889751068) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 801722103908155412) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 3342685) (lf 6936804527508742930474) (lf 15944059559941)) (node (lf 133602945179827) (lf 136352529055856) (lf 133602945179827) (lf 133602945179827)) (node (lf 184723389923344) (lf 1135024762163740718) (lf 184723389923344) (lf 184723389923344)) (node (lf 113038991888536552793096246) (lf 945870277333106768) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99516339658901) (lf 138549404860483) (lf 945859282015502396) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 13691125776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 1135017069474971702) (lf 120410617757850) (lf 120410617757850)) (node (lf 68726792364093) (lf 9003074032256896827400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 98966985670702) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 927851484602286104) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 981902379933450326) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 127553281785876) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 114362497499206) (lf 2617319431)) (node (lf 1035927981061849222) (lf 136352529055808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 9298275991627431346204) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 13154115652) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 3260781) (lf 846774592386596914) (lf 13892706439)) (node (lf 33538661834773) (lf 1116976278524854288) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 9150422829054728552500) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 1062977062656868447) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175943) (lf 119857706909712) (lf 945870276863344720) (lf 3691175943)) (node (lf 12416639157) (lf 702645112269930520) (lf 12416639157) (lf 12416639157)) (node (lf 1704096) (lf 1116994970222854202) (lf 1704096) (lf 1704096)) (node (lf 1056887) (lf 115458116829196) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 7516741678) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 8043744270026546003992) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098148) (lf 117661435297878) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326229) (lf 93469628776486) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 134154378182736) (lf 13745036271621)) (node (lf 15772115115) (lf 136352865214584) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323589) (lf 981886979388424238) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300533) (lf 882798991828877354) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570207763) (lf 3309943) (lf 7674755362948341383224) (lf 5570207763)) (node (lf 134702322573461) (lf 119852807602192) (lf 134702322573461) (lf 134702322573461)) (node (lf 134154513055892) (lf 927853685504589876) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410315284712) (lf 97865662087176) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759301641) (lf 112160386867224) (lf 1099005860212703324) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 900818891721572376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 13691846720) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 8560117989505461846028) (lf 2056383) (lf 2056383))) (node (node (lf 846763051944411276) (lf 927840490224205876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412634141899923931268) (lf 1116978477548290076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 981902374027870294) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 111062083518506) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 108863999754296) (lf 1597573)) (node (lf 1564823) (lf 102265520652346) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 837755300114546716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 846753702135431180) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3211609) (lf 7453331373773036159014) (lf 9597722763)) (node (lf 63225610018867) (lf 1135020366734786638) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967755) (lf 117661435084846) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980549813) (lf 936857580520210502) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182728842672787832836) (lf 3506559) (lf 7748542341442337062972) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 13690732560) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882073) (lf 918836590779252790) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 828737104401334280) (lf 16846250203) (lf 16846250203))) (node (node (lf 828746454143238280) (lf 109962102800412) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311925) (lf 837753101091291160) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 1135043453861691456) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 91269397528596) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 127555966140476) (lf 4630618117)) (node (lf 1368227) (lf 13691543616) (lf 1368227) (lf 1368227)) (node (lf 1044949476249731208) (lf 1135017067730141212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 70926084186217) (lf 909808494965243924) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758472331) (lf 3195235) (lf 9002857878166480322602) (lf 13758472331)) (node (lf 102816619585683) (lf 702645106632753168) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448525) (lf 138546787516462) (lf 14027448525) (lf 14027448525)) (node (lf 16712130743) (lf 1062963868517261392) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957909) (lf 107212584452112) (lf 1062952873400926268) (lf 12147957909)) (node (lf 35737953558581) (lf 1135020364117164048) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 1117004869988712502) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 7231790286609372577804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 13086752814) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1117002668952191000) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 119860190117978) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 129755660517446) (lf 9597689991)) (node (lf 15637733513) (lf 113263120769102) (lf 15637733513) (lf 15637733513)) (node (lf 129207314768011) (lf 112162266054702) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662515) (lf 14093639762) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 3375473) (lf 936846584934170674) (lf 18143082815497)) (node (lf 64325524332597) (lf 837755296490422288) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698569875) (lf 927840484519837748) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445950943320) (lf 6789032397843495747592) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893319) (lf 138549404860432) (lf 1062963868517204048) (lf 10268893319)) (node (lf 136901614297241) (lf 819738698689396760) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 109963645943866) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 129751768203276) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 138546786975779) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1116976278525575192) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1117012568046501978) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244315) (lf 107763280150566) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10268778631) (lf 3211601) (lf 129756465823826) (lf 10268778631)) (node (lf 1548459) (lf 113263388508195) (lf 1548459) (lf 1548459)) (node (lf 1062963875027697860) (lf 13422297134) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13724918087124272316468) (lf 882803389875388466) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 936849883737489464) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 819754091852234768) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587159) (lf 1117004869854494772) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 111059801817096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48929945329673) (lf 927848735823216664) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 8043591147639215128600) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 13422690368) (lf 1892515) (lf 1892515)) (node (lf 1153058960071049406) (lf 846753701665669132) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 778273) (lf 1116991671687872547) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 810733699129049116) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 1135043453861691504) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 127554758180906) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 108863597101106) (lf 90117)) (node (lf 778263) (lf 107214598045750) (lf 778263) (lf 778263)) (node (lf 118211393167559) (lf 810733702350274588) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 891787499385962504) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3162451) (lf 16375513176) (lf 13490004101)) (node (lf 1941693) (lf 13691125795) (lf 1941693) (lf 1941693)) (node (lf 1062963875027648652) (lf 7516717102) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905641320629) (lf 1062950674377728056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 3391869) (lf 101161244491832) (lf 12013723795)) (node (lf 1098981675520925844) (lf 981883680853491728) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 103367511432038939215151126) (lf 9298086853637220974644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 127552476479496) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 107212585173016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 819738699360550936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 119860458373184) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 8560181039900245147660) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3506487) (lf 12348784696) (lf 1204363)) (node (lf 4362346525) (lf 927843788759089210) (lf 4362346525) (lf 4362346525)) (node (lf 114912455614601) (lf 927827290380304412) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584211051) (lf 76971720040460) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3391835) (lf 891803991590617126) (lf 13624270987)) (node (lf 63225878470707) (lf 1117010368419266646) (lf 63225878470707) (lf 63225878470707)) (node (lf 936862535504150670) (lf 963883575726948398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147479) (lf 1062958370959122502) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 100066497421366) (lf 7748569363040101335100) (lf 86321931657363)) (node (lf 101717107957911) (lf 117661166649360) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 100063074844726) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 936823495189987336) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1946378251) (lf 963859940924637212) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021045) (lf 927825091357048856) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 136353133691000) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 114362363281476) (lf 10000375941)) (node (lf 56628540203047) (lf 117658683621440) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 1117004868243882012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 1044916484390510612) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3178857) (lf 1044928579018358826) (lf 1171471)) (node (lf 8929043885775664726162) (lf 83567178874896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026216531) (lf 819754095744565300) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 6174736447) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 102265520603152) (lf 1044942872669552708) (lf 6641530511650192507012)) (node (lf 66524279136281) (lf 6641530511643681980440) (lf 66524279136281) (lf 66524279136281)) (node (lf 1567320846287716380) (lf 1116992771199991862) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975724) (lf 91268860657676) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8043618171440365453450) (lf 13691543598) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 112160387498008) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 1135043458961997944) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 846758099712180244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 127556905664586) (lf 13355835527)) (node (lf 127555698213000) (lf 119860189937731) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634058124478159274122) (lf 112162400288814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 15838576735) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512728588) (lf 3506545) (lf 846777890921480248) (lf 10035389081661512728588)) (node (lf 93091568025198314593337364) (lf 1116978477548142608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14161584277) (lf 1135006070465888308) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955257345633878072) (lf 630578720796672008) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159239) (lf 837759151089598488) (lf 9003074071839315427408) (lf 12282159239)) (node (lf 1531963) (lf 963853888912736280) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 112162669199418) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 7453250294686092181516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 109963242799139) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 85766202310684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 963883577471844430) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 11946098738) (lf 155655)) (node (lf 1319063) (lf 112163273752630) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 900819991501651996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441600868458) (lf 74773166751752) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1006739467) (lf 3359063) (lf 129757942218856) (lf 1006739467)) (node (lf 25841409253391) (lf 136353133650040) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 113263120072750) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980582645) (lf 909834883244310596) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 3506557) (lf 9003074058645175894072) (lf 1220629)) (node (lf 65424767508531) (lf 100059853537296) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116164759) (lf 981883682330198068) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 765686709349597192) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 1135014318682636312) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026805) (lf 7896026202248525037592) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 963883575726948416) (lf 7852597349) (lf 7852597349)) (node (lf 2105597) (lf 9002947933666353479692) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597587) (lf 3326265) (lf 107764756545596) (lf 1597587)) (node (lf 10805813401) (lf 1116994973108994106) (lf 10805813401) (lf 10805813401)) (node (lf 128106595131529) (lf 1134992876326354972) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 1062926485121916940) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 945847187119161382) (lf 7453250302387237781643)) (node (lf 92487031319406406267060242) (lf 1117012565295038554) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 1135020364117164078) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 111057050468426) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 113260637044803) (lf 8707800054874742849596) (lf 10537312403)) (node (lf 135801968418983) (lf 113263388508176) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 963880283634581558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1044909887320686600) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127827) (lf 1116982328255512604) (lf 6107127827) (lf 6107127827)) (node (lf 16980091061) (lf 1116976278525181976) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 113263120351310) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 115458653700116) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3195205) (lf 129755526299716) (lf 1105927)) (node (lf 12282290311) (lf 10939662400) (lf 12282290311) (lf 12282290311)) (node (lf 129206509478091) (lf 8043744272225569259548) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896979) (lf 12348809272) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 3178861) (lf 8707691962986127622194) (lf 5301739535)) (node (lf 33538930286643) (lf 963853888912556048) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470404365078690807826) (lf 900822192135553076) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393817) (lf 129749620613208) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3691192343) (lf 13691543568) (lf 1044943972181147718) (lf 3691192343)) (node (lf 66524816023577) (lf 900805697581842456) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 927843783054721082) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 107761535320076) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 119857706909742) (lf 33537051025421) (lf 33537051025421)) (node (lf 581699) (lf 8043708241229526974488) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 1117005970976735310) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195157) (lf 936830092528189460) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 13959397456) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 13422690371) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871749) (lf 109963645501486) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528306159669) (lf 936839988334166054) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1543675923) (lf 3277173) (lf 9002857885863061717048) (lf 1543675923)) (node (lf 134702591025331) (lf 13422149648) (lf 134702591025331) (lf 134702591025331)) (node (lf 14094467220) (lf 109963243290676) (lf 14094467220) (lf 14094467220)) (node (lf 141303956283625) (lf 666607517815701512) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13745439023113) (lf 109962102767640) (lf 129749620588632) (lf 13745439023113)) (node (lf 32439015923739) (lf 1134990677302951960) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 8043744288718243676218) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 7674674273965792755724) (lf 2105535) (lf 2105535))) (node (node (lf 720662262378037388) (lf 112162266054691) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609413) (lf 963856087935991836) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 9150566958536455831630) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 101166478721066) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 134152364916786) (lf 1138821)) (node (lf 1269903) (lf 100066497790006) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 837755296893321244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484331) (lf 666609717040283660) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885902347) (lf 3490135) (lf 7231952430489609371686) (lf 2885902347)) (node (lf 1466419) (lf 113260637323342) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 136352864600110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114357) (lf 107758515617860) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004497941) (lf 3408255) (lf 891816086486958140) (lf 29139004497941)) (node (lf 30239992635415) (lf 102258876825616) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360342678) (lf 9298276004821570879540) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 9002812823478508863496) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 837759151358033948) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860085) (lf 837753097870065688) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 981902372551442496) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 1062926485121859596) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 115461338054716) (lf 1409359877)) (node (lf 319523) (lf 13422321728) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 981894680399265820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877774) (lf 828743701672427540) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1206973497100812292) (lf 3318163) (lf 7453313361573549899818) (lf 1206973497100812292)) (node (lf 102816485367955) (lf 138549404860528) (lf 102816485367955) (lf 102816485367955)) (node (lf 1513271052884099088) (lf 119854284357678) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 114355585351760) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 83565232717840) (lf 8560235109484052758588) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 136353133035536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453652033690) (lf 927853685638807606) (lf 137453652033690) (lf 137453652033690)) (node (lf 114852675792889672658419772) (lf 81373255860236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 100066497314862) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 963880281621315608) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 117661166862422) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 13288276038) (lf 4764803079)) (node (lf 1515687) (lf 138549404860480) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 819754091852234798) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 13288333382) (lf 16577896691) (lf 16577896691))) (node (node (lf 113259295359110) (lf 3309933) (lf 846774592655032370) (lf 113259295359110)) (node (lf 64325524299827) (lf 1134990677302771728) (lf 64325524299827) (lf 64325524299827)) (node (lf 16309215443) (lf 9297996781644673400884) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 5460866824533992112136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838659591) (lf 10939662352) (lf 9002956978249003581520) (lf 5838659591)) (node (lf 101717107974297) (lf 9150287705672744402968) (lf 101717107974297) (lf 101717107974297)) (node (lf 2097312) (lf 1135009369000771642) (lf 2097312) (lf 2097312)) (node (lf 1056879) (lf 9395961868) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 136347495284771) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 963853890657894424) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1117010369023246422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 97867675353126) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 14093582418) (lf 9739988966106397196292)) (node (lf 15771984011) (lf 138551887888419) (lf 15771984011) (lf 15771984011)) (node (lf 114912724033677) (lf 102262098051118) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936103172250681444) (lf 936842187357421610) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422773267) (lf 3375481) (lf 909828285704781880) (lf 3422773267)) (node (lf 103916265447573) (lf 7516569616) (lf 103916265447573) (lf 103916265447573)) (node (lf 16376168596) (lf 963882482523619380) (lf 16376168596) (lf 16376168596)) (node (lf 9445854497302812360888) (lf 101164197019656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945346057) (lf 112161126023192) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558541550600218) (lf 918833290231054360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 113263120072768) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 8707691942095406694412) (lf 2023663) (lf 2023663))) (node (node (lf 846764701413179532) (lf 963869287243235380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630279) (lf 1134992876326207516) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 9150566962934502342742) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 114360618450986) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 111063023042616) (lf 1138823)) (node (lf 855771900466610318) (lf 107214866481210) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 114912455614661) (lf 9150422815860589019164) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 882782499154460684) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 3227993) (lf 7674692302657953431590) (lf 10403029131)) (node (lf 32439150206995) (lf 981902377450422358) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912858300559) (lf 119860458373166) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443547829) (lf 945864779774967878) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836931263069331474) (lf 3539327) (lf 909830484728037436) (lf 10182836931263069331474)) (node (lf 93694038668630720082395158) (lf 136347495432208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 189124053770326) (lf 9150422830154240180278) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846250171) (lf 846751502642413576) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278472) (lf 112160655302684) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311901) (lf 9150422813661565763608) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 113263389507662) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 93468420816916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 129754989428796) (lf 4630683653)) (node (lf 1400995) (lf 13690757184) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 927853683893977116) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 936830092729516052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246853) (lf 3228003) (lf 7453376411968333201450) (lf 10537246853)) (node (lf 133603213631667) (lf 83565970915344) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 1135043453861691438) (lf 14027448521) (lf 14027448521)) (node (lf 16577880279) (lf 115455096979538) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 89620666875920) (lf 1098981670956761148) (lf 99516339626117)) (node (lf 31339772813337) (lf 1135024762163740688) (lf 31339772813337) (lf 31339772813337)) (node (lf 191323345494106) (lf 1135019268498227254) (lf 191323345494106) (lf 191323345494106)) (node (lf 139105067245757) (lf 7305577262904345001996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698111123) (lf 13422149667) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 1135017067461705752) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1117012567778066522) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 6936804515414115024916) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 134153707094086) (lf 10134560903)) (node (lf 1515657) (lf 113263120072771) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456770) (lf 1116991671687872558) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 778328) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 3408241) (lf 7305757431078695960632) (lf 44531361882121)) (node (lf 64325255864341) (lf 85766202163216) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361377491) (lf 963869282075672628) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 6936606350433440595976) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 734172511369134104) (lf 1098992666073038928) (lf 12282175639)) (node (lf 12416622745) (lf 83567179055128) (lf 12416622745) (lf 12416622745)) (node (lf 876645) (lf 1117002671233892410) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 134149814779916) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 138549404860462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595151426) (lf 1134990677303492632) (lf 178127595151426) (lf 178127595151426)) (node (lf 16712016101) (lf 136353133035632) (lf 16712016101) (lf 16712016101)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370119) (lf 3244369) (lf 134154512400466) (lf 110511187370119)) (node (lf 1400973) (lf 113263389204558) (lf 1400973) (lf 1400973)) (node (lf 936861435992506508) (lf 13690732590) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13724936101522781798452) (lf 891810589130145842) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10134659219) (lf 3539321) (lf 8560226100085774745656) (lf 10134659219)) (node (lf 846777897163571348) (lf 98960341893136) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 65426781003847) (lf 1135019268364009524) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180968632) (lf 114358336749576) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48932092846101) (lf 963859940656201752) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 810731503327019032) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 136352864600128) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 846753701934104588) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 1116991671687995444) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 900818891990007836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 630578720997998600) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 134151828045866) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 111062620389426) (lf 155653)) (node (lf 778255) (lf 109963377926198) (lf 778255) (lf 778255)) (node (lf 127007486189767) (lf 9150395794262824747036) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930661) (lf 909801897895477256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490135177) (lf 3195219) (lf 15570108508) (lf 13490135177)) (node (lf 1941645) (lf 13691543664) (lf 1941645) (lf 1941645)) (node (lf 1695823) (lf 136347495432238) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 882808887433527356) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 3416479) (lf 1044936275599786040) (lf 12013756563)) (node (lf 1499191) (lf 98963563118608) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8043744285419708792884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 129751499767816) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210772) (lf 1116982327987077144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 900819991233216536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 13691125824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 909804096448970764) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3522871) (lf 127555697705016) (lf 1335435)) (node (lf 2214797329) (lf 963872585778118714) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147913) (lf 963856087936139292) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211047) (lf 76972190007308) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3473755) (lf 8707755006783841157158) (lf 11476885643)) (node (lf 63225878437907) (lf 1135024764781297750) (lf 63225878437907) (lf 63225878437907)) (node (lf 1071971074416656526) (lf 981897974504865838) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147447) (lf 936859779543466058) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 10939293760) (lf 936852082492309564) (lf 99516071190675)) (node (lf 135802102669491) (lf 13422690320) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 1116992771199598646) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 9002947931467330224136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 963853888912883736) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 138552156946556) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13154058308) (lf 13221601413)) (node (lf 56628540137479) (lf 117660831105088) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519691862294538) (lf 1135019266753396764) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986913395) (lf 1062930883168428052) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 3211625) (lf 6936804531906789441586) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 109961363521552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63227757748243) (lf 9150404814656219037748) (lf 63227757748243) (lf 63227757748243)) (node (lf 9150697582724241866934) (lf 6376095832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 10939269136) (lf 9002947965552190685254) (lf 1237015)) (node (lf 35737953542169) (lf 6715317487938654404632) (lf 35737953542169) (lf 35737953542169)) (node (lf 191323345494044) (lf 9298276005921082507318) (lf 191323345494044) (lf 191323345494044)) (node (lf 9445872513900345131196) (lf 97865930522636) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 13690757166) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 1117004867975446552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 963883583645859918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 846758099980615700) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 134153975529546) (lf 11208417415)) (node (lf 1400875) (lf 119860190797914) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 100063074762798) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 16375513183) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728584) (lf 3539313) (lf 846777891189915704) (lf 10035389081661512728584)) (node (lf 11363716799950966136852) (lf 1134992876326060048) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443400341) (lf 112163609280564) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554793) (lf 81372987424776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 89620398735384) (lf 115454895652946) (lf 14429642887)) (node (lf 33539064487979) (lf 981868287690653720) (lf 33539064487979) (lf 33539064487979)) (node (lf 942115) (lf 1117004870257147962) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 765688908372852748) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 109963243708468) (lf 103914654638229) (lf 103914654638229)) (node (lf 13758963909) (lf 109961632137244) (lf 13758963909) (lf 13758963909)) (node (lf 7315742795) (lf 9150548944137946316878) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 129753513033766) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 11946131506) (lf 155659)) (node (lf 1319055) (lf 927841589735833654) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 918834390011133980) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 74773166784520) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812045835) (lf 3408215) (lf 134155988795496) (lf 1812045835)) (node (lf 61026049810471) (lf 138552156643452) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 117661166649390) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 936856481008582724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15944596496403) (lf 3539325) (lf 7453376421863937851452) (lf 15944596496403)) (node (lf 31339772698647) (lf 109963377033232) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9150566944242804670516) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 6789203534629336137736) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 89620667023388) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 819738702581776408) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 981897974504865856) (lf 7047258181) (lf 7047258181)) (node (lf 2105593) (lf 945832893468000268) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 108864268189756) (lf 7158066364012550996100)) (node (lf 1319069) (lf 1135009371618508858) (lf 1319069) (lf 1319069)) (node (lf 128107132035209) (lf 112163609083932) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 9932890132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3277149) (lf 1044926379995103270) (lf 1155085)) (node (lf 102816619602099) (lf 1135026963804553306) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434513) (lf 981902372551442478) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 111057050501194) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 119857706909763) (lf 9002947960054632546364) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 117661435084816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 109963377508406) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 1062924286098604040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 16980091037) (lf 1134990677303099416) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 1117005970708299854) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9932832788) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 134153572876356) (lf 1006706695)) (node (lf 15503646887) (lf 13087146048) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455051) (lf 1116978477548830748) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896947) (lf 12819333180) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3195245) (lf 9002839868166017318962) (lf 5301985295)) (node (lf 31339638579221) (lf 981868287690473488) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512451469747699730) (lf 918836590645035060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295513) (lf 127550328922204) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838675991) (lf 113260637044752) (lf 936859779073704010) (lf 5838675991)) (node (lf 11511308765289750364184) (lf 918820096091324440) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 17248690337) (lf 963872580610555962) (lf 17248690337) (lf 17248690337)) (node (lf 1153060609204256956) (lf 111060070252556) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237069837) (lf 7516569635) (lf 51129237069837) (lf 51129237069837)) (node (lf 614467) (lf 927825093638864920) (lf 614467) (lf 614467)) (node (lf 1621361843598311524) (lf 1135020369486250062) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3277077) (lf 1044916484390453268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3359055) (lf 127557308317776) (lf 1122313)) (node (lf 10994736881380117200906) (lf 136352864952440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713566560397) (lf 112162668757038) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 1062940778773078054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 3309941) (lf 7674737348549831868472) (lf 1812111379)) (node (lf 103915996995733) (lf 13690585104) (lf 103915996995733) (lf 103915996995733)) (node (lf 16376283284) (lf 1117002670831239220) (lf 16376283284) (lf 16376283284)) (node (lf 141303956283577) (lf 91268592222216) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759301653) (lf 109961363873816) (lf 134148203970648) (lf 31337759301653)) (node (lf 67623924949035) (lf 6715425574329711493144) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 1135009369001164858) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 828739303156154380) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413228692) (lf 112162266964020) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758931077) (lf 981870486713909276) (lf 13758931077) (lf 13758931077)) (node (lf 16040960235) (lf 9298140911126400680014) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 103365502009386) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 103366441533496) (lf 1204357)) (node (lf 1564827) (lf 1116992774085738550) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 900822190524940316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726093) (lf 9396019212) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033385995) (lf 3539287) (lf 8707691956389057855526) (lf 5033385995)) (node (lf 32439284441139) (lf 1117005968225271886) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 138551887888430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 1044942872669577284) (lf 16980549861) (lf 16980549861))) (node (node (lf 29138736029701) (lf 3441023) (lf 8560181066288524214332) (lf 29138736029701)) (node (lf 65424633258023) (lf 1135009369000722448) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254360244374) (lf 837769590544482358) (lf 135254360244374) (lf 135254360244374)) (node (lf 16846315739) (lf 6936804508817045258248) (lf 16846315739) (lf 16846315739))) (node (node (lf 720660063086346376) (lf 89620667170844) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570860061) (lf 900822190256504856) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 136347495825472) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1044912086343974924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 12617187388) (lf 4630585349)) (node (lf 352291) (lf 13423370304) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 109961632677916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946281) (lf 882786897200971796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 828755795830571050) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 1135043456478969976) (lf 133603213615283) (lf 133603213615283)) (node (lf 184725470322704) (lf 1117012562409111598) (lf 184725470322704) (lf 184725470322704)) (node (lf 16712130791) (lf 114355585384528) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190661) (lf 89620398407696) (lf 103360267747388) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 138552156323856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453651968154) (lf 963882482657837110) (lf 137453651968154) (lf 137453651968154)) (node (lf 114852675792889672658288700) (lf 6124985642184786214924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 102265520603182) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 981894680130830360) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 1117010368754810966) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 134150351650836) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 13288308806) (lf 2617434119)) (node (lf 1368201) (lf 138551552344128) (lf 1368201) (lf 1368201)) (node (lf 120410416439435) (lf 98960341893166) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 13556768842) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3342701) (lf 8560136024794692288562) (lf 9346855575561)) (node (lf 64324987412501) (lf 85764994203664) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 109963242897460) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 76974940848136) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838921751) (lf 136350381572112) (lf 114355384025168) (lf 5838921751)) (node (lf 12416639129) (lf 9297861658262689251352) (lf 12416639129) (lf 12416639129)) (node (lf 17181573280) (lf 112163609329722) (lf 17181573280) (lf 17181573280)) (node (lf 1056863) (lf 9395994636) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 136350381572142) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 9150548914451132366872) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 1135024767532761174) (lf 16712016103) (lf 16712016103)) (node (lf 3490073) (lf 101166210285606) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188959098322862084) (lf 3490127) (lf 14093615186) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 138551888207996) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306155323533) (lf 1116994970222805038) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434676557187077582389300) (lf 93464394457130) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570256915) (lf 3424633) (lf 7748569360841078079544) (lf 5570256915)) (node (lf 134702859493557) (lf 136347495284752) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 981896881033134132) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 103363220307976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619751945) (lf 112160387129368) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 7600869289869380583448) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 117661166649408) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 9002839847275296391180) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 981883685752750132) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 6715425576528734748700) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 9298140915524447191126) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 11409227818) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 114361557975096) (lf 1204359)) (node (lf 1318945) (lf 109963646361658) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 9297996768450533867548) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484301) (lf 891789698409218060) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 3277145) (lf 846767995585265702) (lf 11476770955)) (node (lf 63225878454323) (lf 981902379597906006) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405666967751) (lf 13691125806) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298276040563618513076) (lf 108858027212870) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836929063844724740) (lf 10939293712) (lf 909830484996472892) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 138546787123216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189121973370904) (lf 109963377115190) (lf 189121973370904) (lf 189121973370904)) (node (lf 16846119099) (lf 846751502910849032) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635262088) (lf 112161126055964) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810909) (lf 9297996766251510611992) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676933) (lf 117661436018774) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 97866467393556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 134153036005436) (lf 9463472261)) (node (lf 1466531) (lf 13691805760) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 963882480913006620) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 945837291984273428) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13758472325) (lf 3260771) (lf 7748542331546732412970) (lf 13758472325)) (node (lf 133603213598867) (lf 810731499300257808) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027432137) (lf 819754092523339828) (lf 14027432137) (lf 14027432137)) (node (lf 16577880247) (lf 115455097012306) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 10939121680) (lf 1044938474623041596) (lf 10537312389)) (node (lf 66524279136309) (lf 136347495825424) (lf 66524279136309) (lf 66524279136309)) (node (lf 191321265094684) (lf 8043708257722201391158) (lf 191321265094684) (lf 191321265094684)) (node (lf 141304224719085) (lf 7674512144379207122956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627467) (lf 13423108142) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 927853683625541656) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 1135026966287581274) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 7674674278363839266836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 114362765934666) (lf 11208302727)) (node (lf 1908921) (lf 113263121031246) (lf 1908921) (lf 1908921)) (node (lf 8043708269824413548682) (lf 1135006070465789998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 778332) (lf 16577880243) (lf 16577880243))) (node (node (lf 44532435656717) (lf 3441009) (lf 7453331383668640809016) (lf 44532435656717)) (node (lf 64325524299797) (lf 109961631989776) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410953375891) (lf 981883680853590068) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 7305541231908302716936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 1062963868517236816) (lf 14429659287)) (node (lf 16711622837) (lf 109961363701784) (lf 16711622837) (lf 16711622837)) (node (lf 942181) (lf 1135017069743407162) (lf 942181) (lf 942181)) (node (lf 974959) (lf 7305658327697637818380) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 819754099167117364) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178125514752004) (lf 9298275989428408090648) (lf 178125514752004) (lf 178125514752004)) (node (lf 15638241481) (lf 138552156323952) (lf 15638241481) (lf 15638241481)) (node (lf 3391773) (lf 114360350015526) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490004103) (lf 3260753) (lf 753752) (lf 13490004103)) (node (lf 1941675) (lf 113263388508227) (lf 1941675) (lf 1941675)) (node (lf 8707800064226900869260) (lf 113254932676654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724936103172250566708) (lf 846777891391242296) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10403094675) (lf 3187075) (lf 9002947957855609290808) (lf 10403094675)) (node (lf 1098981675520925874) (lf 109963242799120) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 47834326425623) (lf 7896134304032744914996) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 115457848393736) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188937) (lf 963877532842246168) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260109995) (lf 9150395792063801491480) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 138551887888448) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 8560136003903971360780) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 1135006073083625524) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 918833290499489820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 666607518017028104) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 101167015591986) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 114361155321906) (lf 286725)) (node (lf 86441664369572614215221262) (lf 109964250497078) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 9297969746852769595420) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 936823495659749384) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900803497552822404) (lf 3227987) (lf 15838576732) (lf 900803497552822404)) (node (lf 15906349197) (lf 13691125827) (lf 15906349197) (lf 15906349197)) (node (lf 44535523139655) (lf 138546787123246) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 1098981670956818492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 3441021) (lf 1062950674377703480) (lf 14161436819)) (node (lf 31339772796967) (lf 1116991671687872528) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 963869283820683316) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 134149546344456) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054252200188107210760) (lf 1116999920173121560) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 918834389742698520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 136353133035584) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 936825694213242892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3178809) (lf 129754720993336) (lf 1597579)) (node (lf 4362346521) (lf 981886984287633466) (lf 4362346521) (lf 4362346521)) (node (lf 128107132035269) (lf 85769423683612) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584211023) (lf 76972190040076) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3490139) (lf 909818390100131878) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416623758) (lf 113257214492718) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986896983) (lf 945866978798223434) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876947) (lf 13423108163) (lf 936852082760745020) (lf 10268876947)) (node (lf 135802102669479) (lf 136352864600080) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1135007169977516086) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 945830694444744712) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 981868287690801176) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 963883583377424462) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 111060607123476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13154091076) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 119857706909760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 7896134290838605381660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 11409285162) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3260777) (lf 828760193877082162) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 112160386777104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63228026183699) (lf 9297978767246163886132) (lf 63228026183699) (lf 63228026183699)) (node (lf 2039929) (lf 127550328922200) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 13086752784) (lf 945864779305205830) (lf 1677910035)) (node (lf 66524816023605) (lf 6862891440528599253016) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 109963645550650) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 101164465455116) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15944730714125) (lf 113260637044782) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1135019266484961304) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 981897982155374670) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391763) (lf 882786896999645204) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 115462680232016) (lf 13355901063)) (node (lf 32438747488267) (lf 13422690339) (lf 32438747488267) (lf 32438747488267)) (node (lf 130306155323595) (lf 1116992771199516718) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 882796792805621798) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512712200) (lf 3178869) (lf 8560136028093227171896) (lf 10035389081661512712200)) (node (lf 103916265447603) (lf 102258474074128) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443285653) (lf 927851486481334324) (lf 16443285653) (lf 16443285653)) (node (lf 136905775554745) (lf 6936642379230459625480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 107212584779800) (lf 1044950569250914386) (lf 14429905047)) (node (lf 33539064422427) (lf 83570400280600) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 1135019268766662714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 6936777489418304241676) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 109963242922036) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369576645) (lf 112160655392796) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 9298122896727891165262) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 134151559610406) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 127555295051826) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 963870386754863158) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 9150404801462079504412) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868452) (lf 1044909887320743944) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2885787659) (lf 3424599) (lf 134156257230956) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 963883580894396494) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 43435743043599) (lf 119860189937710) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114405) (lf 945863680263340100) (lf 16712114405) (lf 16712114405))) (node (node (lf 29138736029715) (lf 3359103) (lf 7674737350748855124028) (lf 29138736029715)) (node (lf 65424767508519) (lf 112162400288784) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254360342726) (lf 1116991671688364084) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599019) (lf 6936777487219280986120) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349909) (lf 810737553593761820) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 9150404799263056248856) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1117005965339246656) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 76971988680716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3391803) (lf 111063291478076) (lf 1089541)) (node (lf 1319065) (lf 13422297123) (lf 1319065) (lf 1319065)) (node (lf 1044949476249747652) (lf 927851484870721564) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943823) (lf 747678908379611156) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3293533) (lf 6789203553321033809962) (lf 15944059559947)) (node (lf 100617462112403) (lf 136350381572208) (lf 100617462112403) (lf 100617462112403)) (node (lf 184725470322766) (lf 117655261069358) (lf 184725470322766) (lf 184725470322766)) (node (lf 7986667575) (lf 1062960569982378058) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 10939662403) (lf 945859281747066940) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 119860458373136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 137453652033738) (lf 1117002670965456950) (lf 137453652033738) (lf 137453652033738)) (node (lf 68727329235005) (lf 9003056017858387312648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 1134996726765027356) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1135011022429913244) (lf 112163609051160) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040927463) (lf 1135020369217814606) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 9932865556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 111063962566726) (lf 1543577607)) (node (lf 15503515783) (lf 136350381572160) (lf 15503515783) (lf 15503515783)) (node (lf 129207314784459) (lf 1134992876326748188) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255332403) (lf 12617244732) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 3244397) (lf 7453331380370105925682) (lf 13892706443)) (node (lf 64325255864371) (lf 83570400100368) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512453668770955282) (lf 837768494254080052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122665) (lf 129749620613212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175955) (lf 117658683621392) (lf 9002947967751213940810) (lf 3691175955)) (node (lf 11511308769138242404376) (lf 8043483061248158040088) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2097360) (lf 102262098100282) (lf 2097360) (lf 2097360)) (node (lf 1056891) (lf 114358605185036) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 10939662382) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 9150512885654113337368) (lf 680003) (lf 680003)) (node (lf 1621361844068098150) (lf 981902380201885782) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293461) (lf 1062930883168370708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 129756331606096) (lf 13745036271623)) (node (lf 12550758539) (lf 136352864600131) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871693) (lf 927843783054671918) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528306044981) (lf 846770194809847850) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422724115) (lf 3252619) (lf 891813887463702584) (lf 3422724115)) (node (lf 134702859460787) (lf 117653515911184) (lf 134702859460787) (lf 134702859460787)) (node (lf 134154513055892) (lf 1135017069340753972) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956185273) (lf 93467615510536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48929945346069) (lf 109964250251288) (lf 1099005860212703320) (lf 48929945346069)) (node (lf 67623924883483) (lf 810731500105793560) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 9298276008120105762874) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 828739303424589836) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228684) (lf 112162266177588) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369543813) (lf 85769423536156) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 1117005965339525198) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 107763548586026) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 107764488110136) (lf 1335429)) (node (lf 1237135) (lf 1135007172595253302) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 918836589034422300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590605) (lf 765688908842614796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033517067) (lf 3178841) (lf 7305757421183091310630) (lf 5033517067)) (node (lf 30240126951443) (lf 1117005970372755534) (lf 30240126951443) (lf 30240126951443)) (node (lf 114912858300615) (lf 113263388508206) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461493) (lf 1062957271447494724) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465157) (lf 3473791) (lf 7674755365147364638780) (lf 29139004465157)) (node (lf 65424633258007) (lf 13422297104) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 900822192269770806) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 7674674271766769500168) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278484) (lf 107212853215260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738221977629) (lf 918836588765986840) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 138546787516480) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 9003056020057410568204) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 12617220156) (lf 1409392645)) (node (lf 417827) (lf 13690732579) (lf 417827) (lf 417827)) (node (lf 1044949476249747592) (lf 1117002669220626460) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856946257) (lf 891794096455729172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246859) (lf 3162467) (lf 7453331375972059414570) (lf 10537246859)) (node (lf 133602810945683) (lf 1135043458626453624) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858317001) (lf 136347495825454) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130775) (lf 1044949469739343952) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 83567380201488) (lf 1044938474623008828) (lf 10268876933)) (node (lf 1515577) (lf 1117005965339246608) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 112162400763958) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672121417788) (lf 6789068428839538032652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 10939269166) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 109961364242456) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 1135024767264325718) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 747678907909849108) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 127556637229126) (lf 4765048839)) (node (lf 1908903) (lf 13691846819) (lf 1908903) (lf 1908903)) (node (lf 129206509461643) (lf 109963242799150) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 13959422032) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 3285391) (lf 8707709977384637136946) (lf 44531361898509)) (node (lf 33538930286613) (lf 810733698323546128) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309248211) (lf 112162266153012) (lf 16309248211) (lf 16309248211)) (node (lf 66527500640313) (lf 6124949611188743929864) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 136352529055760) (lf 1044949469739286608) (lf 10268893331)) (node (lf 16711622839) (lf 810731499300438040) (lf 16711622839) (lf 16711622839)) (node (lf 17181573280) (lf 981894682412531770) (lf 17181573280) (lf 17181573280)) (node (lf 1007735) (lf 127552744914956) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 136347495456814) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 9150566928849641881624) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 119860458553434) (lf 15638257865) (lf 15638257865)) (node (lf 3522841) (lf 103365233573926) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188963496369373188) (lf 3539279) (lf 127557442535506) (lf 1188963496369373188)) (node (lf 1053944578863022218) (lf 138551887888451) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886822541) (lf 1135009369000722478) (lf 130305886822541) (lf 130305886822541)) (node (lf 13724936103172250681396) (lf 1062942977796333610) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570453523) (lf 3449251) (lf 936849883469054008) (lf 5570453523)) (node (lf 134702591025301) (lf 138546786975760) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 112162266546228) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 107761266884616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759285257) (lf 112163273506840) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 7896017195049270280216) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 119860189937728) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 7674692288364302270476) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 98966986162228) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 6862999529118679597084) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1117010363386036310) (lf 16040943787) (lf 16040943787)) (node (lf 3326247) (lf 11409260586) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 115461069619256) (lf 1335431)) (node (lf 2214830105) (lf 109964250529850) (lf 2214830105) (lf 2214830105)) (node (lf 110514274869385) (lf 109961632284700) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598604) (lf 909804096918732812) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 3342681) (lf 8560136018197622521894) (lf 13624254603)) (node (lf 63225475784723) (lf 117658683834454) (lf 63225475784723) (lf 63225475784723)) (node (lf 114912858267791) (lf 136353133035566) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 108858027245638) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 89620667195420) (lf 8560199080687033729084) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 13691846672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248486510616) (lf 112162400370742) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 9002857859474782650376) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 112160655564828) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 109961363849240) (lf 12685107381) (lf 12685107381)) (node (lf 16443547845) (lf 119860459274330) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 101165002326036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 108864805060676) (lf 10000343173)) (node (lf 1368103) (lf 113260637044800) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 981896879422521372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242064) (lf 81370236518420) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13758603405) (lf 3309923) (lf 909820589123387434) (lf 13758603405)) (node (lf 6863008549520194945170) (lf 819738698689216528) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912791199944) (lf 900819993112264756) (lf 114912791199944) (lf 114912791199944)) (node (lf 16577781975) (lf 1044950569250971730) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 98966985670672) (lf 8707908141265799938108) (lf 12147990677)) (node (lf 35737953558553) (lf 1135043453861691408) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846287716380) (lf 9150512902146787754038) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719037) (lf 7748299120674179547148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 13422321710) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 963882480644571160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 136352864600176) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 828743701471100948) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13556711498) (lf 13355786375)) (node (lf 1908873) (lf 117661167542358) (lf 1908873) (lf 1908873)) (node (lf 8634004080183119200394) (lf 100059853537326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 15570108479) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 7674692312553558081592) (lf 10035172900632860393480)) (node (lf 11363464596172608782356) (lf 112160655245328) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8929206034056095482002) (lf 98963563216948) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 7748263089678137262088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 89620398587928) (lf 1098992666073071696) (lf 12282159251)) (node (lf 16711622809) (lf 112160386957336) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 963882482926272570) (lf 876647) (lf 876647)) (node (lf 974943) (lf 7748380185467472363532) (lf 974943) (lf 974943))) (node (node (lf 86322065875085) (lf 837768497676632116) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459221259480481796) (lf 810733698323693596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016073) (lf 1135043459230433400) (lf 16712016073) (lf 16712016073)) (node (lf 3473693) (lf 11140792358) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10268778629) (lf 3293521) (lf 15570108504) (lf 10268778629)) (node (lf 15906201741) (lf 117661435715670) (lf 15906201741) (lf 15906201741)) (node (lf 1062963875027697804) (lf 117653516058670) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028083) (lf 936849883938816056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 3219847) (lf 945857082723811384) (lf 12013707411)) (node (lf 1098979476296319124) (lf 112162266054672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 65426781003799) (lf 8043708256622689763380) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615731) (lf 9127526408) (lf 8389615731) (lf 8389615731))) (node (node (lf 48930482233353) (lf 981874339165716504) (lf 48930482233353) (lf 48930482233353)) (node (lf 7010609527555859234970) (lf 9297969744653746339864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 113263388508224) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 9002857861673805905932) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 837769597188259894) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 7600869292068403839004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9224444023324234301610) (lf 9127583752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 103366038880306) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p41719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf441f8446387aa118a22ec3d508b9116e1ea845aa31f08f48c7432f87760cba199c3bb06650cd61dd8334870f0ee41c3438187720e021bfc3b906fd094611c8250857f08f415f42c3847a0b0a26fc3d709bd105e1e98416865b0eec196433187760cc2163c23d058d0b0611e82c0858b08f41624277847609da20cc3d3083110561e9841488230f4c208441387a6104a22fc3d508bd11861ea8460a30f0f548c3527b87a649ea0f9c23d03e547b61dd91ec90d3011443452958b2e1a723e9c8f70fa54a4e271901e8fcf1f9c103529180760f8a947c11f246348c41f1528d8aea1a72945c8e70cf1224e45a8892904323dc41052898e3a34328bbd177054d4a1e0da81e8a50b19e41f1928390a223b21f0c0ef07c11f3e3e788eca50308bc0cd527f837e474a93ec05d00d210d293dc0690b7e106293cc23d0e261c341635181837a460293bc223071a49d60d281da8fc7211c3f14eeb8e260e02771c3bb02b60cb247ac8f711e93b6e76d8ee303aa075c7694ee39dd607447714edb9dce3b6c0e98f1ca4e71d9c3b6874287c30f2401d811d24620f82938c3d707a213ba937c1b3016e07a2936c6bf08121452935c4350872125c20c526987aa17f42c25267845e49963c5855287070ee41c15263841208440c95261845e154a92fc5e7011e159c13588c1100320e440045bda4ba08ac10881ec8b7316f42dc8778854f08dc153525d8456064a6b2cd8718860e346b2525b8b4a014c2e6925980ee472646487ad91661eb2401d1c91005495e0648290a4ab16ac32683150ace09243d188c0870b0ee41c2525387721c4c1c25251836a07ba927c77d0cda1cd2926c58d0b99147e27b851ea49708d4047826ca49310e421a849d0831491e21c918d08694916922818102f23cda922cf6d02ee3d02662c5e7046a023c914826d237e1ec25becd2516fa491465e834b1989491619f834319c12df66928b7d16da0d045b752438eda1d9437c52418efe1cd291fc15d0a2548f61dc86550cb20e1a8d7c3cd0bd646bc91b43df80720f7a91dc2090422065291cc3b90caa19641c05237846a025c13652358cae13aa3c8c5910bce0f2411a808f00721e42428c8b310a148ce104821103351f3e45987cea463214c3e8c8390fa11556116876509721552917c629076e032414748db9206241446d522d8f020f023a6c0bf016e1d34030802ca4570f241efc59107bd48a604791fc8ddf483c3c487788dd31ba43778778a44f05e408e5225812e09aa407c8fd101d488e825858f209906762c2867f0c3d06660cc820b0339488608384de863b0ed418e521f8df6212a90ec03507bd486e04f845ca43306dc0d9845ca42f20ec90ac91110051f7648287dca42705740cd52118c824724436520f8e1e1c342c2520d813e117a905c5f908be116c01287150b0948263888748a40f069c2965205813e1182901c71509ae14ca900c70b035a0dc28ffc04707e107ce3318107058507c60f8820903e547e62b391f90c191e9e2d6805707fd1bee47f87a68def1bec3b386f6a3fb00c406d80b2a3f7215442443db87920f6a8fcc8cb11fa22da8fbc5e50c110f8e1e483e2a3eb179c30451f3a33e232a8f8c3df0c1a47ae42688cf91de233a3fcd1eb0ff11e6e3cd88eb0cf51e4613687f90f2247be42483e2a3db1b0c0b38330a3d3026c8f4486190c247ae47e8848a3d3006c0098099010e479e0c6818904354796078811ea3c71b0c0b38512a3c31cd40728903120a1efa3e6c8d70f99477e43088fd0f61477637286eb0ef1476e02283f0a3b31f5445a88f8a3a71c44299460f87aa474a305c60f0ab6182a8ebd1d7031e050a8ebd1c30436062c0a151d58bca18328e9c5fd0152117a8e8c3d108e2109c1f851cf8e360e023fbc007000a1fda8e1c0fd01f6086a8bbc80f11fa239a3f8c5cd23861fc23a6c1df03c602dc10d80fb22ed1d2e3a587650e9945de11c80c1005a077c8bb51cda32e066a8bbc1e322ed462e11e82f123151fde32482a68f471e8c3fb485d916621728e5c7630c82243c8e4c91111b1471e47e886090ab1e4442a51c590aa470e47e88c2a383179c2f28ff0a37f23f43fc51bd8e5618328ddc7310c1946e642b8862a363179c8d851b782ba086a415c7a3105546d6413834c91131e6c44451b38b4a0ff2462c5cd0f2b1e5446248698b3221a242bc79510ad204643288ef110d1fce3f988ff102146c6465860ca35f110c3cf87fea35b18348d5c86111fa232a8d4c77f0c81469e47f87f2a34b139c838486987a2109c23983f08f3f1e7c43451a38fe623fc3fd51a19e9616647ab519f91fa1fc2409c8130ffb23bc3fe519d8b4e17323e0c8e10f81466e0b08165005946660b1815f0059465e0ac8157005946560db8532a32703240725191905a244448043c387620f0a8c7c2e901fe0b0a692d18f1a4a0d2419e8b829a4b463c692833b1755463e1a38339068a2e3a8c6c417096e10628c5c0ff0cb20b0a8c4c20b042207ba8c3c1b3036e11828bfc20d042607ba8bec2390aea0aec128517ba2f645fc8be5185a03a40c41659006a2ff45fc81e51838dae06045e251818ed61d941378384a2f745ec16c82cb202545fe1678ffea2fb40548bdd02905a63ff28bcc06122ef019410d517586aa056c0cc43dd87920f728b9d17322ea00c479951759dca45ce01980371da9) (q (ReplayFast.packedGroup 6 0x4be49448cd093f34c242568d0119da301425589f90a72343422483e508f527e698484ad1a0230146708223258220ec90a884310721e041cd84ab13f246f488e847f18b6180491792fd0e0a240a27cc839034e1c0c10384f90a554d1e0ad8196a68b06dc0f753438f16155a9a0c4e50a654cde1379336a6134c2496ec22d25ba154299fc3c303ba4cf63f08842a6134c2499d8d128a5b240c296533ba5ba4ce63c5854ea61333846029309015a4ce46875309960e088496088430f864c2299cc78107364b744fc8f7719f2449c0e98fc126724b5462d5339a24e1804395848309ce44b299bc2b900594c060d29300a66b06c40d9802ca6030e5498052f9833e069c97c53338296061a194c32905854b7696e8cf8a6631f043f2532f914621ba996c8d90c7d4cae3b38332a65306c409581eca64f139c240532587e61252991c26505114c863b3876d0e914c7e3dd88d4a63b09dc144531b8d761de298cc62d09254c5e38b8383262b19743bc53138c5a0a3a988c79f0fd14c3e2fd8276a61b1c6c1c2530b834a0e340ee52c187364b02984c0e30192316a983c0c901c54c1638993038f161d22980c70506e54bfe3c092fd87861cdc097c8eb1079048e097812300594bee1f2843893f327e467c52f98a6a343297bc7950f6527e64fc822d25ba1542979c13303314ab60db92ac93f3343c58389f90f164bcc97ac4ab0a9d4bce4fc8c0519c21e1c1c492a51082237c41d92150e3e0e9c6688c5b0c524b5491788ff0c8209a42d385890c1a1734978c79511994bbe21d8492a5a71e1c96952eda42a1ef2975c3c125d34a140c352e7a3320cca4fdc0cd09291f163e280e293f3344c6028ce1075e2c1c62d8d0f06c627e42558cf9256633b24fcc3890c520324952883b242a0a44147884111be210c3e182230f020ec44fd89f925a64b6c32088b30c06181492585a700a233e43fd87fd25ba469c45b82490dfe1aa472b88b8a5cb1c7429b52e38342076a970c6af02aa141296fc15b06614a76313929ca5bb12f467652db81924b5a96cc04301814b5e1e1929f01c54b5631492d3a54a4b46945863e8fcf1f743f352cf8fc62432966c3e509d14b2e0d6852ca5930f9423e51bd887611248de8d0ca58f083410b8194a58b056c19952c3829a061a960c78107854afe1168556a57b06dc29a52bb88924ae6268852ea56f189c24952b58b7e105a959c3e525354ac60d38539255f1c0c29652ad889214d2955c22b026607aa954c449254f070438e8534a54b088c951c78707854a861f28482a53f1f0c421529d8196124a94dc2830502120a94cc8df0c814a2e42288e4a50b1f54421526b90da1ef292fc62d0521495e444884ea4ab220c945522d8e0614aa913c2170335200640087eaa44b00b40938196a43b016402d821aa4171e743f45207840e22f23e2c7c511c947c62c99284a3df100c28a51bd8e0623ba8d9c0cb01c946be0b386c323c6134c19a81070589463608386630589246e39a858f0e6d1d36021874c9233164c8f7491787aa49aa48ac23524bd06762cd819c92270f248f8491184664952487c033244d24162c791bc9207025c8d748ff876e495a47ec3b1245923de1e4921c91e317ac91248ef8a8e481a470c3cb236522d61ea920a878b0ec41e2428f876e0a3a136c23504d909ae11a826a888f0f3422348b38452464a1fcc3cb07f10ffe1e583fe863f0ed418f424984660922123c233048d0a461db829088870f34221431b876a0c6a155c23705550aa611b82a887830ec41e043bf87620efa1dec3b10779229e1e9918c908f00ec1ee44cd879e13321fdc3cb07f50ff61e583fc88030f2c20044c9879e1322265c3cf099514b62a3852c8927152c24947d9908e1f62422c847108920de4238836904b211c412480d908e20323ebc8470fad1f1642387c4840f22d410347e1916a1f8243ac8b510e920e645a88a68f8722d43e147d5916a1f52007c839001d1eee41c87ba8f5f20e43d74815907220523cec8b30f3922be45988ae90ff22cc43f47b991661ee246fc8e111bd21ce470887290132384404481b91ee206a447c8f7111d03e648280f891d7241448148a3920a228a417c905105d206648288189173244445c47a192221e82450c9111141222e488888a90db2444436482d922220b240fc911103d235e46b88ea915b235c456489d91ae22720d7c8ef035d22ae47788aa90f723bc43d486591de21923dac8ef0f69226647f889890f323fc43c47ed91fa1fb23c7c8fd0f1d220e47e88828ec7245c3b148c192361d8a45fc9130ec522f648c8762917724543b148b9921e1d8a358c8f10d61159e45e8566916f22ec2b347ef9172159a3f6c8b70acd1fae46085668fd322fc2b342078fda081a3f2c7eb040d1f663f782068f8f1fa410347a18fca081a0d7c7d9035d03e63e380f8801f1e84007479d8f3a003a3ccc799001d1e5e3cb800e8f271e4c007478f8f1e003a1b8c3b306e10dce1d983728a57151c29545018a921402281c5490a0514162a48504892b152c24a4441879a1102222c3cd088910fe1e6843e899f0f3c2674eeb87723baa934c23b24d148de2f59236a4330f5490c521b87aa486a910c663244148161ea9204a52f08b42a9520187664802906c3d524191e9e1e587a6a3ff0f448ff51db87a2476a8e8c59923a1473e1dc91ce87e3) (ReplayFast.packedGroup 6 0x164c47388ed101e21443fb83e2a5fb1e0438192fca90f1644a4352b580d24ad2a72c3550665538e68985caa9c31634a3954df898213b2a6ec057048d536e1548813180d536677882d51dc9535e1b18c06a9ab158c26746e98c3e15cc2f785ed0dd2520aa69c5b308291ede3e687b6a9a303c40e9852527f6133c44187b0a99f50c426454cd8da2146aa65c5f108bd53262fe8460a98f024405954c58bca18ec30454c38e5614eaa60c0910bca110aa38c5a528e152fe2d39384a97b16942e654bba34e1e4aa5cc321058552de3e8811c8a2f1b0c28b54b58ad615a424b84152967006c22f54b18822106402f8438a35b02442f291ad088552be13781bd06fd52b63c283c12957527c36e54a9a5821e8441d533f84464cfaa53c0f70ca2133aa52d42d1179528e0bc8076a9430034154549f908a23eaa2ad4552499527646b88d08fd70aa440a87eaa9371e1436e88fb293321141e254978f0a0f12a4acc0d1a3e0e3468c54938f46214aa48c561054d523e3c787c8a91b10842f0548b87520c0aa44c5750ada1782a10c03d2841521e1f191eb0c1152162a484cca90716542f0548186820d2c5ac547f802a0074043547d802a008c060542588de5092a3dc5e7120951e60488525088951c60299470a8ef18ec2e5547580ea47242e554738dae1732a38c48707f951be2d285caa8db4c7c8ea546b8b12169431d85cb25e21822a34c7ff0f724feaa33cd1d068635eaa32c57b04ed518e01a83e3243e01d23f4c85d0fd1518642a884907c5517e3cd885a900317ac40092368f8f20843e3545d8ae6187aa2dc30305fa0ee41dd945981fe0b1aa2bc14d274647640c24803a7d2200c47f5455919221441ed545380a601daa28c57b0d394fe60b493f8a89f00e41f192e927f5513616082bf0aea0074128544b811e02caa24c57304a1511e2fe80a904ed51163249317a62e1732a21c5eb088551065e2943ba87634e2a1fc57308bd50f62928c3ea8770cfc1a18d86a8731daca1bc20f0aa550d61cd8c3c921f03bc16a94110f9e243aa08c58b05aa5042a19c3ff0ac21332a18c88910b550be2c586d124b550b62a580cd040d50ae42b8792a8532afc1a08ac2a8231924a0854278b7e01a412854258be24812a11c599084e47faa10c087283f006c060541da67a076aa0dc18100ed50662d283f8a82f017c20b5415812e17ac2225413812202d2a08c6d10cf119d646b8674a81f317c1a18b5aa81b041c33182c6a81717c430f54098856501e02083f0a80b0a04181540388ee0fc2a00c71f0c3d4ffe6ca83431a454ff632c82c099a70e3466953fb811e02d2603c5e724952fde5fc8bf7071e301a9fcc6c706c14fde2d293f580a60ffa9f9c5a524994fc62d98416a7df194407b84cca7db1dac3ba86f8a7d732fc5b8833f19a94fa6314863ea76714649d953e7873223f29f2c3b30e0a22e29f1d3e319aa0e3c66553e387260e646a353e1871e0554357829506720c7447e93df903e20ea9eec78725af08a496b53db908a230298ac66126294f663828736a7af167c8ed53d58aa64f4e3b38514a7a3083425253cf8b864d5421a53cd8be6187a98cc0cd26314f2e0ae8194a793014401a8077243e0f729e3c1c10e3a14ca9e2c7890d161bd29e1c78d0de94f063c69296a77f08bc9a1529fa53e0f129dec1a50e0a0dc2929c3a724a54eee3c5861d074e1d229dcc6c106694ede3c68552a76b1abc0aa831ea76705343518502a763208441853af905e22fa9d6c2930cce0c029d5d199005a0abc19853a98686052c9d3c6a5063d4e960ea81d71e81145e0b38516a7471a8c36e53a1836207a29cfc4d10a1d34d60a5814d1a694e7611383990f020d141e0539b877206d410d5399836a0e128becb271b7e12b46d64329a2fa0ca29b1c15526c54e5e1b9939307854e561b99393905e20f288ed11d07c54b2e38592caa7230ce4588538f845248bc3c3921510760f12996c8b92659208e0aa86af040e208c18e538d824e04dc0165331a662038a9c5c4d10a254e263e98182a6ff4dfc0dd82bea70f166c34e538580a209229bfc1f326fe0b029c1c113043e076a9c0c7030e6d4d369a681daa6ff1984299537d807e021a9bdc15f06594de605f83a524a14dde19686bd05894dd625e8550a6e706c409581eaa6e30a54900536f852a0dc29b4c15526d14db607f82bea6d7059c28a53698a920ecc357829526cf0c7441288c0a6cb06d40f653638d5e0c729b0c451037e14d2912d2250336066409b9196a44b01e403f919724494d7e043935d803a050a9adc7d910ed4d660aa86af240d4d5e3f081daa6ab01b4072526ba4d603929a9c7650ed214d49a8c21309494d3e96781dca69b1f8441a534b80a2169c905534982ba47ba99dc3b3105a1e841b8814505260cc298bc7950fdd4c4624a84930b4a4c44222530b89a2478a984c1a906e14be605992e98f76214a971c26d00a24b763ce87fea513044497151bd90ca1e5a88ec5cd1a271e544254d0f817e49424fcd2dd13f134362558d01845a154267cd2e9078933b638d8271070933861dc931698b700fc90e802c980b1f4c41f83c493f34cec4fc4b0789564ce24fccd1319f22c1c6878c0519c2088c96088430fc220e498484ab095a34044fc80ad18b614e46868cd1889215442a782090eca14d262dc39b044646f40ee930b034e))) (q (ReplayFast.packedGroup 6 0x48f691e869ca2db1b4c8b65673847608f452393df143159c6b208a00a32346449ec566f828a0cd2b36c1a7040d4b3e3818539034e4b3ab35c20b0661224e4498842acd314e46c155ab87420ad4ad555cf82961a94ae754b1a96210bab33c8751085599600f8414acc704e41ad8198acc3088c1cb83c0acbf15d42bd8632a59f076c967924eacbb0d144fc565b8d3a45eab2cc4c1111e4ecaa55c34b273a19b4a555657906a0dc2b2ac4d30a25594e35193e4aca308448e9564f86ba1a4c9e1564d8a1e138421a47eb846e1faab25c3e509e5592626093b2ac8f010c0a15645836a0e84b21c2ad0705590611c823d065d58fe9de8395034a4d32b1ec5af0bc158ee2019620aadf18c4ab75639856a0e0ab1bd62f0b0958d61ae8683278558ce26b9194a3b347644be553f844e044c1cb953eac63134c0b2c5130a1e059420a562f87ae0f4c287562d847a0f5c3318584ac57177c37c55b1868256c2b14c2dd2105589e16a900aac4b1c2c0d6852aac47466c28a46e389a648fa36fc6e30ea21b7ab10c4d30a1d587e26991e2ac3b034c10d561b8e06069c39a9619a59e076ab0bc14d25d55856410831cac270d44b0754fba9f602d2b08c6a527c94ebe2a393aeac1f0ab48f6560d82ce0cd2b05c1550a0558263b487730de14ebe1da93aeac033ec4b00908cac0f0b1c17f560582260612b01c05f0945580616a900ea9bb5704a6e55ff841214caafec34b067e350aafdc4bd0a9d57e625e92beabef084419a55f58296562a3c9c6fb0f2557ce3518504abe3208418f55ef87ce1a6c2d055ed8e621cb488455eb8e4222e2af4c5ad0801579e0b38332a9bb16b4a6e55e584161452af1c20b0aad574608295d0abc3088caefc39b11f95776451883cabb7044c0c1437586ea0bfaaeccbaf1ae20d2c6d155d796160cf457d55d597520d246ca52eb844e4baaae9c2d51f35400e82d8fa505aa400aa6cd18d06694f7e0e0838691e7536478347d58f0a089c9ef4797829a052c6a040958cda1df4065854b044a1b7447c88f30faa21d410393e5117206140c3849301da02543818113022a01bc0d7c1af0f2d57461bb82c4ab9f1f4c41088f52b16061416a86dcab9b1df433686dcab971a940a59206ab9341c41679006ab8f044ca2b55c58e0622e2ae1d1eb245557063fa885d0f4d4b0e28c92c2ab4f004cad353dfa7524f7c1e055bf80663bdaadec4bb0aad56ee0c281fb03b11c1e3838444ab7303fc16155b7a386050aadac05128c556ce09c8302ab631a9437055af884a017ca6955ada43e23daad5c1b5070556a647a88dc8f3302443cc55a78036021aad2c05f0829568ea7183e28e9b08e43a64919879224623f5c3cf0fd51e6611b8798a23b163488e4801879a2002a2bc51928ad208e2a48822922716444895579845255e2ad0c08f2a4154f62c7953ca8ef1624a3b48038c52200a194c06506514b563c392d4a5b708a496d557f8b5e55fa948c58d252145de16a9176a9c3169ca70559f80720f8aa62c589298950b61db942ca60f08a4983557b82c655eaa72c15b29c94ef61ca93bca7771c4c9dd52c184464b029a2c22d26895676117921287bf0f241ef48f1846a23c2668c4b919a1566eacd959d145a0e344d7559d871e0e6c4c9559b9432294c1ca8994ab3306d41c355978b1a23daacac5e704d5564e2c983e2ab23113406784a2a6d71b0c9b5558f8b5e16c43bc54098b325022ac6c59923b5562e352831cab1313448ca558785b63c1aac2c0670825560e108820b03d556062fa8462aaff17b42ca8584aafb018c10d557b84960ccaabcc3bd242e23faabbd315058925f6113818492f725ec4be8584aaeb088c1148227157155ce4558886aae30a54171556f8c5e1612ab6c76f094955ae06584ad0c4e1252ab4c7690ede1d0aab3c7890de1559634986f6aac71924153556187ca36c2aafc2eb0585557632b84deaab7196434e488ba746222c47955598a4a150aaabc2ef0d39535629294d528f1555661d83e5185d554e00083e2aaa3042c275554f89ee30c28bbc0ef0c9245dca08554d87ca2f12aa5c6fb0f955526042819aaa8f467c3d255458f5e217aaa1c3210581500e2ce8045280555061618386aa7f061494283c08fd703dc32887ea9a27344c926553d8e5619caa9dc3c928f647ac1ef553986664db2a9bc023028554d642987bb289554ce07f8142aa63344c1f1551faa3e0f8aa97c58d07c54d6e9ad8492aa5b2314474552b874a07ba3ccc3cd2a4e03dc3cc552981fe0b12a93c525294d549632c80ff05e20b12a91c363249554860eb80b4aa3f214c3dd80b4aa3b4fec974922aaa3700f4043551980ae16b41fe479991121e62a8bc79710ca5302a8ac5e5110e2224432884f088a000c91555138bca149421f479b8f36213aa88c429280d543e2bd84dea96f52dc42945fd815217f423144fb8cb20b12247c7cd109e0f72246c4fd09f6123c2469206825f04bc399550d866a0d823e7c7cf0cf5542e1988333056209342c25313819a4c4aa84c3330581541e28e95059132212aa81c0f10c8e482aa80c7b50f5153fe3c38627045212b4a7ed4f7078953ee3da8796a75f1c2c9d79370a9f31e1c1df54f7a5322102a7ac12f0e6953ce46b88c6a4430f5c91054f18be2116aa77c05f082553b63c59296a9d71c740e08384a9d30e6c1ca8b92a9cf) (q (ReplayFast.packedGroup 6 0x5e6694f80e4af2f0a5c18e55f3829a1464af95795880610da942d2852e195e3e2e9978eaf271154254579184be1bdabc7c5d9241d5e363c48742af173ccc16a8f44aba7574c7f457898d6e1452bc3c3a127315e163c684bb0a9d5e0e2f88462af0316ec3bc577fab1e1782bb8d3e32ee15df691d81eaaef7189c3148c8aaef333ac57e9777895a339abbac2292e615576279955d09d55da605f822d026607acac1976924755dce11483c2aee335f41c58d5caedf18b498c975505215db694f80e2aed716cc2f056658af25992bb4c25b032d5d9e25693dcaecb0eb4bb1c61d0e955bce41f883b104220b4b79831caec31a643a5575f84a60cd2baec35525bd5d6e346975987561d2a9cbc68b2acd20163c38629100a0a3c0fb81fd272d20164029215105e20ec1b981f525455d5e98993192eab21d440552d1845e1e342ab41218f0e4b441df411b8242001408d574f8422085c0554d918b3a11c430f4d4b87a65d3a611cc231a960e546c84c4f871e313a194c10306515d061379740ae371804b8d4d578e26355a8abc22522ad595635d9654abeb0d0cafa56218d7658824fdc62d13f55bee01a9592ac671c54b1955ab8e2e56aa371c6bb0dc5579e36195e6a79f18ec9e7448d8a96123227cc54709f14d6e2a5935a8dd316543745247adf6491a924d6fb24915d4e34c8302aea304e4279574f8b6e16128f5d1eb07b554d6a9a83e2ae9b36146b1838d18815d2e2fa845aae931a641805747814a0dec08281c2ae8b0844299574391562132ba0c1bd2dc55cfe3c19456ae7b088cb975733ae665c32b9dc699075656cab97d72f2e195266b848787044e52644725739855a3baab9bc141009142ce2f285e721655cd609c8198893b16dc24e8632ae674a2cb825731a5465cbe9459708a887025ca21572da4fe532a02bc05724155cae2c9908c9fb701440298fdaae5316442c6908a9e23191c3248f10ae4f191c33d5715871a5c52b92c029047a3bac0e1572386822e22b90c58920fd5c7e7d6817720415c7602980511eb94296029805121495c6e2c89222ae331a5c2d054f78f0e53dc95257179b7e0d046965715834a4cfab89c3431a41355e1d18384981f069c0d28d56968b2d146075711844e0d2cb8646df8f0a1b7c1e24b4586962d12b52c7730b6e0594b52570f844e088c5a5570d8f0e0f12b85c34106962e1ab84c7870c7d5c1e46f863cae0b1e1c31e570382f23eeab80c68d0de95bfe3c3863d2dfb4a2c951550b86a25904a8545018d461402b7dc3d307a210d2b7cc3d307a210c2b7bc10709dd35be38281a51add586638181a70a7214aa6b7d6190e6d303e607833f16a5346e163830098a32e6c19f8d1a983731441c7839b18353146628838d1add5796af283029a8b2f7419f8d44ab7b08bcade56f58b36556ab1bc6e32c6d2c7656c8b1cad83084410b80ab232d1dde3bb85f704ee5b04050821aab17562cb79c1fb06e15bc61c98d488dbf527c36f56ef963a0e7457d409586921464351814d01294e260369388addb015c124553f827e07c2589c5192a7d2b6656c8adb072a2c4a8c8d19126015bae105855298570e441c98c2aa59f0e749675669acd23622b74c51927452b661c7839b15b15b9e336877d04520d1c9f3915ba93e4e8a8abc227043e2b6a87dd0fb0da243f287bd0f722b61b4c8ab56e58bda187ab71c39f07095b8630c8584ada75b4c5cf55e9abd2581eb038b1b06922b0ab03c345068e2b42af4c9f915f60d2c55e4c53868e0d0462955d78672319a9c8d3912bae2c6a9c8d391068e0d0457c5391a72227e2af2c39f2c0d1b6645c87210db150a6af285569623015caf44b0b962250a41a5834316152c4658d8ad1067e2c42b6fd6df07320e6c56b56df95ca0e5c58456dd8412155aaddc21f022656eab6dc5e523f158ee3b9963b2add5b6608084e8adaf005c01280c0adab101c035541f8022507ab69c34919a95b462f389129f93082c1994f239e463f2487b56cf875204a40f44b4596920d045a24b8197260d045c056cd870a0b12b65c3911aa15b261c88d46ad8f0e7c15694ae85631a1c15882fcad8b09bc05556c389f6463427756c1814a5a9ab5fc78507815af662296bb871e305a6b4c38d1ad15ae60a5831aad6f0e3c60a56b58b6e1062b59d19f297d5ac67d982d52021353e32c82c2999f333c66f8d4f0722309a7a0c03100663d02afecb8d06822ea29ffd5fd27fd428e029805121455abe6bc8dbf06962eda6a0c6a30d4a3502b56d57b27555aae91084ecaca71524b2956a9873a3662b53c5f704ed3f260bb8fc8abab575466f56a58b6e1042b49c5692d255a8e00f801b0022092c8cc806a9b2f365c61383951a9d5a863c2822728ad5a7e5a4839d17595a7608996909033206441e4d2b829a052c6955623ac5e588a60ec38b072e0e6460e569b8b4e428aa9fc14d2a7d5a661a5834716e159d632c9674ad2f0d1c69756958f0a1e1c6df5249a49216dc21a56938ad618cab48c223072e598499e81d8ad1f0e5c1cc8c50ad1b0e5c1c58c1a98bb2f7c1cd8c5c999f5a34601838d199d5a361cb838b18315a2e1cb839917e55a263bb876f0ed259f2b43c5f508bd5a1604d809904355a0e008801301a55a060828377057d59fe14a9362acfb16e4128567b810a598ab3cd3b309824f1ab3bc3d707a213a2b3ad62d09dd) (ReplayFast.packedGroup 6 0x4d5e2558e8126ae5ee62899401841615429abc4ab28493a062a3854909564d5c74093391be93a0625585490a8e4d5c6c984b11cca1d840fc8df11a02312c1cd8e810e565bfa740c54926ae151c73284ab0a9e1e346f984b11d8a3b3436a8e80a6af500425597b90806152c2a39357267237b29abc54b280212ac73284b12f72100c2a38551045e2f2c6808c491b1a1d840ff81f90736371cafd83e50f1a13cc6f58de902160d2cb5f96ff10861cac9ab57b98a96151cb1d855726ea1d9c3b48515042e129c6e3563b84161454a12c7670a9d50462a585470a92082c106926d1bc2101431884a6a80321f425594112802153c2a887670ed2082c1eb854b0a8e15246d88da914c2134c28a84a5081a4b92a08c4ab041a1542a00c5471b3d4b962258584a4af0704972520d8e2a1c642c24e8184ba3a02755c5932b3d3a4ea1883fa9cef164c92b4e178b621aec2c244b1896218ec72d8e650da2162ca66889d118e1742258ce650962385cc068e969c37152c2a398029c2f0a1472d84b11cca162cbff94cd1c363a4c44d88ab301e075cc0944b1896239942a38e171cee11dc2358e251d8a3aacbf18867111222b429e97fb03a63aec2718e3e9cef3b2c70bc4b11c2e3994a6688971136471c44188ab2ff63b0473d8e2b08da3abc2238e769cf7151c76784e30a7a074c7224e179cca151c23b846b299a225c44d91c7110622acbfd8e172fc63ab4753853d09c6074c71c4e179c2e387a258d8051cc612c4c048e65241a21f4a03841f00820f442a5854709561b44a66889711322154bdc88e92832138c70e8e37282239ec11e81070cc65004c0d97eca80355bc25084a7013e0344016520d87a221f473284ab1cb61b44a66889711065fecb1d84ed1c425ee402391ff284a6084906840708061014a0085850e2a480c29780fd014e00b2906d7ed241a14bc298876d0422144ab1dce651cb6533444b885528321b441e885c310fa12ac271963b2ffa3872b1dc3d1008a476c21b963b284a136426b84d12fda101cab797eb00595fb62a585491bca5f563c6854ea84b152c2a394250a9e1da43c693d11bd558ee2a585472802100c2688a90a803152c2a48a8f2f0a2a82258d8051cc612c41e8887d280e107ca00963aaf73215444194192ff63a6ab1dc87d0a96151c2a484ab09da5f545408dc71b9e58ecbdc8550afab152c2a484d709a229fc6e285512ade5ee2a00c87d280e107c73284ab09c66074bea982128025fec74d8ebb10f75064bf694cc89636014731887d1cca152c255981109c66074bea982128025fec7048ebb01b65334258887b113560862f785f10a5d60767628ebd299a5fc6bf897fab0236014731981107a221f425597fd8a96151c2a484ed2ffa607453f8dc51b9e153c20284d726a6607e2f88584b03b152c2a38403303713446e357fd8a8e1524bfe58118b8621f42a38549095610dc8ff97fd09d96016c029810b01b162cc0658059cca162cc0258198e22605e3c587469c2f111c13e8e1690c300e4bf1886107c5111e2a58547012e17ac2235807afd25f64a6157f9b00e3b12738c045018121f6bfc8e6510fa39c2c0ac78d2f41603e2a3853c90fb16742a58e630c7612bc43e9801915a6002bfecd9d09a2367abfcce710b323982a66c549299939c6bfe8e651d26605474a8e711c36165474b854b2ff2603c25857f981b65fe2738d7fd1cca3a4cc0a8e950b2a3a5c395858704f639c42f3860d11a622bca615815affa60467328e930a8e1524c088e971d221b4428d889b115614ec397981385063a12c08c54b0c7612bcc07c87d300f22b4a6157fd9cca601cbfe580daffe0f6c42588791d96152c31d84ae9233506442a8918b0170a1470a5809850a3892c03c587300b5ffc72d580390b2215443288490882000c1f157ff8a921b441ed95050a355f8e2a585472fc55ff673297ff2ffa600a73bc27b1ced600e2c388f71bfd5ff642788ad2ffa6006a618e5cafff5ff4300825f0b415ff6bfe8e60a4af0f8c92b97faaffb165473157cb807a5f2abfdc6470a8e152426457f984be3802ab9c5470a92191ca6195730991530e2a394c2afef027c01657f591125f72bf9c54902f21474bee97f19106225abf7d4312fb95fb644e885aafd7026404f84a4afd3152c2a385e5087d5f9e0bc851ca833152c2a49418afcb227428e57e381221102bf0c8112fb95f7e0e9853cafbb151c2a480f109955f6e22097d9a38e22a2bebc85527ed5f562a585470a92371c6e791ff0aa2100cbe9c20b0a215f4631d8da0af9f014c1fd54018a8e221c45594010a755f3642a884911ed5f2e04f80c0af9346fc049826d03521e3abe3c59d08e20fc2153c651054d5f1636b85d0af87179422257c1806201d2bdfc78d24c1181e396858f0c0d5dbe066976ea9930eec35c8778815302a4a6457b580d25ed29e8d3d10aa15ef61178550af771da425357b9841a129abdbd17904a150f60e9943caf6b16fc20a57b38d7e1452bd8cfa305aa4002bd7d31505814d360d2934d2601197e32f865b0ef15eb62ce83f0af57087c1108ac68ca719543298778a2b708a43c2915b07895ea63898386a4bf033492f57a78d6a1acc2c256e18c265b82bd2c627095a18fabccc2292f315e8e35185190dc10d661ac92c4af431adc378579f8d6e5e7620191ef042e129abcdd1df2981)))) (q (q (ReplayFast.packedGroup 6 0x4094368902883930724076811ea9430d94a50826c88af115c25258659eae074c7d8528f80764a3ac31d18d23d961860ae985f8d6e144a246c3b7091a27ea918d23102355836361960cb0bb344cacb5469a8d2301ac2dc2710e360e1aa39c5a728e561660c09452a8370144a0d44c580a60f3c42a878f098a4fdaa67d4cf27ed5f962df825323da0942b36d7e510b55516051849b08b952d6aa29452a87f52d424b83f10022004ca1f84149d27014c27b8e930995124e06582230762152cb8694ff108659b42495549845e056c1aa954886b31ae41ac44939082237c42188750f861e1c11497a50c4e032c2c4849301c61794057860d23565f0a3e3c14b0f8e57d2c2bc38d2549615619f972ea66706941ca81dca46b0cfc9994c13a46a1a725fbcbf7183a30ac60947718ee21dac3a3552181225482ab1c5950c3d091640782330c9203bc3f6878f048a558a977c84310ea12b431380cb25de032c256884310821f0c46f80e32f4a02b4300847eb0a70a548625851a62a0b1a358c79d0d61613e2b6861e8a1b12b4b9841f78a1a1062073d3ff17b1038607081f701cd61361da814b0fb1612e1078219032961261088382a67f1e040d38539267d611e0659766a4d7032c935956aa72b0e3495281a5272961163ab8370ac731c5cb1c584380a21634a314deb872637aac20c6b90df160fe51e8a39005925de4bb8973005960f6c1e965d178960f61a3834b16e530161138c04854f03dc1535693ad265b92c1dc5f108c160e65d08d1f0676335ac1bc5d50bb61612c1ac76d070560ce11d8288af0711ecbc18482b06315e42b885e0ae571634b95582f8ae6116a888d111224a121c88d582d8afe15c430f582b8ad2105ac14c5730ad61782c13c6b906616096157832ca3b31e140a691d92f45608e99a81e8a97702140cc4247a976091ac08c03703a202d2bffc3951a915fde2d385caafdb0ee41dd82e9057d5ee62f3860ca5d34ba41ee579d846a023c3c747b78f6e047202bc23300ad4be697c88f6ae8b13dc9fb57438c8e133ab4ec59d2815562e2368e709bd70cf414a87050cda37ac40b82e0a6631f2408c4ded845e065a6f5c81f105a562a31ec7330eb218f26f1c1b7045a07b26c9c0c926612a7635b850e951f1a3c340858489bb0bbc8f644b18b661042097c4b1095604bc26e875b8aa20824270969c825f04bc26ec54b153a151c2558d8d0962199c3ad81f90eaa5ef4680854f179631243c6878b1bd637a46c98dec825f12ac26e9823041208bc097969c89bb12ac2a884ab04125a742a484ab1a022a742a58c4709ba12c4547859709562a742a58d01185e10bc21c805f0b3615c42b7854f0eca30ec29a934f09052a3e2558d01153a152c2a48a8f0aa25d0c105822f025e311c9368c2e825f13442559339153a12c4333875b0a9607e43aa85491b16379c5e4839b2fda0d2c0978de2951f12ac2588a8f0caa195caff8550951f12ac54e854b0a925d0cba284d1151d5d1625585490a962a74ba183d70aa20824906858509a214d42278dc4ae871544104969d8a6650463b2854ea7131344ba2938a837706fc0dd534f807a5fda972c22b032937d6ba1853c9be71c74ac44df189a214c26f2c85507f135ae9a7873497a31cf4c0e4a9d953a334497a878b0a922f446b58dd11b02375425886670eb607e43aa854909565ef46808bbf187a364e1a5839b025f4e2409796be9ad72f4454e8cd125ea1e342a48dd297a32a746f292f4953b4bd42a384ab1ad62a745e884ab2f7a60425e8d7bd10fa2ed41a58d76953b151c2a48df31b6235ac2a485471be637c46c99389096212ac54e859f0b36165c741825b08712a762a4854715362a7497a8bd10ed212ac6e7937528224b949e84df3a5ea12c42a381ff0eaa12ac43e8d771be637d46cf53898962199c3af81f90eaa18ecbff4df58b36167c34d8ce91a025ef42418c33176a02b4b4e4df389564bd443e854714c21d9cb178bd10ed237cc9e8855108960834bce85849be74bd42a384ab10fa367a6b5d2f51ad6151c2a4878d1be535ae97a854709561e3443e8dba97a34bd43c5878d304a12acbdc97bd0a92151c6f98d931bea12c4333875f03f21d545e89811304e4e242e186db11f621149ce88fd1a0a0e6c1c78c4b2b5635aa9c4c5490a8e37d425881f9040612ac3448dcf1a0234141f28c4b273a10e40899389107d609e2a485471b615ee697a84b10cae1d9c25597b8b04b12c432b92f50eca14cc104982389561542c0fc27b29d560762cd861eb02748342c284530a6960462a385491b260d2c5e8580d889211e2c04c1c10e3a0e0ac02c90d108a0f0ac01c6b723dd5ffe1e297fda93e1b6abcec631081a129a408c8112fc53a061ea859b303d12c6255854f09623a046f2c4ab0ece50049c5487d8ed21d9cbce44b19d02152c2a484b125ea1e346f28cd11ba512c625584b11cca1d842a581ff03f21d542a4887d1b164ce4bde8d011bce2f24623834b1bc60e6c1e088431b4e3714b7f87e107ca1cac0ed9677821613ca43ed7fd1d0221f42a484ab19a259dc2a7855126a6082410684532406129c53f8585080a3672bfec4ab2ac31da42a741bb837600b222cc4d12c424e7c288876d0d7e08448cd858508b214da26dc4db0d7605929abc78d25e93a062a4854726ae3a046e7956109d1373e2a485471b9d) (q (ReplayFast.packedGroup 6 0xe6c80a4021a5d6627c97583d107ae008427484eb0d32259a010c48d07a60f540108519044e29c455b89ad0f020e6c558895707862a2c25e95fb25de1da42508a96804312340158021004e00641e983d5130e262c4ae878504460e6c4b7898312720f0c4bb84bd2bf64bbc3b484a112f14bae9e094ed312949c61cd933e8553194415452578422065a91bc5212a0a0f728a4c35f2975334e3c09798983b1e1c3204a6587364e0c99e939c94bf5074bb944f9876213e442192c094bb088c0d381da94ab1c0c3c0873494a34e4c9de4a4d8d720cba409d19f132d0aa607b83650552204c91b4a49836a0dfa51ec191010d281e3d891c728f127a66698c1c92cf1604015856f0032050c3cfd2672f7e1a7227ed3c10d390f1e1e38ff509fa1e7c81a83d720e60f5482f83d1208a259c7a989e92a4241f24f4c7b10f76471c42983e30ab651e483e4967878e09ec7fa479f87a2411401c827b1ea513f61e382791fe90f1e1e9905307ae41cc1ea905f07a2411427e858100560f1c11a80970bd61e7c3ff923706c60b148058365206a259c1fbc0f707ba21248e388830f1e110c1fb93ee92cf0f44822803905023d4a3cfc3d520be17ac04b83d720e61e7c51e844489fb13f47a983d520be27a4503800500763eb483e89671492221ca8a88652102505413f8ff4940f13f47a989e9140e41f44b383d520be0f7442491c711062924a0a800d1fea5f0c13f908094930f5c83983d520be259ca93974320160bc48414a0787ae0f4427544fd87a6414c1eb907307aa417c50384ab13d20b2427e806d0042006401c809114923eb407883dd10a6212c3e887bb0f2a0474059981102d2021c216848d20fe16349f9946f0f060d2c97582012f3129261ea905f13d200e41eb907307ba212442988830f7641f4a909527206a0bb48054a0787a20f4c1ea905f20a641a42438a07085e2974522c4a109461da450fc20d0aad281e12f84fc92cf0f541eb905f0a4a41ca27ec9e912ce13f41828eff006a0d441e99053204212341ee8053006a2124429884b233e1ebc3ca807706964fcc83f8257132e3f7a4dcc2ad065e0cb43b6984889fb26e44b38a0709fa160401583d507ae291412b905f20e63f7c810830720160b1c1b18a1e948b26e4503896709fa00842bb8a4184a2098a27ec33706ba0d6c538848d12de1a94113878502960f1441f87d311ea25f436e810b09f927a61e8904492cf0f4482289b913d2160401583d507ae417c8398967140e0b0c8058295143f287c51ec52520f9259e4dc83d320a63bfc52289e9147a12341a28a41068e095c4b3907e947b0f5c1e88a3d0cce13a251ed02107ae0f44aa88a3c948b00d477f4a41868a0ce41a3896f140e0d645384a3d866e0f4c1eb851706ae0d5452f8a71091a5a844b74a358b2223da50dd5ad00ed282e3b687650de9280e3c4970093731234b7c83d307a210d425e8a0313720cdc940815b0bbe282c1a08a8a94070f4c1e884350bbe5be425e802b0042009c00c89b912ee0d2c54549b987a60f4421a825d2041265e2d696ec92cf163492d448d891a29544b380270032265ca7680c0932f123452a878b2bf628d24b3d8a5091a295430e8a3c928f02b407144fd8cce49c2246c48d132e0f441ea8a3d017e11ec25e8a34891b12341108946891b1234c538a510efa624451e98ab13720edcc4c8a1b117e20bc9de829311820694c5483d507ae1f645328a45029a05544b38a0309fa2924297876d2eb913f64dc83b7314e2944c4c877d312228f4c558a1b118212340d298a90fb2299452288bd10720f4c29c852b09f213f48a44a1b8a8e152c5248cd114811236246821d147a4dd451a448d949a62441eb83d51436495c5248539034e629c528877d313226e41db98ab0a8e22f441c852b255e21d446098a90fb22994522814d091a259cc56c4ab2f7929960a28a64949b0f5c1ea8a1b24ae292429c81a73122629c528877d313226e41db98ab0a8e22f441c92af0ec620245268947120648bac48c3d507ae1c14c4858ab937218a452658a9937203244a358a7838a1e34930989eb14b0f441ea84811479628e2f280568fcf052c1da87e7270529961e983d70a21287e1ea83d7143e495c53258958b0215bc1e883d709d6625427458a18f064e8ac4fc02b07a200641eb84eb09d21a4c0a1589d834e6132c4dc7650a5d4cbe7a885251e9923be95b932f11dd62661e983d70d4a1a8c50185171489625e15682fcb12b04fc34e589382ba14429ecc39527b1624650d870324ae2922c47c211041607b2c46d3932401622e27d918d020a474a1bac3750605334e1cd8bf6983b2fdc60e8cd2b11362247da82d31f39622616882dd2025621e34886f6a50f0e949435683893e5a0ab62c1bd2d8950fe232943eaf635ec482645ed8bda17bc3bc5885ad0a58726cbc61b0c2a16126b6c3a903e1313e3b286649833365c6278c19073635b2627c38d189d51462b59450b107041c8f158778f1a4afac39d87330ee0cfc19d8cdeb0bf0584c2f58818142028c2ff587f8ee61da437c4457819e115ab94d72920961624824587da0fe1b4c841587b8ece144ac3ccbad07262e4ac3bcb7b06722ea26a9c39d1aa561d63b28384b0e7330c5c683451a4561c635c8334b0df3ec4168900eb0db0f4c204961f0b0961ae2c685a72b4561a62c883dab0cf) (ReplayFast.packedGroup 6 0x1e041c796f9123e24344229773078624ec11381311269247e11e82fb02160bf433396f9071e1e04382823b0e661804144813f127626a43028229015a03841c7878112764b6c09789a90c52032448f87050786210c41d87c3242a20b4b8080df134e0a4402893e5035a0dce1b8957106e55c0605680e12aa224ec4d48cd101925d9c4d056f9871e1e04382823b04464b040d28843107a1f8447581d92b321ccab76c4bb2f295bae11e82951ffd56b611e95acadaf0ce4c29565b8b0608f42b882c92cb5257e4af94fd07320e6c4c75505847a08e4a825341847a08e450083512ce20cb417d82fd0eda08449a056a190ca510ab17c03927f558ae500839b132157de11e823904760e041bf876d2bed58563c180e10c520edc11e823b156e0e041bf8aad0dfa067c2a395caabbf180414455998c0202b4144557184d22442aa8c5710afe08ec30f96d70511549e0a2832ca9eb0574bc452778d161bda538c69f27c9299646f87c10472189c8d9864100da29c2490c2391241276e1b68313062a481a4eac69f0669273e1148aa29397032cbcc49c987e6170c4e3c3e5085d270e4a28943071a24ea4dbc6272e5d26d6b82928b29f126ce11e823b2b3126c606594a8931b08a4b8644fd8b0615c427e495f93c227f41c789de804308a4010493d871e5dca47ec4bd2671038607088fd127a2634bb289c2927b23f44af83ab1279257e47e89b11366044c933895e936726dc4d883970446273c3c39527078220fc40d88fd137a26d44d982de937b08f411d83a71dd526ce4d888fd047a08e414a89b30f1626f43b696eb066926f649e88fd01c21e2c1418742927b23f4070874b0c3a270a47ec0e1139e26dc4ed94f5131a088c1cd89bd136223f4421883b10821f8441688df138e272c55b89b5075e4ef449e82d52079271e4db822311fa20f4475884310721f8441f88212a4e0e6c11c81a70a721c0ca8a924f14ca076c29589d512be0b54260835930c226cc9b189c8937b276c4db94f5131a0e6c11180e1139e08f4aa895df108621043f088df137a0c04085893d136a2adc4e5853914b924f64db839b04461e1c0d2927703b214e405689c3139660cc6688601138e5e9449e49bd93b653d44c6955101c2273c1cf89b52ae20bcc4e184f307ca26f2ab8c9b70446577c41d882d277a210c3f08787047a08e417f810b24ee14e44e189cb19a2271c2a5862727ca1a7c19789b3062a3f52aa8c0e1136e08f411c833705fe04e44af834b067e55c44ea5527936e08e41a283470672257c4ea8359136553d611689c326ea26f2070c9b701c2276ca7a839b071e2634a7e89b4a9eb273c070952713b6199c4db87872aa22634a7e83a9136a53d43828733121a2114a7c823d066e56b609f82faaae329344d9555181c2276c33389b72aa2272cab39514aaa3273c07095272aa2276aab3c90d108a4b02aa8cab7136a1c144db82230f0e0ec44e18cd10d26271c4ea854b0c4e55444d986a5068222e441d95deaaa326dc1d8823d047258344e486a3117220ecaf0848d066e3b8c4af552793b6199c4db8583047a15c411c89b10d3a0e643c693c1131a088c47e883b107a20b4475951513962adc4da8553277a0a5410598711365545629c8a54aa0b0d5c52648fd936e0e6411e823911fa4e7419b833912be3b8c4d954fd847a08ec1d28a4881c35454070873f0aa524861af85df04c50386a9389cf127a26344e189b729fa1e1cbb988430f861f8411e823b1dd626d40d28223124208e430e9833015a0764a82932112be53944d9956727ba0384aa8903aaacf12ac9df5551806608ec06280c71fda08f411885e704d61ffc3ce82a11ffd549e1d689c30c3a02fcc1954fd936e08f411d83891dd626d41c594fcaa2b08f411d82092f5226d4105821d0cce26dc4e78787047208bc116895f131a06941c69857107e210c40d87e12a0a076405689c30c3a0a241d589b1068a55c44d9960d065a0d5c4e48b1313a9541608994fd8d3226c2a7ac23b0c020a2405f89c2a76357d49d893bca9cf611418e4ab783822adaa54c7852f31529611681eaa75b0ae41c346dd8d4a052c3e9882111ea0614afa86dd02164eb2a2fc64929ce19e2a0ec0190d161db4bc79566a7e7189c5515393813e4b6299fc6b50b814cf63c094f5077d3ca61cc8c449e2709e41c34f119e223c4c3288f2880af16b402b52eb806a244a942c39519c549d67bb912703a63f0255bc23d04761c741c34ab1844608844a24a7f8052005c4f6983f14fe288454693e114112a9eaba83bc95471e1ca7e4a97844e4a144be4a8b8c8208fc538c5c304c5260e3148982935b1dbc3a349a58bbe55924c5c6b92c9d261e3c6962a930708fc148497b8762069ca5449798d720cca4b7c7a10fb607624b3c0351435257638086ff0fdd255e35283410db924e613d93988f3f1db43a34793871a0f0a1e8c54b07a116063c980768afb089cb8645778b16517c470456f850a07c2286c39f055a0bea1d0c3a126c912361a595e087af0824c3a43d5872a49d21e9c1ab24590f4631694a4878f02fc6b64019878e0f4c1eb80192c5e1444015c7672dd5009eb0a8830803300641eb83d109d604e427485810ade1e7a010c6270a1900669758021091a15f42bb856f0b0225ec01583d100320f5c4d284e909d6627c0a18aa30d320bdc17c834b154e))) (q (ReplayFast.packedGroup 6 0x5bb453447df81c20edc3b0862912a62604064814b040d03ce41f882103ea054c19b80e1047a08ec0fd819f06fe03cc3ae86291452254c4c0838f0556284c18f828d1fd90aae11e82392c1a54141a88a9f155e27dc28c96e681e708f411d819f06fe07fc0fe883b242a07d43c0815304ba096c07083b705220a3c45c85ab0fbe247c35786a7055603ca3f9c9ff2a0a28aa079c23d1dea3ffc9c287f301e50aae1c7895f06a227fa079c36b01e60aaa48fc83b242a07f4070828f047a08ec0cf837f129e289454f891f07251f7e41d921503fa0384147823d0476067c1bf8a710fbe250a538c23d0472583441d921503fa038414883b70f0207fc45c823b033e0dfc4f98a1314520c541c78ffe93e720ec90a81fd01c20a3c11e823b033e0dfc1c984ad123e2874b768a22923f0e3c1b58f0f21aa036c31d8f67050a435a3efc38f06d63ffa1c9c84111be210c3e180e104765c24acc930683eb08f411d81f5033e0dfc50c81a5035a2654523891f268907d60a981f514961dfc0708629128a032418783b7047a08e41c98a012c1a54141aa8a43149e25942a486a3029a481a1c9c15303ea292c3bf80e10c522514064830f04ba096c1db839313c20d6c1ae8965149e052c35295cb07a2152451f8a432dda28c21c9c15303ea03844a280c9047a08ec1c98995073a5bac50c8ab70702291c3b285470a721f9c9308964872753f450c83932dd507d64a28ab1044a26544b294fd06aa0d6c1af8a19140227846f58a4e82a703841db823d04721f7c6b7945702a6251452589e114860324314877f22f6596c2a48a4d14021abc0aa81f5061e481c5588fc4861f1bf438187052ce507d63bf80e10c5208f411d819f06fe286438281a526d2265419d891f255625920a9d4571ade1f7c070823d047208ec3c0895f02a624fc4f989f704525dcc2a48629108620ec90a81f5033e0c3c1bf832f14e2277a0fac0e1127e03241db823d047258aca93820682a71f7ca2b895f1ade08f411c917b2cb6199c5268e7d03ea566c3c080e1076e25044918a13141e032411497730c52210c41d883d040e48544758153245e23fc488934129fa27fa488c82d0c521c141b893e504d21ccc302891083eb1f7c11c823d2cb629348bd866728ae257c3c08d6f003e009411d81f5033e0f0c1bf883d11d6566c4ff8705034a1ccc4c88601051202fc53f54579ade1f7c07083b7047a08e411d8a5313fa2acc4ac8aa52cb603241148549149a285c19c81552e1a20fc4218821040e59fc0cf837f145935be3ef823d047208ecb068d6f1cfa515c0cf837f2df227f450b8a2d07165b5ab7cc23d04761f7c11c960d1ade39f4a2b819f06fe07d4070878112be0f0c41d9215061e596cacd894113fe284c917836b035a4314508834509a261844b0559b86724052187d215047a08ec0cf837f01c20edc49f89dd13ee277c91786290e0a0dac45c88ff061e431273ece7d12be393a73ec547047a27f450b8aad22f60ce427e8ab72b3639f2a2bcd6f047a08e4b0687df01c20edc11d945713fa2acc4ac8a170c521e1c11483392e1a210c41d95ad2df222e41c586fd070228b2a2bcd6f047a08e4b0687df01c20edc4af945704464b04421883b107a4854475962b22f6596c33386b72a2a5be44a08a1101924e2c0a28206adf303841db823d047208ec19c90c5212242c4189828b040d58ae07083b7047a24fc4ee89f7019218a4103829106260c3486254578fbe35bc4af8781047a08e4b0680e128ae45ec49f89dd13ee263cbb9862929fa20ecad693e513bd257e1cc895ea8af35bc11e82392c1a1f7c07083b709fa263c49d89912aa2032411483391086081c8628313212135be3ef823d14a627848bd965b0d6e35bc7e2c4fd132935be11e82392c1a28044f0839d1ade05744b2833b202935be1ce823d22f64e2c2898a4709ca14e480a90d3059a3f123efc0e1076e08f411d82fb05fa1f7c6b78a53128a292c50c80c90c521dfc55b838106fe57dca7e8a4709ca1db437e819f042228044ca854715624d642898a429adf1f7c11e82fd05f6038411d9457027e566c55b838106fe57dc272876d0dfa067c10896f90c521e1c34981392aea144c6b79567073658ac07083b71276268c064822926b15be64d4839b1565585641d80e1076e18a43c388b92b5a1abc4a755ad9076485442183b7019208a447f95718632081aab3c5490a8e2a6aa2bc23d05f604fc11e82fb0272515aaa8c7812ee64b0449d5341942e4d04ab38990a8af1f7c11e82fd0cce0bec08595750d2635bc3c083c3107a23ac80a9551268257dca2b8962aaa30cfc1a08984a8af08f411c960d2bee2894515834b28ad4d064c889ff2a2a2adc5084d6f81c22acc4ac8a2d13122ad406495f72c2a285a3efc23d05f6042c07083b7047208ec3ef8a53156625643148787019208a46b7977310861f84ad689af034a076405682890c025cc4b7f812f0b86081c53a8263028a021419689890296285a6b7c3631add1f7e1b1823d05f61f7c6b7c13f2b35247e05f8a388fbf247c525877f01c218a44a280c90e0a08f417e866705f6042c1db823b2b5a2654aa88ab1034a1a4c09c8a4f12ca35bc3008289015a35ac0ec85390fbe291c3e0934101c604bcae54d6f8efe1c143998d6f121214e446f8a472f4a334451f491f847a0bf433382fb0216) (q (ReplayFast.packedGroup 6 0x381e0978e069d6f04bc75b4eb5825e3ad2735c12f1cd539fe0978e7e9ce704bc7394e57825e395a759c12f1d713a960978ea49d6304bc7584e99825e3a62743c12f1d6530ae1da95ca962715d4b3a4a718a72586a51cc33d2b9d28961a58b1293871e04a5549478aea58c2400c2351001208e1da882292430e2c61541b183625b3a48fc0d12da923e635996348fab0cfc3ea47df8f0a56c21c9d21511fd07d611487bd0f82485442088ff0ea60f12079c1f529da03ca1b4c08512410d9e4a3828883eb08f411d80f31dd623e44c981f506ce26541c5891f131d0d9e07088f91276032411d80f313520d9c1448995015a2c1c9ee436781c223e44d48629127607d42e18601132a08a4b7f41f591f224ec0fa80f301c226a4314899504520e4c95141f5847a08ec0798eeb11f2264c0fa898f071626520fac23d047603cc77588f9132624ec4ca89a903ea26441b3825b0fbd0d9e3c380e10c5208a411c8263066e0d6c9c7836906ce29c247cc8f912a608f411d80f31dd6250c0d289c3128a2ac4c2b88430fc2289451c810b03b202b4144861d129528e611e974901e5289647c823d047603cc77589c3127e27fc7d08a0f8052005c933814293ff044c9338934923f09743ef48f981c223e44ff8221019203cc11e823b1dd60edc11c891f2c1a28e45078a29153e06942a48a250f4220ec7434a25847a08e4b068a9f029a499c4c04a0f847a038411080c901e608ec77583b70c521e1c951883b141e48549178a250f4206947878a26944b0384314823d047258341db8145066a1a7c45c8a25047a0db47ff4a25847a08ec0798eeb144a05347e24a39847a08e448f960d0776038447c89ff04420324079878b04763bac1db801f004a148c2a381a72e4a28e431487872546210c41d8207028a0cd434f88b90e1628940a68963143a08bcade961c94730384064823d047228e4743d773077a1e1419b8a4d155d28e611e82392c1a2a7c2a380e1076e210c1038145029a0cb41aa8980923f038447c89ff0442032411e823b01e63bac1db82391d0e247c2a381a71ece28a45098aaf0e161e141a086a52ee6210cb798207052a052c1898a389ecf08847b34fc5a4ce258a7b3c0e10c524a8c07983938f164bd41c9491f9d0e23e44ff8221123e4a8c50780e1044227fc951883b0f0e18a4079878b076e3d9c5558a110d4a22e437e87490c3a2a027b3c9ff01c218a40798f0f9cfa1804787491f81c20884079878b047a08ec7758a2914262abc55481a50f0a0d0435287112ee61d1c41f88430cce23d43e186db0b864ce42a984ab045e22cc036891e9e1f2c1c9694e879d0e180407088f913fe03cc3c58f0f0c524bd49694f0f81e618745424e8781e61d2c34580f29cfb1e2c9044a0f81c218a4097839291f3088407080c901e61e2c11e823b1dd627cc5258a0f050a1d2c3a493210cce1bf43888a470a8e23e45008e7d0d16293a73eca470a8e038431483b70f06572c4afd26712c923e611e82392c1a257ca82832f29ca290c47c8a4f066e259428c98a0941f03cc11d8a0f051127fe4ff838d1cf907d6079823d03e927fe11e823b01e63bac7438f0f13fe07d61a881f49e1f08f411d80f31dd62864787896302960cfc51480e10442032411e823b01e63bac1db86292e1a20ec1c9812f095a1e845108a23034e33445134f0fa4ce03ca743ce8714320e5c4ef4e87871a0e444f04e7d847a08ec0798eeb14320e444f08a0f2ec12a967718964947342444fb835b1301283e30e8a3892bf03cc07083b7047a08e4103814512bd27ce50c81a51329257e99083348fbf03cc11e81f48557139c23d41f58d320bf20a9c3e5301903ce070823d0476054c19b825b04ba03cc5298ab312b218a43c38229078a0e4c09784ad14ea2a64b7681f5145a0e041bf95f70dfa067cb0a8a1683eb03cc0a9825b04ba2acc4ac8a5301c218a43c3833704520f141c984ad153229d4b768aa5151a3344556812f01920edc0d6870b26b2283c1aa8a1681e7054c0fa80f3044608a4113893b126a53f41aa835b06be250c4a0893f1bd62552079c1f50f02054c19b823d04760f1407986fd0eb21c0c3828381144e28a44a18393095a28846688a2281e707d43c08153066e0f1441d825d04b603841db85830ae203cc1aa835b06be257c34e82ab1cfa1f7c49f89f312a939f60708239047618a455789f70cda42e414690a08fbf20ec3c080e1076e1f7c55789f713e71a943368e8711711f7e41d878101c20edc1c9812f117256b435286af13e62a82155c83d11d620ec3c080e11cfa284c50a89dd0c520e4c33687330c764502079c1f50f02054c19b83c51076097412d80e101e61f7c73e82ab0c52283e07080c9066e0f1442183b707263c3c09784ad06ae081c4b08a05141a05140a69803141d0aae4c082ab14253c3e07080c91076210c1db823d04720e4c09784ad1172081c34f8145066a28545028a0d0d465bb45074e7d81c208f411c8953128218a4b0695f72a0a253c4a1965312a91f7e0fa878102a60cdc1e280f3107e210c12e825b01c21f7c5388935029650b44a68e7d06ba255436e89490a325bb44a74e7d90861f840fa895f127e5bac4a18ab729fa254449d8d6f8a724e0a538c3c5107603841db891f072604bcad688b8923f038406483c510860edc4c0814b040e50b42a48a93153e) (ReplayFast.packedGroup 6 0x2fc23f84bd12910c5e0798389047a08e41df939d066e0ce449a8ee312810a86070857f0c5210f4150894d12860c5c4ac877f0631192e28c86a30692573218cc1a501c203342a580f3071208f411c8ab1128a0f0c421883b285a48549f2814505221a7c18c833512810c5e48e81c501c218a40798389047a08c438f83ab1562251449f8a0f29ee1e1c96a83c313fe1624421883b10ea485498c89fb262617ac2d291f9053a3e72150c0e1019215fc31480f3071208e4150871f07560c5ca7b87872eea4f74bb985c30b1202c4421883b0f864854459922f052201b402897b90b4e098c46588d3119a467c3d684ff8f2a092418285cd27f201da18bc2a10052007c0128017307e23f451842a38226257a150c57f087a071407983af054228645298a3f13e6152c3bf8705044203840648629076e0a8c4b2835b14ca2a9441987e50ec60c5c9de42a38a9603840648629076e0a8c5008c2b0296293c3f2835d14c90a8e2a580e101920edc11e82392c1a0d445218a65029a1f92150c0f3038a0ebc2bf838901c203243148231047253dc3c3977527ba5dcc2e18589015e02c4421883b0f86485441688b3245e0a4403680510bce169c131835d06a20d6c27f864b1256288c50693bd05420a8c905464b81c20324314878701e60e24bb9883b242a0a4442187c311660144917887527ba02c40579775044208c42a5929d2ad60f3432581a503424b74603464b81c2032407983892ee620ec90a829110860edc10396e712c62a9c4b044ff844203840648231145a2a6449891f9156a285c4c481a50a961c24615443d8afe03cc1c4843d09fe08844de8a5315322a343c3977314ea16a625e92ee89ff03cc1d38958887b03cc21e84ff073e24fa27fc43d0e3e0714079839f2dc227c221ec57f0efe2adc1b180e10c5203cc1c483b7156210f44a68951128a152c06681a70e0614e497e83c311de1814421883b107221d490a88b9245a27ec98985a90c9510f63bf8ab701e60e2421e8539148e2a44540977325de12f4530443d81c203243bf8ab706c618a407983890052007c01280172dd6249451f8a47061e60fc2a581a711de10f427f956b0d624e0c4b2959914611ac63bf80e10c5203cc1c483b70fb61f8490a88a11172242c917922d0b52246c325c64b100113fe0d380e1019203cc1c483b7046221bc43b88730fba228c475880d0fb21d8c94481dd245a493c14880550b560c64058864b09fe1ac2b75c0e101921dfc31480f3071208c4bba93dd2ee6180c05780b1108620ec3f087c310ea485494488b3245e0a44028924b0ffe1e741e5956b12555b5e55b89bd15592a9ead693e4925f0eb4079457fadae2a4c5538ab313520384316854b125e15fc5548ab714521c140d28a4b24bf254c4d4822101c218b42a580f307120edc11e82390f025544421883b285a22e40a2869f2b5a0cd4509457f92a626a411080e1019203cc1c483b70ae215fc0d3870314961e04aa8897b1076051445c869f2b5a542c509492f93ee2acc4a989a904420384316854b125e03cc1c483b7075e292c55b87812aa22aa496d8843107620f43818539015e02c43f0883910ea485447588b90e6a1cdc944891b256227ec92f85ab0c8a628a553ca932dae26a407983a7075628a44fb8a4b034a499c4a989a90442038431680f3071226041a28aa72af2210c43a942d13f65b9e0a6814b0ba15b86070862d0a96263c11089fd01e60e241db83af13c20d8c55b8781258227d4421883b107a1c0c29c92fd107221d490a88b911d61cd42c792b113f64c4c2d4864510015b5e54296ad14d15b563148aa2ad9f02b40f556c1a32e0652abec0672af95ab61169374ac87070438e839f2c855a8e26b84e8939f0d1c4e7569da66a07aa931c22b24c607a2b3ac2c522f559ce81e82d51ffd596e068802ca68f08040c3435386a64d1ab29c0bb016e466ab28c4d12ca24e2ab1ac1a7245a5774af046bb8a1e4dac35d82c2ac630004005811c8fd31fa41fe45798af216d42d9962b80d600b2ae0c55304164e2aa51c0e501c6014c018809100ee540405a45d1ab82265a2e7c5d10ab2173a6cbc033294516de2db9780803300646cb561d80325b82b0dc019306d2a3e00c8a8ea69f00649a756158032604a906c0192419116600c84589c2f006470b41bb803206eaafbc01930454cd600c9334ab9f0064bc755cb80325e9a973c01925cd473600c91ccab7b0064b60550b8032542a99bc019266d56c600c96a2ab370064b56556f803255baabfc0192afd4eae00c93aa82470064091538d80324e3262dc01918b5489600c92248e9b00643a646ef80321bba0cec0190339483e00c920ea33300648cc51978032465a8cdc019233500b600c802c8b0b00642c25599845e4dd2a73c83f10762084a73558b834a0a5416f8817103e539e41694e6aa4f5e2c7ad5515803247742fd8a8ea95703cc4de83ad1325515ea3d949d2a792a9611e8239154a2802a1fc28301e54eb61d28142a68300e41ee4b138ada2c4a97ac229078924f63c0893ca5a70e6ca8a4c1d8c523072904c0692fc9136e2ba84daa1af1c443a150d5829e5e5a512c7851449251e35d8946a17306e49d641f78b7607da850c09f2b153f160af98249ecf11acb4e43a387465ce222bc62f08ad3c3e20d943e9d7303fcbf64e3b825e38ea746c12f1d19))))) (q (q (q (ReplayFast.packedGroup 6 0x8f411d86af117259fc37e83871455258e50a82c906c2249c515894d956e53f455581a71355249e11e896a8fd30da433580e1087a0324150848501e60e241db823d0472583414095050fd22abc5508a4f0c521524114878729f24e3c41f88431076206c4938207033e0dac0d2836f135622e434f8335041607ac08582de924f08e411e960d2a0a2a840a2814d065a0d544c247e9860a03cc1c480e12a0a1fcc5578a4f156e53f44de94f9271e2aac4d58ab50a5b210c29c81a70e0620e429643698cd608f411c833706d229347718985068a293a1b4c36906760d1450043698cd61fa4493836914620ce4502492792ca0ce44b047e9942a0ce452746cd8d6e1bd2335c66b066e0d1c19e8349154919ae070843d11420a84079894d04b6097414182810cd61fa43148783124e26cc4b1916f138656a436649638b8e17144b1429f80a20a7a4d9cf3113663cba4e1cf9701b61902493c0e1019224944e183cb0792249c7ad904d20b6036c20d9070938752a4798863b1e5d1b363c186cd0db6171c2e289631e6226ce31d80e1019200a400f8025002e52a47928a31096e60fa4b1c9b300a2258a4d9c2391fcd258e11e82310476404c7ad908f1ff60a7e018808f0bce0a7ca5f82970532482a14fc7f5234e1e7414f87ee8d9b1b3484647e9a10629a4b768a9f0a322604337c4bb2f7919ae079894d05020a0c12e825b087a0a84337866b0cda121411882390476258c781908b1fc63fe47ab805101b6179c8d6906d20c6125c82b83cb0b5a1fa24b1c4850da23d4c8408fdf1fea3bfc8d685a70bce014406d905f20d2125c829894f87961fa24a6c94d0cde19b44508949087a0a8424280f3047a08e414182811faa3ff48138f47235a406c4a788cb237e467c6038295132e406424b901d01b63bcc12f98672041253ea3d9022929b2284814494984763faa21ec23d047210f44a48955129a2504b06832f1dc6253c34f89350a320d244b189f0929b25344a88953129225543c180e10c5203cc1c4833d0d4a4ebc4a180f3071253f44de89451276256433689a18e0614e499e494d9292255421e8ab7129a250a4b1c0f3075a25144e18958929b08f411c894d126a258c1a489412c1a253c28c9020929b08f411c8ee312820cf44b54949887a54144a0894d156e250c4b183691291258e14a88a101e608f449a833b13e2433414183ad2196256439590c8929b10f44a8894d0a8e54144a088a101e60e2407083b7047a08ec50586f71366097c4a1829526e206b4418883510424bcc49a833b02965ae478690af218e0a2c0bf8206929b54144a0843d1142253412f896313e2282c4d049f192760b240148017126a050c0898f9e934308f411d9233070e250c4b5c2951ff9258ea828941067225124a6c43d11421bda21ec95301e60e2419b825d128a53e4141883f108620ec41e88210fc223ac21e89552a0a0d7c4a08935129a250c55b89bd074a25444ac893b12bf069c6b7494d926a052c41d882d107e208445080f307120a549b8967f29ce25444a781a5127624c6bd087652b1110f64a28787066e038431488a101e60e2421e835512821a94498894f129a25641d38943275e254486b87672ca125360798deb0cda250c55b83a512a24b4c49d493181c20edc2a4967f1172250c55b89bd12a21c0c4ac443d8d8e251416480f3047a08e449a83612c1a253c3518519144a270c21e893a925f1464b0b49298f1a57e2450c2c90ae2160c450869d054224a4495c4bb2671054e25b815292530b242b8858311421a7415093390972295a477c22b255604cc92b47dd854212dc3ee48a185425e14bdf878d2a0a0b24150854f09722284014801f004a005c5048339307d22863c682a101e600a400f8571004a005c2a792970972050c1f8868b075e13ac55b84c1133a2a34540983f10df14e4b1a47dda56603ca3edc78d143e129218cc221259d0a863ed82c906320a842558583005215c400b8a69150a3404afd97d507ca56643c5869d028613ca3edc31913ee0c640798a9314960ea41d5839f13522acc5148705034a497a2bfc69f2cde282218cc2a1095615fc4a6894b12920c6447e895886330384314877f047a08ec68095fb26ea24ec3b2820906320e1c4a1457f81c218a409784ab095a29ec52c88fd15321dfc51f80f307125dcc41d88fd153215fcbea8a948aff08f411c823b2bf64dd43b387650412082c19a8387141a58445114317a82a471c8d842a1862e15fc15080f307121f6c4d089950f0e08a4bb9899d0b5226623edc7db10de2a342bf886f004a03cc1d28317054200a400f8017307e1dfc07080c90c5203cc1c483b704625dd49ee97730c0a180c421883b144229ec49487c310ea485441687050a9622cc94e922f052222e4018805101221f72437c22d26ea5da43ed80f307520e9418b857f05420384064862901e60e241188a751462296450e89e512d6249c3bf977527ba5dcc2a58705068a1814301883b271e55e4bcc882d27ca099c01880510fbb02d41b997c90f611f6e15080f30fb60eb44d047db81c20c5c064857f054218a40798389125e26543c3977527ba5dcc30080ad1086266443a929d08762674358c4bd08fd0c5e150857f01e624ec4a68317087b0eb44ac4317928a1dfc070862901e60ea449f83171086210443a88df26325c2421d86011296) (q (ReplayFast.packedGroup 6 0x11fc25b89e483b71c2c14f405581e60eac529401f83f603cc1c480e1047a007c48e893f12a61dfc4a283a9073e24ecaa88943044620fc421883b107a1c140d288210fc220b4475939506e2099c13481ff0c0a252c02a92412e2a076c333810b006e0bfca25835d06b60d443d88955126a250412293a880ab0a8429c805483ff0a849ec8539129601566688950803f007c0fd82a1090a03cc1c4820307520e7c02a8a4b135228a411481ff19a22aa20ffc781078620f4475884310721c1429c927125624bfc48d91f7235610f202ac0f3054207ec00f8203073e0ea4242838901c201544c98a19254a210c41d8839242a334491782a3144d01563bf80e10c5203cc15081fb03fe007c101839f075203242428389076e08f411c8705061e08c411492a3108620ec422921511fe01544d38547035a081c45c8671028a1a7c19a899080ab038431480f3071208a4951883b242a23fc42288430e0a1dfc06481a500aa5f54bde8aab12fe0d2c1538e7f2ace096c12e96ed14c10a9e07083b7047a08e410388b90ce2051434f8335142101560d280f307124a8c41e88eb107620b442188390e0a1dfc0708629076e151c29c897b256222e448d8055079a0dca118c77f01c203240798389076e08f41188239124a26544f98a470442151c29c83690fc220e4103933307aa4ac491680eb015e02c421e886b102a003c02a8151054e3f4a21ed443298246421b4c7050efe038431483b7101620d445e88ff277a1a7c18a8a0106a259c2187c1ff003e03cc150844905060a0423f420381c2032424280f3071227dc4f086290efe08a495188431076211441c9215245e23fc10183a513be1c1414f8cd113e90a7e07083b7047a08e42a381ad1172081c338869f028a0cd44ee42038e3e03cc1d7898f06c62adc48192b113e9007e0ff81fb01c2032407983890052007c012801713da2a141d4839f0c521dfc4ce983f1442088495281a5108620ec422921511fe395c38280e1076e08f411c93e5040e19c42bf41ff854212ec52b84b9054107ee21e81ff040626a411087e9142607ec1b4866b11420a8424280f3071208f4525828305020ef441f8843103620e414f894912d628a455b89bd15522acc151c90325610a7e4d482c901e60e2411e80290476005c12e835f1302050c0a581132c023e6c2e788c3237e0b94b5895272b16301a101c7e903fe284c0fd8369087a2284079838914960e941d68229077a28a455993e110762a7c41693710a5a2aa20ffc7e9059203cc11e81ff04061e1c3bf8a0114a60a541d68995141e0a8c7ce420383fe03cc07082830c5207ec3f48369087a22841508029003e009400b829f140260fc14a836301e60c3c1d6878913e6265486b8221148e1c2c101430f852a0d8c16480f3075e294c382936914860c3c101819f035a291c2248df08407038406480f307120edc1b88831106a20cc41b8821101223fc33882030ebe0c72338d57111810c3e112976912c90a7e0ff836301e6038414082830c5207ec3f48369087a032445082c905420e241db822929f24e3cabc8843107620f441688eb053e0c3c1d787dd1246285c3828a09124e28442a381ad040e4f9402a83730ce224423eec0f303fe0d8c16488a1087a0da43f481fb01c20a0c1c494f9107620b414f830f075e18a4114828105424dc43f989270fba2982493d2ad08921db43b2847f09562a8c2e186f08fe703cc1c4937106c60b241d7801f004a2a0453f852d924e0974498430f81e60e241d6878913224dc486b89a6853f0da4079838929f220ec416836305061fa445082c9038a0ebc3c4829f14121f74502429f834a03cc1c48295053e0dc20ffc0f301c20a0c31481fb06d219ac21e88a1071207fc1d394ab0f121fcc50c878729f20c3c86b8a26861f20ec07083b70a8e069cad688b9053f1bf43a141ff81c218a40fd87e906d210f406488a101e60e241db823d047607fc5298a17145a08a43c394f929fa5b5c421883b135e151c0d395ad040e22e40a586fd13120e1c1af9791246507fe0fd82c901e607fc1d78a21125228720ffc1fb0fd20da421e82a1090a08f411d8ab729fa0c3c14f819f070e1bf43b781ff148e069c4ca41ff83fe1dfc070862901e60e241db94f9107622e4357852d150224b625c97d48a5b1dfc0d389a30a5a12acbcf89988a5b03849c78629019203cc1c492db2eea5e640189468861f03cc1c480e1140228444c894f90a5a4e3a14fc0e129fa2adc3bf862903f60da421e80c9114203cc1c483b7053e0c3c52389950a8e088429c93590fce290c4a68964853f038431480f3071253e414f875f2b590a7e079838929f220fc41080e10c5255e4121883b10864e3c3bf80c90462258c1018547025e0c744d3892d25b65dd4a7b97990c0a0a7a4b1c2290efe038431480c9076e081c45c814b02aa1c0c54d897f129b1adc1af93c283f71fa41b4866b087a03cc1c480e1076e2abc50a862903f625345158ab71556151c52789bd0f0e53e455a883b2b5a57124a6c1fb0fd219ac50a8aaf06d210f4150829501c203240798389149e08a4a7c882310762a84416937106e22aac37e92bb151107ee070866b155e18a43f48a1506d20a84079838903f607fc0cf8963149e1e1ca7c883f107620844d58aa1129a28ac14a831d0d3e4d2453649b38f624fea4d5c0e1076e) (ReplayFast.packedGroup 6 0x4b762ce9406a5771a2cbc652b389c60652956c2ef2ab54aae236958ca513102c016525fa0d205e47d45255a32e00b48e1819680af0f2c02b52458b3e0fc2918d60d2f6a4daa916c2a716a9487e03593349a5f34bc5dc8b8506822e7a697d467067e0d2c69752199742361caf98d80a4172eec5cf8b4b24e22ed2900d44113be5c2c5d049df93be50ea8fbcd39066137c669c92de9adf37c46b751b19a720cd28d6c4d50a2142e61f284ee9f2f3e5c85c51ab8b265c6c847519d8b2e1cecbbf4e7f870e1c5c73f5191813e12a28c3c34118c145be3b987690de9458e38b871b2c3543e6c4191ec9c2f17fc70b50f1825a00b286cc717070d432e3b690caa19b572c3784f6b9f7a43d47b590f1116e43e2865c5ff1a71432638e93dea18f1ad412850c18c2e184469c50af8ca64e1a84bc113259d416e6be8cd50cda35ea7e9d86323c53f06abe84169f2f1db41bc83349eef34e43bc4f31a0523ff416a8f9e9e5f4e340ca4f1f8f12532278dd01d2032121c80d40e183e60382789c10900593c362f787170b093b9e98d86bf0b093b867d6962721052be657d8abd067e2be2556caad1b313b4e20485c08fab2ccc5638b190faa2c3a73fc71b0b0937c69228ed302f63b826b7d2451db135ae7b686d11ee1277e4ef83431a3d34fe2db84149a731b0435e858498cf48345c5c1bb0a692d1e3528b8a8bf317e43bc4b0d8dce1bb43bc4abfa62a463a554cd1d067a35ea553caa903022a9a55bc0a101a52ace5598ab722821b5489b4ab78da61b5c89d4ab598ce0cfc5b447cf956a3dda08fc7cf023d2ad689391171f8222dc89146f3ab961bca559d0eb21ce1b448714ab18b82483a557c3cb079a4432556cd2706862eb2555c2d913f12aa6773817b1e352a9e0bb8fc2954b3c54b8190e2954350e498a832b0bda161254fc213041a07b254dc76d0eca1bca511ca231f512a66159802c952b169c84b4a938d120c0a548c59d08e2501a15ec2bd0b092a3615a82fc95131634ad14a858b1a538cacf4a8188e6476a53fc0510b4e51d253dc2db207929d663c8b5d0696324a536d335043529a607f802c94cb069c3818d6a94c30164b014a599eb216247ab4a539ff2418c7ab907713ee4212527d01913e64084aa7901e949713ec160815f1439291e907874294872c345938341162d28fe270851094630d044fc4a2d837614ca515c0ab005928a613885fe944f48342974a2385b641c2073d3ff2bfa039a510cd8f067e34fa50ec979066616c42f04a198e621cbc8b1400d89ee14940064a17a4aa1332006d1c711065f0c00684ca942b466c2884a13913a146a0b2c6b702c9284654789548147029c05191e6941f35cc2568d78941b0ddc1bd828894134c541614a078c8e2002502c5f908c528068a890d921824494154914c93ff41bc8358731206127f6906853493ef00dca6848b781e2074c01b89250f92047a35dd18d254e48822b3c58f0bca0f342928647116e159c43288890d751ede01b87b7298d27d60dd8451015527ce7a3902303a63e7a298c4510a6127c60de89ed837200b24e1c04303120634b4289c30182077c90e49e5814e11824f0d63b0aa1277e19f834b1a7124a61dd815b04350d661af878d045e1ae40ad835912521be24eecf1f01b644b24ead6731f41270e00f96850086048c06049bd8ece154a4d7c22f135705740cb49a9842648648c3862f094d269e083866329711f7601a87dc9347540405949998b1646724cad3b902be137a4c9c223068a576a4c8c35f0331263e1a8959a88bf117c22e85f90a65262610d93352b6d260635b86f892c7108c28a495992b2258c4bfc18112d705e47cf49639de605ec7724959ae3e3bfa4aad5cb0de9254e80583071fbd25460ef95b6929b162ca968678929703b40e3811e8a0718ec8fa44c389861a9c2814949a3f60f6a4a2c6d109ee374a4a1c25d086d0f862c983e0891f03bc247494180a65e7249fc3cd2db524ee008935c926b2afc19c8ac2926300fc0429532925309640cd4927a44213a21f0c2d507c124968e3888329a9248e2c9830728bd247601d94b7108d24460c080352456487ca2949038b66106246ac4f70fd250c49f748a1807e050a435cf13075d20cea878462906301dcaa58118902b1634a2a47f3807648c2247c03b091e047a3f4c4f70f4d1f7606d92f88ebf0a1423d46bbaf860034ba146918046137a187c30f187119c63e888d48cd7013c2c0457f84ae0cca296d83d1b0e2e841a48cd6848b014c12244dd8d1649ca21ec3b90f161c4c2db4369817e07c2187d6b7183d0a9ea748b47071e2d22151c2f509b90a86357960a853f184430b95ca84d31a44341858484cf369c6d685191761091627b817901e2147444b8855110650ca118c5eb140e5482101c6490b1e1cb42f3867b11ce46fc40794a083ff033c068938c83f7164c395879b2455076e16382c305ce53aa070c6bb02c2144202ac6292dfd007e0fd80f3003e01544ac83ab127d015600f82a101e6076c1d4839f0756015451689af1566069411480e1019203cc1c483b7047a08e43148787254a210c41d8a8d242a20b447f922f19a22ab42a392010e16081c4ed88b9028a275450b41db83f6007c07080c9054203cc1c489fd075a0e9c4f0898f13be08a44fb86290f0e4a94421883b108a27b490a861d11fe0a040ed89f50892))) (q (ReplayFast.packedGroup 6 0x85cb9b93488ceb19d446854c9ada65a64a6489f8a32302648c84adbadbe5bbc56d53efaece4fbac38cb2706962b125a2cb4518122d241a18c28ada75b4c6bd58638bce521ac30c2172691617e09581df2afa00b2c2bc0351de561567de84e8b0a72ef44fd8b5e95335d0454c838085675d041c082b3070a00b4108821300d5172e92c85cab0a351f4b23584f8d0a1a542c25849817602dc9735845ad0a0302c20c14109e560fe56c8b34a09b4004167904cb07b3c1c1678ef0b06f09c4b715715ae2a0302c19c2710b09516617e9459060504a6094874cae2b027c13985feac57112c252522d815656f4b1547dd8b221f72153c2a7245a2eb41c68b9c9837306cb8a4fbd89a2141cb7b4f179e2e05e47de582597862b1c2568bbcafdb5ed4bf651cd808e4732c11c5b30951545611d95148433083c10c819aa44f083491358138b663f02c08c1372b795e7e7ea979f1ff9603631d85ceb00734e419957edabce1044ac285bb06655f969868584af93082498657a9a81a13b2aa5cd39065d2476077891c8bf717dc2fd91dc942751d4163467d909e1b4450946778cfa157433b50f1aa96046a7bac14121e135ae6b58f74af4f49ec21a57a18d7613a2bcfd01911aa407abcbc10507095e56a3a82c4af230b0c0f9985eaf1f28240f980ff09d95e2eab784a0af136144163856d2dc95e067ac81d11f655df67a181d11f315bc6b788d889acf0e2c1cc8d66ae2b5c546a883951b315d9ebb38d7d073a307abbacda51ae20e6c61657719ace36241c68c44aecf0e641cb8c38aecb432413c9808a7c74f8cbb88cee8ba313dc2e85137a27244dc31d9124aebb358c6c2838f1bb95d2625689caae0b0eacb825743963212b46bf57398bda558ab99d56915615c966c08ba10a32361ab8fc14d0f8d5c6e839865120154f766e58dc50a322ef26b4cc23183635a49168519188d35a61cd8d689f8f18a43138be89e533ca466b8bfd073633ea7c0c61327b92756c4489d49e533ca46c4839d18413ca61cb8f289e733f1c7c081d51e715c5660d8c289f8f075c0e88fc6891f3d247ff8fa12056123c81b4f778e7a1ce47bb570b880a112c2c2558984225622b82c61d2ec1483690685328ed71dd43b586f0a1971dcc865528d8ad24a32b2fc2c52cbe55daa3ac10328e95c0e7cc81d51fc15c063c69840adff1ae437855d3aba63fea247c1d3091d5be62f685f8adef17d422d56f383a6519ab75c5f508c15b9e5e18dd10a32376aad1d1572b4517e6345981c8beb17d42fc56e1a8a26072b6dc2d3200d59761a5965cadaf1cecb5156cb8c525ccab5cc10111415ade07f96f68eef128c250820d042e1ddaad1c11314e152661dd86b90bd951762b4945c8ddb1bb4ad14fcb9b7e2ee4a4c8d7a9eef0eec7bb4f89a24e3e240e88fcaa7bb18649ee56a986f65196a3282c6a5bf00e496f56a38eda1d9437855adab5a3102b37d66f288d5a5e0549809288d59ce25396718ee61dbc332956eacdf60242fe44d789ae289ab1dc39b1a8d58d6b518018a7bb1e249ee56278476041ca06826f0059346668c838d1819585eab784a6ac231db43b785c0ac1716742359406925f1e1449756038ece4a5aafecd3925cd57e68cc832cabef53fc61d55db9bbe361c1cd8c42ab9b31046ee839b1b0957162bd984eab6f2b1c5998519165956b66ee8d8510de375aad4d0011f460b4481555a38dce17b4547559b855a0e02ac4c20b03d1140e2c48502925f0d2c497420385a6080a3e3c2230f8d557e1139588aa3b03ccafb494b806e252a4abc78512ad47661a591d8a8cf00e4a8e4b138af62c4a38bc71728cd4f6633093d88a631964aaf41bf837e14c294ec4ad25392a462148a9083ef019c0fb558b810601f497cc01f0059297e1108a5e89f314e427c47e7843e1f9a249c4ad0925091e119824692f700d497c43d1876e0f423e3c54712f515961da87c6898b159426255898c526152abcc2352f91476628c91d8a69b0e549a6557184565df299bc23d266d4eaeb2093aaaacf32845f3839518d90af60dc82bcaaa35034aa7d4eb2441550605080a523cd288e511901caa5b33946d28da3185a2ebc6cf9097843e425aa87c2d3201954161989641233153f66a383951af947de8fb8239065953a65cf8113183d538eb548c28a9ab31a4643839517c54b9eb2092e6a9a30e9c8c684eaa9930d145dc54b79b862eec1a58d7c95532aa419c9696a9570d1c19e8d1e97230d2c1a08b90a9434fac19c834517090af607982bd070951d6082821aa8cf0ad41c0545f9b0e19b46c45455804606f4aa04125824a065aa20cce51b4635546d28deb1a5150ee159837ea50b1df433686da9aa75b2c4fc42bd84e20af41c14cc9a50a3322490c9211aa550ce8cd8512a8630e346ae53ff814a09da9fccd4918420e546c453ef97f633541cd8ceea7c3302c1cd8d1c9dcf3b9c3bc53dfab964e5a7f9d00720ce41747f982a920614f76ae590cd0e721de29ecc3790581029e053845ca75f088c1e253718ede1d229b4c129027600b267cc14d19f14d763c283be9c2f1db470b4135826a049401651eb8b2247ac30445b9a87216e29acc58b14fd4d2610880ab23314cce1c281b914120e0298dc3bb233200b410d810506694c560ae859d23fe0652542ca851e8d4b7e01d8f32a35b1afc2e0416182c246b2769c6bf1da5) (q (ReplayFast.packedGroup 6 0x4e1a1fbc25d07ed1bb637693868ed708b48bf918927364f8a1fbc3f729b2096c13e82830ed610e468093ef061e27a417598b093d31dac680825b08720fdca6c830f27de09f414184f305d262c2187c30f28625434b1d476b87ee53644f4878d27821dac3498d13314212f49f74d13877224823b5c9e907ee5364141827d06ba1e3437886b92c125a8c3b593c1266624824f4c3f729b209f4141828513d2538ca9f82eb05ee344c23384bd312a62c41874d13850a096c4f4828304fa53641fb94e305d654fc300981d239e0cdc60d8c190f060d6c68954e3a70e571491c84bd27c527a61fb94d904b609f414182850c0227a4a9f94e29a7757343c18d3b2d1e152c3138df70c7e31ec6108b191742360c68f88e501920884c4e568f9afe0e6c61d4d3b9b1232845e3955f1a75344e25582a72ace344c9f4550d86c60e5418754fd9af237041cd8c34a9c712ac19b975109e60ba4c588c1b18320a9c3c18d130c7e18a47e584bb061e32541ca8c6a9f97189c3148c231f8e0e6c6554d1391c6239443a88450afa344ca7e830e9a2712ec21a8c23163a0fccab549e987ee53644f484bd27de08b4c6e49e9a9b257141fb8283050a094c4f44bf7ad1e538a4f4c4f31e524a5c11681332312628c3b3950c891f13dc6db43f784ba0a14141825b04a6610c12e83f70f1a12ac12d82830c02123c34986e704a60d5c1af8e4d2df212f45fb98b8891f0fdc3638283050a094c7a4902b2e5640e47eb903d10961e544cc43f784ba536412d827d05060a143008d130c3627a424784bd0972119c9c3928d2ab6251c32b84111e923fb40478aaf1fda40ac7a48fff205e40cc8168235007217ac1fb49e9897a12ac19b84e913d25d4481c9035207a1b447e549e9897a12e44f4949399ce2bf466a802119d527a612989e903e60c14a494d13a9b20a0c14295c51a264e1c247c2eb05ee0b242474d1385060a1481c82531e923f5c81596350b4e344cb9557a7a07258d681a86d12079524e7a490391fae40ac77a94bf29265caa664c4bb2f4d2e76c3c838b07322e725fbc6c701e639345fb85a30dda0064b1a84e913d2134c9104bf7a07240acc2e8ef4929b169c4a649e985a640e47eb85a731a524866648bf713d22482c6ed3e326f24fba664c9e919922fdac6dd18b31b307cc27558d7b0da49eac6ac40d26d55bbe1bf82112ddd22f631488bc8c6718cc3bc565b819e596a90fd21f027a07c2c69d039205640f477a86d130b9536612e828301e6184c30c93df29b1634666b8c2107223522a6cd4d92671633e5128d9c982b0e2c60a58bf84b662fa8d6d56f23595366309861d0c32096c14180f329b21a64342873d04ba499c1b083bb1eee16dcab78435097d5eceab784bea9b30a0cbd992670f164994274879f06c21d1c105871304a653624d6c76913595ece141861d0f16499427984e90e8e532c105812d0e221c3426f926d2f66103425f58cdaa9e4632c65cd71072e30b2b59d6b3109163266d08d71185a4b5464458c796622c6496a8aecb18b1da42e0479f8ece1e7a154c2a92069630e0e88fb09bef55d4b974d419a82350c3578df6ae5b5cb4a7851ad881a46b2c60c5b92c39629e62b8ceb15fa629c66a41218c520482b6dd6db206162fe12e84388c6716e431958439dea62ac7eb9039308640aac5ec0ab23354cf61c7933c9f97324c6df86291f9562ee5d58bdd07362d4a515c407093e125c51558a78452629ac5ccb7118ae33ac66a955f197d532e079861924ff483c3a346618cc24e6248fc0f30c32247a558d1990669247e3a3876f156106ee388927f23a614bc8cc81bb123e532a7cac1d11f295b761c0837f0eca5b72c5bcb291b8212b46d758b59b8e375c2568b2eb1671e0c40158b187020dfc3b298af8412154ac55cf4901b640c2449c8932be550c6a188d7c96772b6459d58a982ba144c773c7671dcd629e314972e9dcf1db43b98ee6b14b463c16181570329628e0f892512a51543ea8790369b270edc6c942a9a0e63fd482f82a920155caeb95959ea5d31b447ab45b78d0a1ce42db961ca16f6294ad483dd10a61eec9748f49313242da974d8a52b520f7442987bb31460b4497481d5201942de9fd80b5012242da7f8d3fb016a02447f858959e724b7c1ee88530f766254c51cfa731463ccac52d2df2b514ba616895a91e8a4ba47f458a3aa423ebac50c6e72df1627e27781f313a95b6eb6d9070a5d34ba49fd550faa1e4222169d03521060b4c80547758eda1dcc3ba8ee693cb17c44f253a5a06a4e9483e5899a06e3e840e98f48b12b07440ea8f54b12340c483882dd1f51566e38d959ab11327e45ba834b19b1620e62a8c8506922d6a931c13324bb49749314a1b806a014450d56df8c8e25322e5c0510b4e172a605cc0b068230da670cce130665b7a3a2d20f0e895f966948d710682368ab9bd19700d55bde69c92c4addf52bc1bf82130af1570eae1860aa4bb02ec05b919724b92aa655496eea957361ca558cd6addf27e465f834119a95b7e67097e4ada703fcabb4d158686345257cc377065924d649a8af8abdb0ee49e396f6a967104420985732965528604f8478a43f46240f7917f243d4fae00e80d328e94e4e9f594a1173e0cec68e40d1894a5e2c0688416952b169454a510b88d24e4a883d5ed22161cbc88356999afa2eec19f8d30a693) (ReplayFast.packedGroup 6 0xfdc2ce801f0c263dfa068c3f705a616741f88015280e47fc13e82830c02247c1dc8f672dca187ca2e95c501a208bc98a81952476612c9638fc102b612a4c52845881a30fdc2ce828305a647fc1f88015123e0ee4ae2945d0c3e5b947b3801104fa18041b08253082e12ac068960d26d60b1420a935126190346255801f01a2116416294eb2a59105e48f83f70b3a0a0c16991ff07e200541dc861f0bde3d9c008827d082e4ae4a964b1b97ee27e220bd5c528ba187cb728601066e105cc53989113aa12fc16284a904264c321dcc78b0e8e499493383b90eda082c4dbd75f06c1247e1a883f70b3a0a0c16991ff07e2005418083b91ece187c13e96e528ba571448f8011136e4c341098b1b09562784252841496371804bba98c895c72b8c59e8af525aa2c6a78ecbdb16a20e6c5d4491f86a20c0400a81db2d550ee600f878b0e8e49d499c871124f213b425f98d524410b4e1fb83e507720fdc48f8f6704fa0a1400f83e92b7a3c74169825b171a63da78ec355077111668e789d51242628a169c28504fa0ee400f83f7123e3d9c1f495bd045e57142ce861f08b20a0c300825b31ee629427198b12f7a608449084ab09760b4cc51950f31425554b3480cb004208a46e88dd71bba13e462043b9923e57141fb859d0c3e5b947b3845904fa0a0c30083371ef61e34a4c990b07722484160825304ba3c744ea98a29e3b1e3437886b728ba167430f8f670c02138c49d97d505a6608420c84ab206e3c74c5095552cd200846eb85252b593dee1fb859d123e187c22c827d05060d841298f7b23c63f1cb0685512f9246327bdc27d08b20d84142801f07ee247c7b3828304a60fa4c30825b1ef6153c3b383352a66643a7bdc01f1ece0fa4c30859d0c3e180420d84bb263624847bd84ed231a2754c7782d29ef71804a9998fb05a53c768869119219e235484c42d385a6628a22cc35b07ee0f9422c4bc99ef6036c78e445988b212ac1fb891f04fa0a0c2ce861f17924c3468dc2090aa12f261ae8351123e097422c84ab04b610dc1fb8f6704fa0a0c142801f066e2f245c697a906012f366ee84ad1b992f262ce95c50c3e17bca2e96e509563d9c16486010a9e15443bd821d0412083429a84a50832007416384df0602042c5e49825179a20fc1e18d19ae8636125e6c7d31a6a63ec0c24bc996760aa25c4cc19054e306c8ab8b892e1a346441f8ba5904257d25c4cd1f184236249d88d4888b30d6c22c49b7802a011c68d445987ee0f941ae83511712096c48f825d2dda0fdc00f828504fa3d9c5c683e90b3a187c2f7828304a6116454c840b056511661f4859d0c020cdc22c89b6971b0fa42718b8d0ece50ccba78512971b153c2a9841b2fa526de99990310836058222cc01f18320a9c60d8fcb22ae37dc31f89b71846238c0658875092a0fcc22c8d3a97130fdc2ce891f0c3e571413e8283322253acacd91cf2442463c2764823904655d41108b4890472e345c48ba3174a208c5c14b8d971a2f344118bd297135c34b97883f0c4e20845c493631791208e0658822b2230a0cc88830106a25ea2c88c35106ba6442b34d669184155566e695550a72371a59ccb3515be14e459749b7963a2b644db8b38b2230fdc271859d123e187cc10812d05d20fa4ae28f6704fa0a0c00f8601066e6444c8a99033225645625d99139a7663eaa1bd4370bd964467b382c905514cce18095c506a20b1a48fc78b05060fdc3a393390eda109c20d8253123d3dfe12e93de877317bc1dc91cf26660eec19285ec93bb27747bf590f8d7613b2c86c4a5094618c420b590b89761f6ac84ca61010d641e54f80c0b20b449489486d1225951d61179474b207596c590d56f094926d65758b21164a2c5c31689b4b2032b7461a84ad185d63fe260886eb1fb07cc27658fbab6e5b9cb92802127b94c6e98691cf0412084c0de832500d64c6a445c5190d4605344458504b1f3463427655e38a1e144493fc7672bc543c60bc90f0a4eb1e2c93f4f3d9e7a49d2c7bc22f03293f1e20d936a985331347e38df7185163d66c38ddb0042372ac79c377075d63c60f281e1243928f601f8a3cb1df27e4679851916e563b62d38814b1d71b444cc58e9864a0de43bc58e7acb6129a69dcd3b2bb563961dc82beb1c727e457f8c5919ae2dcc67b86d1044a5b2a5efcbdf1805638681881d71e9d16de39e85b6b1bf5a3c49058dd981a30845a68c412abe2f9a5efcbdf17f22d0caaf8bf49ad313a4b6c84de96770a9c60c8c1b1ad214642568b3ab1af0e34637585fab624c6a726c1e330bd344e6898e4cb1a745fc8c4806a8eef511c3bb4f3d83aa075c79e58c78e721cf4bbf56d9adb213cab9bd737005943c6878807689a7059c26991e2b1731424269463f8f0618fa797c22f1e5d628e6788cf715fe008466b58a1b18e2b7a9bcc22d26f162763c690cca7ff08b40f7925127fd625625e84389993332421c49958aea48844ca5879806a00ec772585db1ae509ac21c2c927c53a06ae2945d0b363a04b7284a8aea302dcb95c0bb0059048e05b80bb02455be639c873d0d0e6302094d4390251048e11581232d815a3e02196472a6603f41bf46edab8a5174376563b999633541c68bfaaa1b4ad48f1942689a749b42698018a36351448d88360a9c710e424f8434a9b354942745431a9d652bc23049e9a472)))) (q (q (ReplayFast.packedGroup 6 0x18748e198bf2c965b642a78d0126ea1d9c3b288a10412082c21c838504ae24841998fbaa3b3108428a4d3991ae19da10ccd390431470e25e8080a2c329eca99917aa23329ecadc917aa21b6184c014f0d9e1a4e62884c34b2e25441658580e7095a28845e74ab5956a321287dc40731cd43de108821731793cde77481d703aa3cda867cf4f2062407483581d716894266096814107ca1134b2d8f752b16101cad884329fe702fca9f4fbb96fa40527c4c0132a6d3dfe09e812b00593dee161979705813cf679e8f889dd33eec87281d31ed1362e07f95b90cc20afa6b5c22d2a393166c3083308e9b05ec0c08ee8810303440404219b0c2542a040c74d010204fc10c474d8606020606880808adf50e43a64081843202046c582190ade343430084168adf3164ae2856f1ad654a414282192312580c1984d8b98b257142b7917b2a5235ae10c827d27321d9494b445988b227e22b7c56f0431338667d8cd7071e333253dcce11ad629ec7d04d6b85b20b5c7da4ce1a02a40a416e8f9e8103007c14281330456497493793a1010201ec01647758ece1dd262cd4ed04312fde80e907105b240c25e4d0f7179243ea5efd4eb13ca494a5e4c6d50dae458258ecd390b0a55bc2eb824d080a1702571cf0d07092b6612b927d04a126d60ad891f9a72542a215cad918350866068842b123e007c10c827d050a26d40418255171a13ca4dac91f163a0344215830304320a144da827d003e098c12584f31ece643c8f190f907d24634571802c963b247c2ee940b04320344215830304ae2c7459ec32f00560cb258ed5e7321d0866068842b0606086448f8b7d163a63f44da4b1d81a20c0cae2945d0bba558c2f785f313bb0af48e7892120290af616182bd058126d6068917b04fa27e4c5889dc8aff10d421c84bb083110ae0688219123e5714a2e8601003e15fc036808300fa26d417e80ff1eea10ac13e828504aa2b8c16395e7171a13a49108b1d206a290459e4b1d8772306c1538c1922ae2c725c6c4291ece153cc30932a963b13a42609221163a2cf62a794b108aa4d4a58ec4ab09763f2c31f88dd11c6239444787c3108a4ecc8d997111b152b8e8c094eb0aa6153c10684bb29e25b12215c07d010651742ee842d08561094a058c6709d2278491049b58afe034410c891f1262228407e827d04be0dfc4da4a41897663ea2bfc0d10432247c2bf8b1d1482180459e876715c6154421c820b008e54cc1984b3d8c02153c571c4ab09763ca45598ae2948324ec068945d14812c7610c857f01a2247cae286012ac617bc2f98b3d04ae2c743b38333065e084407d96cc963b579c58e854e967b0344ae286012b722df4c58892121c643ac8bd98e2963b12ec2968f2931f64082493d861065915fe0688219123e180400f82fd124e1dec3b3857f04c609f4142823f163a0ab4abd8b3d0aa210e4104820d1ece02ac7ba4b3d895612ec59e8c1b15c763d45714b3d95660ee460c82a71f96200c31f88e5108a5c44a6a4b1d81a2086448f95c50c02007ca2c9427230253ac21b8435307612ac25d8b8d163a4804c7d90e2963b480469d4b15a212440c36891048aff249c3b380d1123e5714a2e801f0bba558ca0585f3162a55ec2bf84270aa23dd4104820d050a02aa2bfd57b05fa2c742a8820b0afd2c762ee801f08424dac0a084e918ce488258ac765003e516498682090aa2095c213842130820aca572c2572bcd249e06882fd01fe247cae2945b28ba007c2a9854f0412083425d892704c609f4142969302822b94550832b131e0f9c055843530aa3322572d45904a24c346c8927c924f5714a2e801f0bba558cb9c957f084e502c67085ef0a6a5e24361892695b30a9c1a593f893bb248455949b5a2f6248455989f884335524042822f123e57140688199244e086491991c32cf60b0c9308765070624840429227043206648e195c50586066c00f917b13f22acc2ee9563281617cc1429810923f247c06882fd060603fc30c86130f1649943a3820b0eda542c93c491fa4ce184c30c80d1050a247c3c5801f136a45ec93292750e8e082c2ba87110e2649b4a9496aa936b1e2c300801f13f2499499c92750e8e082c10784ab0bae1db43b78713156635ac4da96d30662105a4dac4ed231a0cc45ef81d103ae3efa48fc01f16fa34e493292750416093419945378bae09341314459b1060d2c5ab44338866509c1314301a06a58a47d642a98812143a068c3f701a20aa42388d0085530344141828507ee167416993c105510b4e8ff81f0855303441418285003e0fdc0f8822d05060a14023813f026645fc0f78d01252e0d8412d82530366106c3b3985e81a30fdc06884712faa0aa416980d10c3a0fdc238846b04fa0a0c300830087732c7456c8b15071a2b92180c5510a9e082410687650ed20e1425284ed060224848c689d529250c06180835128190aa61fb80d108e2011cbde85510a9e082c3b382a906c254ccbaf42a987ee034423882d308d60a142a8820b09c6153c3b385130ed208342528765041214dc13e8283070a5ef4085861d0c020b241748ff322fa0c3c12d8337320262dc15483b91792277429c86d11aee36c48ec8bb4877358d44da40d187ee0b4c2ce83f1002a47fc14180d10f1a0ee430f95c529320d7416189d519c9105e5b98cc119ae3164aaf8cf68773) (q (ReplayFast.packedGroup 6 0xfa4270953f01ba10dc1f9823121ee509428942318cce180411884d30aa2083425298fa8463306c60c82a70f06222c6ea94351b010376270801f0b3a3d9ca2e8a272a7e0fa416484e70c0212ac20d81bb01ba645426941bba1ee144206ed53f0956138400f859d1ece51745138601097634ea040c06507ee0344273859d04b60974142801f03e2037430993df010210dc2db83bb30960d82040c06501a20fdc00f825d09ce0a140f880dd0c2616749ef808124ce0d82040c06507ee12ac06884e1003e097412d84e7050a07c406e8613309e0aa4342859d27be0fa43338253066e09f430083551eee2c740dd86212e5a4994104925304620204c7d81f1226a3de4897911b287a3f0a040cc29199e18fc3c18df711ba23d40409725274508c667b8df719ad037668986ec810330941c88d4c80cb03741f280dd0b3a0a1413e801f00ca095403e841f0852010412f808504620b24ab2808109ce138434c868905f607c47b3981d05260adc2f78a99082e48041638f6b02c210ac59d901488572e2487144178082007c5c6423181ba0194214823101024ce4b70423181ba019421497d480cb037400f8417134a020427382fb0cb201943098a692572098a032c28501ba09f420b89a50102139c17d865903e245cc0cc82c90b3a007c7b3981d07d213842f7842b00ca098c20e91d105660adc1638161240208c47b58b3b154a6092032c27d050a037420b842b134a020427382fb0cb2607427098210bde51740f882930332180412b8251284e470c00e80650a2212ac25d82c7070a067c40188b7154a3ba44118ab8916f07c40cc8d3a90070664900442b934a020427083e9303a3d9c27382fb0592167400f959b055e6184215825723a25094199442ba3c60204b72945d03e219648b981990c02007c131823f12a2092c3bd88b7095612ec215823131f6306c60c83b9054e3f2c40185191bee31fa118d0e322063db485a90f3046243fa215c1f1033210ac52084d2916f10dcc81841889a744d48978f79223622dc7e1442b833210aa20bc01f082e0204b708613309e44242eb8262882f03742ce828504fa007c2ef93ed30fe49749218f8109ce5174c0e95c503e2105cb8089dc882f03742ef93ed003e61fc7c08f670b3a4974270945d144e0a1427381f103325714c0e8263248609f43009701284e094415e91c330e601848e784ab1d02248481b955530720084c5040dd850a09f400f92750b36105c4b180dd0c3a1854493825500fa097c04280830d1254fc2c284d32042405451095fb097a1da480e842f1da6101459d44d3803e49d44b180dd04fa0a1420b861d0c2a249c12a807d0106097c269859b0d1216144fa8a2195321d94afd49f593ea0bc4a0684ea93eb54fc0428b4513ea0bec27282a9144212f423d4a21aa7e007c2339099219e2cec88286d7207127d683e903503ae3d4a269c6150b360a1413e954b09a63f1448f95fd05e2557410b89f4924f166c00f868925722f7a06ec96324ea1a644b1841724ea0a14300967b124e170ca9f8a21240240548118f472b9a075cc6e8c2117ce2b7c06e96ca94430a142cd940b04ae097cc0e85ef04fa007caf393491f8a0ccc196876705e25574c578534924f49d4c0e85ef12c6105cb3d859b28165174142827d003e288412a807d01062a64a9f8c67124e480480a90231e8e59a40eb96bc924f579c7e2892705e25572510d67b303a51743008263087208fc56c84ab2b3654fc510901518365d74c1f98b32acd288621590391dea460c81a4963882e49d42cd828504fa007c4b186151aa62f7c12b8a210332489c9198137024e4b1cbde4a21803e49d42cd841712c61874aad86151aa62f7c12b954b04fa2df480a96ad1441354e30e859b2ab6185413e82552a965ab40428b7d144240525efc263087210d425b985c92c7105c93a801f2dc2184c4b185d7309d258e93a84172dc21cf4309859b050a09f400f910904c60214041852d2042258cc278685202a2f7c88698db1dd642dc6a984e505512f7e3098bdf1aa61dd48d6965108b5354eb9294ed07160e5c60b4963803e63bc2a9854f0eea082c4b14c2998525a346a94417a4ea1a4c00f92750b36105c30a931bab96261a20bd31b0106021403e82550bbe4fb400f987f1f02490c93a859b050a09f4300945d303a5714a05932b057a473c3c69297088a642c49094b1083212ac99984e5216e105a999d0351ffe3f5c81688d520654caec308978a637177c98ac263086a5c04a1352c788ce10849165275a4ba1d7cacc8080a4bb177c37b51098d0a1ce439e98c0944327a44904625a212288210ac2150c4946863ba963694d308e4b7c44cf814a5aa2154c6bf055111163c68980800f1c6cc1b4003806200d47a5806d22e63d5c7a7842709ce3d6c2718f510c8e001401791a107e211947a68f550a4a133c4448003000e5f1c7ac85670abe219c2224a4b847a29a21b9c75706e5276e1d989da8db31df436c46dd8cb2292a1a1c3430db946761d594d09c2f1dcc70b4aa18e7e4672532c53914c9254611e8aa08c4b08244a844f9844613e2311c6230c4a1fb215bd78b09460adcb2d475f81020f943af51c384c6509c21b475fa38662fc92e82fd0606020407f84e90ebe007c93a52b98b2a49e62eb8584a4eb198c00c85d7087210bcac598b908a2488292ec27d0102) (ReplayFast.packedGroup 6 0x3e14d800e80cb0a0c03292dcad771194a04542b80a650ac9fb56b181b656d2b54c8c711ae34ea9acc0db26b15a6ec329084932b265427656938bfa027423d568d827e0d82b3ec213041a07aab28c5252f8553ce93d832ea61358f4c1185e0a20f058c19650c5a9e619ca27fc84910a6212c8cf87af09fd1bbe99093710ddd424687190c52122438446a90da8fe3441c87590e50e5643a2384c7f1297d0a9638482a5261158ee12696f6ac6f075494756358b36631a091c01f024558a66d28d7107323392534c0fd14d12c7658e8f52a92b18ec7ab53dbaefa3f5a9d6c9f107053dde812863b203935961818ccd94f627e2504c0ff05da4eb49b64a038ae615a47bb928c936b0bec27382fc8e8b0bb419743258ece0c94504468d936a58d4b1497710d1a33341c686990e8926d6b1b8ccc8e8b1d141c496290e965dc23a2c9631aa91a3656f8ccd2c525dc41c4868d2ec11bce3c383b106821a949ed898c8d1b3084ba6868d1aca58ecb2884ab04523334b149771071203cc30086190c265cbc1a0834b292a26d45a6468daca23334b149771071203cc34686190c2617ccae58a028d1b594437996292ee2333434683890e891bceb149771199a0e24079975b0f121a3430c86130be61bcab28d62926725dc2b1dc627187658a4bb8892b18593336c688ccd182e0e2c5fe4ccd871a0e5c6665637ac525dc41c49760ac6b258c6b84a9bac362a6a991c0ad264558a6b1496bb184158a61cd97feabff13a48ff84ec9dcf3b9c28755eb841a085c0cb4d399a72213aae0d86121960ccaad2d2092569559e0ea811aaaab017c20f8086aa030a0c8bd546381b648a4a8097c092f7518c004897a94ff036c53f47fd82f21fca10ac93b00b2004410a81e324391ed623691da816b023c3fe87b5119e301c05a83952f7142f62f385e52179550613d85fe88b31164c418347068a2da2a9bd84923120ccaa96c6b9309246244bc551f81e6594cac443ad875a54fa3a2c0f30f1217542ed8744a513588c5c492888cff19fcb0d54ef8f0a1b6a06fc22901bd5356ad88360a9a717fcc2754d18e1e1c34b0d54b185ee0d82a4cd3fb263e5ee26b3d4171acd50a6c3386d70daa42329bfc1c121920ca410d413b82760122964c1f3278e4dfa201d4290805283e5078b168a5312fc2a8436f89725ef20d7c43b2591047e32480ef023d03d611385190d460d2ca4d409386961e0c35185190c52032411283b7029a1524b88938f107e210c41d87d3111e081c45c81872766024c29480f506de01bc03881aea9271e1cba44a1f8d72261a43ed7ed26d5100e25d840310fa287c25354298976100c3b4877328510b1e1f282c70871516e21094d2a86b590419786590b0909b62f3826ca7f300e4a8f4a5194a24b029f6d6fd1839330619f834519814dc63b49370a7bf04f40f5804509d547360cc822f23994ec626895c10aa61db4aff53a180f248ca8a5cda1163e12b46cd4a3d80be28f2856d0ad2d36452a2f9c2850be54e5e20685148be703441fb90cf12c6166c17582f505a61a6486789630956180430f85f3239e0c3cc644c678426319a9a9c3b5076234728d0c40d23414d465cf8d750a3235ea9a4cc2f019a2f928eac72b0cee52748ea532b87d2012293ad86124e94c3e4fd975526254ba60f39850989f1d9c62752c79106132a95cc04724454a7e2ce843723fd0c9e3bc83272cf949d68658334a4a72d2c1cd8b9ea44716641f851d18c525cc28dbd82b07e146b623b874aa357500c1fb51978b3a0fda8b6cf0302f23ec2898cc371af636ec9388dc2a25f35e461a8db924e2370253fc63b14fd444e61b8c310a322d2a884c1791f6542b62d285ad215944163a192732e651b1636284809a5734ac5d98155170909262d382488d8b435c50287428cb7141c2dd865b0d8943fe1398288824b055c09247578eae1b6a6a6d07f0c764202529ca531f613056b1d8d4d072e305287dd30f0a5d43ce16483aea1a7632c67250cf87ee185430e8d90a16f0244be150b58b5a159a84ecdc31afa0d046985099ad62423a7e5d1ab24453f0e22484a495c703cc5714f81881e4daa6a6d6c9183d350e8e78d4c99870ce41a38d42946328c46614f7988ce502a7b6c6932bc93dae6e38d7f10de3732775d86f2071137626e93968f37164c3cd4ed3a32e4e340cb4e81a9de569435f923e9bef1b5c8b64d67a56a098a69dc58b1a7535866a9908b0b1e42326a9c58b0b12423a4d1c9a300e5353638b85849a771b443394d138c6a57aa633c2170212596a614d545014e46da612cd672de1080e1018ff4968f1a8c5a347cb90ae1f2a5efc44f0b092e3609f92d89713008c26a943281c34dac0704b3bad6e282258ed2e91eb52b661a1883e8d231a442304a09b1ca2822534c1e102852906008801d21f528861d2952493eb55d45a449ed9cfe0eba4eed7231745258e1418064924f01ecb6048b78e820342445c7673189208e38287031ac1200e99a8f128ddb08a494f80de8c7f0dfca5789ec8ba7063c021818b026261122b7cbc917ee27e2215d13521a644c488988d52139105e095856e877755049c642c7920610c2118d5cb0df2174c50840dd8f1a57ea040d023206e0b64844406580ca0fdc1f2806507ee096c068825d066e0a1413e808106ba0d441ad82eb0d320b24273859d003e3d9cc0e96e5239e))) (q (ReplayFast.packedGroup 6 0x1c4c1f5801f148e55a493983ed2eea007c13c8281049a49d42e0532f8a8a14ec997809103a63e9abbed5291f122ac2bbacc1131f10dc60d28370a4eb49d49dc960d1562058c2268412aee3138cbcf902092df0954a72808682e305c40bb896eaebb2b7c61d84ad1881532e7ab98c3207150e6a1c94ca8bdb50e42f64a13a872284a377d4390ddd58d6a1c9634814750e4051575ba87263c2773d4391dcd4dfea1c937e864f50e419345d3a872174a614d43918515d56a1c98e8877750e41dd4e4da87239322dbd4390b6d18cea1c8632ae9f50e4c544fbda8723ef2ba6d4392f295d26a1c978eae8750e4c095515a87254522fdd4390bf55baea1c96ea8beb50e42fa5255a8724952550d43915413f06a1c8fc0a15f50e48574d3fa87234fa586d439161945e6a1c9178931350e44c4557da87255f2b9cd4392f5d5ccea1c9884aaef50e4abb5731a8725dfab42d4392d09197ea1c865e8ca750e4329572da8725eda8f3d43923cd563ea1c958e8dd350e43744c5ba872316a90ed43924394776a1c91dca3af50e48eb4779a8721de210dd43904355cae4b18288acbf014c4b353eba872597c01193eaa46b089c91a4f6d802a05047b6474d8e9a3c8ab91c34b2d7d5c4e110822316311a1e34386970b095bf65b98339170d33066609838adf31be42ed8a10ade308b493793292e5607c2536d439045629b2b77d439033201fc92a5225845e4892b76d79d1365594e1d4953e826b280cb638134ac832a3cc4e563d86ae21f2af8c497296508e62cd82390cb25bd42c287390e7a16e262ecc5d18a9572e06580c917d2635c6114b21ae162c82a49ccd719ee33c4a498afea55f12dc241527ba84e478c93d524f8d02586a693c6d11f69331e3bf9298997b4fdca29851929793046023953285970b2c16b8f9c832701e40c94c0996fe0e6c5a14bf597ea302465e839b198d30261ce83971a4d2fd66048bf5073230423dbc5390e06069c1118843107a1f8441c88eb14ba0774957852b249e03c43db55a3808e010c24147338b2a1cca57cc21115f122f61db88bca8eb50e4a3a947eab3f50a4c3e90208e13169c384555f80f201fc4f85547adc20342a98d547132d545e04885e526953016602897ca2af13dc5d949f5879a0244a8b49dd8c4a27745e7443d887a455c4fa54e180f201fc0164247aa625382063c0c7048d55562c6959e91b7190446d9240a1e300cc87854cbab1e1be29d7c787275d527607098cca393596c2514f958eea50ca418c03302f220c251ac0511b2e1b448e489988ff328d43fc8f948d9f1cac6ee46758b1618e436786750c153e561b2809704d93df67ca81d503a63df27cacf95227944eea4e8676a23744d489c913b223650ee2c791d4a507120c24084b70bf9488e1119496a3fb06e4b77479b8f36564a33dc58f0cf64a0c1ef407381b600c43d787bb00e600248fe4771abe2201a3abc6290521184e089839705c917e61d582888b2b1d3c3ab420f850a165412b94ed0c2618748ff9223002a083c3b8825d2ea629ec2fc85e12c7a16c43c59267302e1c4cabb832f16fa0eb45fe45f98c3a184c10787890baa3382107c5f9041e49922fcc5f92c691d261ae86f68bdb161490785ed0e9150c617784fa9d73270c2148215a6fa508409f821495330e7c54c4abf9d722afa10ad439042949e601a941a971300545c444d78aea135a4e1d439138547a6a1c91e8956f1e2c86b43a38c3a0e8a192c77306491afe0209554899f1afc9cb40cf819e5e4a0dcc1b9287501860308ab6820b041426744fda9da13f28d8d55b2361487e079921e856703cc15949db873a568a1b5c36b13b5434e1c498dea18f0b24c4f46dd8b2e1b7215bc23d056d3166b208c589c9b010c7264a9981e62a62169d1db05a5135e2b684d69edf473ca184ce1a9961d2a612cc2519c13cdeb2995829aaf070438e96e29a5329c46bb4a578f1a1be4b8090c694070d4428649e5876a1df435287628e2f47246cb46318bba49e230cc7830efe370a21ec21f0442088c56143ad9e6e3ba47b781d11f7d015611480548747258c50183a314ae1864309843d2b961e241d686f8887b0a0c93395d920290eb61d18d7129da30b411185c31b42180402a8c88874753b4869828514060eb46168d711b422c7c11483b10f0e0eac07986190c2618041d180212ee6366c421883b108209f490a88df19124fa40648629095604bc47f823f087a35540d28207028a600c694830d202910f61d580f30e2e355ca75961d13ca18c21d1cc8904fa280c1d580f30c32180434687171aae53ac1d1961d04262794aaf956f0879557e6948d711b4212fc8a5901d2abe5f949688bae887b10f42545197a7d23222501ca0306be0d6c06892672dc1280e50185f31ae236843c38b1f04520cdc1e2883d11d6034414183f7232e0a1433382d30d321d6c6168da525a6367a501cd711b421e1c3008b1f04520cdc1e2884111be5e946cd8a572dda0d5c06891972dc21a14ab78a032c395bb61b0948f8f1a034437394370bf1105628985110b7610522ecc68f0bb21bda076c0ed291e252ab69d6d30f0e1e046ee56d39b0a1dfc6c456cd8eca21aa318c63127a15b2e02097bd010d5b26921987f0bfd25ee2c6897aad7b480cb0a43178a4a0c5a98fc59d08d6258ca0348798dae060492d44afa63e47d214dc879095d) (q (ReplayFast.packedGroup 6 0x39ec742d39f0ece4ec273dce19156e104473284650a9237543958e5c9cef11946e78f0f00571444015850e962313446ea49059cca10442a594c13002219a430c54b0a922c4233ec0910a96151c33e44119c321044765467dafb63a12208ce1908223a5c73289051d4619f4708887b1da25aec430467d9c32104474b89051d4639942a5854900a619f41fd8eaf10b6119444e851b0a3a1b440bc8ed128463912482ce1908223a5c78788619d5e19f60488e1908223a5c732854b0a8e11044338889115a5fec73d8ec08823241470c8e650b2600e4765867d10c23b447578ea11d46104473b8ec09d433864732867d1da21524ac98849109e215444e90910a36384436a8e8384c23a0a208c54b0a8e16cc24b8411123313446d449059c32241448c8e97007246447518ecb1c32399433e95931da22124216885523bd246670c8e650836109c7518ed110f63b2a482ce650a92241420d84270852396c48c8ea10da2146c44b889b10aa22ac90b4ea18a9615247508e0f00a60fec42d889d09c63b1a48cc54b0a92246442d8ebf217e3a8275fc5490da2506428d97f11d3524662a48889113a5fec28d86d11d7d241672889190842399401c922b109e22b48fd803924562134467884910aa399448c842d0a9615241fc90910abe241470649199cca152c2a489191d2a00e48c8922b1d4221244268855119e0fe42af89051d99246648c8e509d8f3b1c2a497e71c8549be727922a9233464473280391c3249bc48c8ea2a4df00e49158849109e21544569217a83247eea618e9ea3bf424470851b78a96151c2a4981b1b89464673280391c321084ac99191109e3b4445694c31d99464673280391c32564c33e884f2ff23b2a8abd41921223afc2168e08a17f0fec0298e0e9d57152c2a48863238e215c424955307f519f62a4867c9d0b151cbef48c58b26564c8f8884b0ac22312737c775273d393e8fd94188cfb19f4ac94e19850a399485f828304fa258c1428e651cde38642ce83f1005e602c7238e4f1cba395422391df2a4139be1418963050a39948ab8e199cba0a0c13e8e191c9e075cc054e199d563a1470c8e6f0b26513a755c5470e5e14fc456884f1c2a3aac72851578b3a0fc4009983b30323d9a85fce57050609f42388e151ca2391c7278e5d0b26023c85ec1d727f142ee3c686cca1675f6429d50a5915214f2848c54b0a925f3a295c7590a5541562a58d7f0a923604827c4031ae11dc63b888fe9f733ee43f74ff185321bfc9b34fb98c52215c3ca93f50b9a48444fd4f6392c609c41444f55a7365d32493c0110036249a7a6cd371a3e2c3c6998f09931a599cab54ef98456007c93796c094db08a4bb648ef803e01fc03c8a6c82af23bc12d8156935704ccab848ef82664b94ab881590245104e8528076826304c49728159247608ac1d4812303d1065eabe841282af5da400f822b1a024a5c09989ab11de1d943b48199032e00f40ac81571da64d3c95e955d085214a48db9190997f12e495f4b4fac36490a529c757242e4eba4cac7852ffa488a3dcc5ed04ba1e2c2f695fb07d61ee43c585530416095c50e47b98f16154c11794ed0f1626542f695fb27760fac34c868b0f71293e4ac90b3169d1ee69fe84e10bc22a845be85b50b66305484845ed8bda1a644ca45ed932a1a2c2f646338e1e1cec98e45eda77618744ca83eb003e53b43c584e1267212f425c847308ca154c105822f0c660fb42f6836123c60c9c3dc88cd8826104400e84fb27711ee600f8361064e194c2e0873b0ef209e48654327849a092c90783268bdb139c27087b90a22007c2f68263010e51fc27d9107149d17b632988cd264217b41268a4e919b1cec13c85b929a51ee635f97b504c5170699085c10bd918ce4ca9339097a119423984b9277618741f684e12d4a1dcc28793710f16154c11784e729da4f6413c825b0c66420478290591f663d5483c46338f16154c11783612d4a4dc4106820b0412139c38f8cbf0c661ee42ae858914a51ee630688cb11a623343d687b90f2a215400f80ab04b645cca6a8ff1005a5a6c7a680e91df2249483e8f01197a415277cd05f1df232f48274633803e5a943b9850f0ede1e2c2f185e50bce613c31993b92862008ca3a96a71e1242f485f8fb921763d560bc9156997f296465f860d2f72179413c8f62997f232c46991c7115e32fc9978f54a7b35a943b993d8949f2df452753d98a1e53244f99275a22640824cad267181e2652859d01b203e14948114f519eb6074c8444f4da0ea074c7d54cbf9e9a3d44b288f54981f1874bac49958c3a0f94859878b0e8626541f5801f148e1c3c60785d53139303e9c9878b0e861d2c9ec94ed0e260e2486b83611e624e4c9a9843d15fa2fec6748cd516e232fc4fc8c0f0a8e5afc0a58843040e032462b50b38f161d0c3a5899529da0fac00f870f0e3e011c27181432bf603a499c847308ca49d4c4e8361272640946a98279204e3d1c859860d1196408c80d8925203d49d63c595fb07d6007c4ca9393148e16d42ea836129da24ec3c595fb07d6011c7c4801f0e861c3c2718f95267212e4209874b27b25dc24cac78b0e861c3438983eb003e291c93994ed24ea16d44ca80472ef9265693a878b07d6007c52385b30b6a435c9b58994aeeb2bf466a8ceb308e339a93ac78b2bf61e2c3a1874b29da) (ReplayFast.packedGroup 6 0x104400584e709c238f475d8b111c11002e0ce84110982002c13f859f1d0e139c2398e3f2a223834705427f8016136c748400b89b606742a4800b110a215c44c88610a7a09fc7468e351cce2c44700851d283200f402e81691d2a10b4043427f8016221442b819d0822167c13f886908e65444707427f801614f44428857110e21940ce8e3b1622381c13f846d2812506475b427f833a3ad42a58ea5088e544c739827f1d6514f6442885709b610442738401a832386474a400b89b6152c2a385492fba194426584c9001603a42b086430802217c42d87a3113a067420885490a3614f471a8e3b1c62167c43484731c86544436b8dfd1c6614c417594b9060a14fea5f8e2e8a7b10442738e8d1cf2462c619952489b7152c2a385490a7a132c264800509b514f62a58549110a222442b884f07f20fec2ac95528a7715741f144db80161574a3083fa833b06742f88e570a96151c29f419d937a14f42f8867d1cae14ec70a8411120a390c0ce8e4507be212442a84db1a7a38da26dc411137a14f44828e430b2e17c433e8e57092e599425885b3108e136c5ef4905937a14f42f8867d1cae152c2a48c491c6e204424b8da68a7b24144088e570a7a12e42f8854b0a92369a482ce570a7a12e42f8854b0a8e36a2423c9bd0a760f648db84ea8a7b17c433e8e57097e125c42385f10a7a41544de85491b9e37440db89051879211e2a388111b3d17c633e8e570a96152425d84bd236e38946e2453d8cfa395c29d84110a7a211c23385f117a22f2c76688d11d3e125ca5993b129e12f2e2088e570cfa119c2f88bd1252e38542a3854903a630fc4088c3c908f385429d80390a8e3b3c7688bcb1bea54ba29ec67d1cae14ec2088547033a3b3c5e5853d115a213c423419d803e067269ed09110c237f412c8e2e989314ec2c68e150072393c1f1467d9c2a26f433e8e2c920b3854097876103a6074474f890529ed2f2e4de8e151c8a074c76749bd8822152c2a38549179626f462484e51bc248fc625c76724c131265e58c4b08221394c4d9260937b395c25d84b91892395c25c8bcb045e10442728dcf137a48fa5e5ce570a8e2f2c25d84b91b3e31262a488111b392f2e2a58549179620446248dc497971044272854b0a8e15245e58de11b1a371c8f18de9067e34f26f4c54b0a8e10446c68c4b025e1d840fc93270c025cbc6f44c4b9cae10442728c4b1c4b152c2a3802b092e20446e384bd1b5120469d887671021312e72b854b0a9231246e284bb1b39312672b854b0a9212f425c8da6986710442a585470a9213949e391e31bc212ec6d84c3180be4df2482ce150a7600e4937467d9cba19f472a48678bea586a0cec59708ce17c4482940b0dd6067439c958e90231d949c445419b4e12e46ce41b7836e529229fcda90972367a29dce511892384c29d95830a96151c2a4822d03d606dc29f841b09764a5c9e98de08a7f10442a385491b621384c3d92968a77385429f8465102230c423284711c82391471c97e310ce222444e88ad0a823e84208859f0a8e1524270853b1c7a38fc38f8c4b0992146c71886430d8e555a618c4650822167c2a38549186237f47208e3908521384bf18e251c7e38f443381d7111222744568fa1294e132428d853b1c62190c363871f2aad30c62328811882213841f28e2503a63af475688112fb914fe208859f1c2a5444618841b084e30cc270853f1bfa380c70497ef1c1d14fe29f8e0d1d3a3886bf98e9a9c1b4244588885b2fea3aea29fc0310822167c2a385491c7e38dc7218e411c7a4244a678c4b10b615743218e31113a22b443c851b0a7e38cc363871f05d61a72619ce15186210442cf95111c2a106c208854b0a8e15242708c331bfa390471e8e3f1c6e075c6258e931f4238c407482ef286203849e384bb1bc130c6208859f2a22151c2a483f109c2005400b8c31186637f47208e3d1c7e075c7d08c4b1c620bbc32c943105864f1c8f18db09897152c2a380f7294e3a4c4438e3710ca3c3cbf18e389867074c7628e0d2fe63af2618c4110b3e152c2a38549185e30c46198e85081a3c3c5134c499c26385420885471d1a38ec7108eb503a631243ad8c329893385475a81d30822152c2a38c4b0eb63122625ce151d6a074c20885470a92100c3ad8c4a9c4b152c2a38c2f19a230ca710ce211d69387e70f8e069c43071471d8e211152603a710c41111065f7470e4e1fafe638762708eb08a83151c0eb87310a81386643090911cce09647004e139ca2139c2084e0fa83242447074dfb89ca1042328c65101ee5212482c5f12c6a558a468ce4f252121ee2f791dc8823104472389051c26386471588d11cae39947128e27300e387c7878e1d10f62c4471496bb1bf524162088e191c8e38ac73289051c4255cc7134e479cb6391c73294cd112e471c4688e571c3239dc7878e552fd2398a73bce6510f6394a723ce5711a221a47304b118a9205e4b369090956f03040c5818f2d09241627188d19ca2397470c8e631cca164ca6188ad109e0f6a455c035007637f2208ce571156399420880390b1e0f8cc00884e9157241472888ab08ca3952455c9051156395472e84111c3239942a4872b298622b4468947b1c8e02a455b8b10915724142088e651cee3a9cbfd88871156530c7564e779ca239ec73b4ea18b3216d42f04e7b9e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55945478bfd2cfe305c3ecd85b033e11040648be683ef0d7c96884bf010a261c8a485df24ba4a0427381f708691cce1a09549181918f63bf863d11ea1ccc36d89090eba5c1a31ec77f11ba241c31e47a38f465efc62147a38f4630823e2c3e7148d1e8e3e289af0f460d1c09c8bfc8f471f14ace806d15be1e8c3ec8c3a8f8b1f143ecc40318591f1656f8c41066e263442088df108621d43e1822f0f0a08a40ae8c3b019655ac3d194ff2f4a0fcc0368c2d279e4accc4947a38452032c3d189cb236652a43a987bd188621b499294f48f471214bae47a1874e605a3b1cc3b0f0e53fcbd2929d2ad6611c2c4941325ee52f23b0c20924ad1d569ab917c8c0f1cb489d86068cbf13a432f8d688e831e14536473f80b212a236cc4a7042e1452328c5191b3917c66b88da5163e36746168d9f1b3613e606584f88ba3004c00d80a3010d0c5e0218ab730a108564e18214849302ec024423da66a5cca0cec22f125103a63a080e9074e54948ce40e98cb20bbc1d382c5002a167c39f80e90a9e12e425d83f081d3196417783a705820b1407482870b3e008cae8918d047a1ee42f840e98e7e153c140859f0cb20bbc1d382c5002a08f4ab7988b0046560433e83e50d161cfc9f5821d058246348f1801d2d6a5a9c328830501d254941c494ed0526199c38f951124ce1b6419b9543033a5c94c7783bd107e206c170419d849206747939147215645948b383cb0ba106761e783171e56430c7e691691e82428c0ce4317879e41f418b85d11f6e50f485343179e5a3c2c7909721062d17461198f41214652fc3fa87ad115e1e74be080af0a8909263aa82491f223e147c68f931eca162418b8f8e8493092476e85d11dbd0926b8e82490fea21743d68d971e761fa479f42498492265c7c147559e6a3b5c7b08f5f048a3d7236cc52d0db11bce78c90ef220209147df46d993e6293a33ec7b907e119462cf873f0e761944213868b2e61194639f854e8be309e422f90ca8b7b16f4c478a9f11dd00060008ff082e300040b84565800222f22acc00113c9152e00086f28a93000468945478002364a1b5c00106d5150600092068a7f0004996453b80021b62298c0010fcd13fe000856489b700048e544cb80026132264c001185512c600093e4893f000499d446f800222ea223c0010fc9081e0008206888300043d0443f80021f62208c0010ec5100600088c087f7000445f43f9800222e2143c73f0e761de213fca4b2a09098602885a709fd07e69f18a4927dd06760e996ec825f16cc0b284b08003396c0fc812f007600042a481790a3a227442783e30b2206741428e62800337fc72b825f033a000413f81691cc204bc0fc803b0a92541ca9740018002394a0fcc12f0002067420881f91d123a642cf84732a22380c2708e2083f33944097819d0822167c13081f9083e387a0fcc411033a3ad42cf854b28061ed42238eb31d4a5f84a89412f80020674208812f03f238ec71a8e370b3e098620d8a8083f3384c097c411025e139471d81f9097612f48db812e83f338ec2a585490a8204bc2a58547123238ec2a384b91b3e1344097c001033a151c2a4812f1c7638f471b826104fe05a40fc851d000a4b1c44b4261825e38f44558dfd04c2390c0fc818104ba38ca130c12f1bfa22ac71e81f904c20604719427f8846017ca8d42618822151c2a495971092467c44184cb0ca203a47188531060a0c8429f42598b2e16cca464205803e4e320fcc54904b21472097ce5703f200042a48e611ca6396421085b3040a37fc01a82590a3a146c0c086c7025e520c4448e63109e48aa12cc5470a92225c44e8883109e14ec26442058002394c210819d00860814130805f2b5e47a400f818d093e49520fcc19d008600040fc8e531cae108c02f8205147a47a400f818d1da508160008e53084630c20fccdff0b1a152401a83e31092213c441889d0a3a0604097c4110a8e152472b8e591c96132c32880e91c9254946198530801748cc29a400180163964000841109ca38b2000c12f00022344730412f84fe3942000c27f025e07e400084db10c6215c2004001833a04bc0fc8469040a000442a884904b22164432854b0a8e386c2ad843e84b361a47574001833a04bc0fc84690a96151c2a4909110c20fec1fc8009000215641f18849238e110470282591cd107e6097820504fe3a34759859103f20f6c424885510c20964735420584fe06742a585470a9211d42378e8d1d4a08142ad8559087e46e41fc42058a96151c2a48e1b1d560fec0048440825f104409782050cae0a1c759855d92c614f62ae87410a7a03ccabf455db05a51742b0453dac6a1ce48ee42878822081432b819d0aba14f414380f32afe15842b985b128ba2f4439c87788ac355fc2cb948310f6161229ec12f1d9608142a4853d1c220964736886110b622746fd8e450a3a05ec741453d825e3b2c29e82048abb0814097842d12c63b2c708853d9bf62c447224205825e002c29e412f84be170c13f800b082204bc7478e911c0213945888e34825f07e40058591025e0f6c424885522ae12ec8db41f984fe3a3470385912f9a4242097c19d015a04bc3b081f9040a1d546d08b1f0f8a190229ec19d050a3b0226dc19d08ea11a474b97e91d1509fe005827f088f10442cf819d1502387213fc411001609fc2148e1c84ff) (q (ReplayFast.packedGroup 6 0xbfcaf282932a1605146b8843d07862304420929911a11b7e25583f1002e004c91287970eb21d3c1cf8389087a35c436f83c32a160cbc42081450526237c460864111a11e5e1cf838907e2005c00a91ff11de199c177954b1ae21b7e21e86df27da23043cb8bc28dbf10f415083bd107e23d464f87850dbe1b6c889875d29ee3502477c43d05fe5794149950b028a35c446088d1254620ec416811506e231b2468ccb917de294463948c1876210f49f68b25019222fcbb98843040e30d40d28d62917f1e143c08df8917b0974213859910d247fc1f88013097e1ba400b9225022a22de29689f28dd317842b981b7294a11841099308841f0974213820f0dd2109c2cc91ff1f3e14f47da83f1002e22dc00a8013280e3644c14922527861ae47b682c31f3a25641678b708dd3109c2cc83f1116e14f4008940723fe21a445e8d910dd24f34c1488bf21764fc245fc19912b200549e093c30d723db416188c104ae22fa460c0151eda0b0c0cc89590d8e00bc4b68b710a422d2c80195270dc2574c44b8111128122fe770902112a62db20bbc17702f2440a45ec427041d22de213853d29121accae2870d278622dcc0b48bb9b362ebc08a8d9f1ae22c7c6ce8da501965c7a45cc52f232a4282330c2bf0cc20b0a04cc099320d22ae6cf8c2d0a723692444d899022922160e8811490f708cc9a54861866e098a42fc2ed2b71211e16496748fcf138401545ab810a48ca28dc5ab0a350ade3f3967b056d1d7eb7393dd095a56da15bc281003e1f9c43482c90bbe1d7c15b83e5108e2e3409f809f013a026c12e862520d21a3488b912d2256449c86f86d528751896b1c930d0c610ade14087e70bbe1d7c15b841d008a21a41f29825267234044f090a10182097412b85510a9e082c3b3918106661a3442f90e32222189242fd2012b6e1fc45e6485b9c2e143a15bc2810b3221a43f3841d04ba011418182fd056e11b404f8b8c8fcf0a04079825f0b32476c02280b90fce4d5c2f094890b6a16cc2d8898f04ba0114434945904f6153c3b282b28fcf166443487e72faa17823f3c25d0baa500c3a587e710d227fc80e90690daa370a42cc72b224d1f9e3f3884784ba50123f3d2ab09c6500c3f34831a82214ba3f3d08920ca423c83d828104f6149481e8ffb0e6242cca0a47e5a33e203ca4893848fb32d1c5c786af17a917b62f68f4704be10a423993d70dee567c1408d648bdb2a4481387e50fb2138481490230e561f64270825f2b3e1bdc21485ed1b851f963ec84e1205202b412f902313e61cac08a86f72b3e53b46ef47d99f3e02b43ec84ed13e6167ca888465008210a401b82550fca021c025901b079a1794048901f20463f540789479046646f23f2c169203600dc80f902301e2249499847d99522409a3d1c0372825191632285408a7b14f434295c4841f0a0c10747a19a0242823b1c4c10cce13b239ec73d0ef11cce00f85690ae658ea389c2830759121ea3884872d422162383d745238a52f2376c039006a3b52370cef32b0e3b92356c3ad022916ee2bd8211042e466c5098275070916b68f684190b7653ca1a4c3491b1d16ae5c0834b1a29146e6288d508a0b4574396915e867733645d1833b1a410c6e125910685432ad4a40940e852f087c1a49604822b141461081150f0a146c5a68adf04520f1441f882110360c6c61e86a3185a55240428c0d276a0a84933967b188a2ff4794866d21aa16ac33782968b57014441882e485430c6c61e8505022a1e1456f8229078a20fc4109363276a23d46208c2d1082237c4218875111e1a8ca4d86e125c20a8432485c30b160fcc07b8437095612ec61d829701964a74bd28a6d0bca024401880568a3704543c28505063630f41138519029a03d41e28c050cce20fc085888f29be4eca282cc21022a0d2c5a6873318590c6e6168c210f4655d408a8785169a0d2c1e2884111be210c43a8adf080630ec06584f51336267c620975d052e189cbd292b729fe55ac53685e50b8a171c1f993f701224dac42c8857181a21943f787070a950a668b19242852f2b7c620878718765d744e541159882310c61087872f7e2d344cd899f15be30b43f2833706ae15f4606883f108621040a5882110ea237c08a9363063a0c6c61e85ab0d52100c61d975d29fe4a74ab597a513961794a6e85891f71045662187e506ae30341ae8bfd052a305c08a87130d161e8208acc430fca0d745fe8357181a0a64bdf8b4d1882308419b857d108621d441f888f0fa6052c56f8c2d1336267c6228f290a3618143018115052e48d418a806f0b5a55ac2828c3b080630f22d6c5ad262e53fc4a7451b98420084bc28c3a822b310c3f2835d18823ca46228357181a2ff414a8c1705265efc5a68c21066e15f442088df108621d441f87d3029620ec56f8c2d0bbe089c1d8899d0c0a180c08a818300da01c43ec851b097610dc21c840507ce590228dcadf0ec6310214bcc432f7e2d34610857d107e20840a58c2d1336267c9da831f187a1ab420193172bed04565fe8299052e310cbdf8b4d184215f441f88210296266c4cf8179022a1bb49da831f0a361ab444c87ee8ddb267c5f3878701924e3c12096ed0dd91f966218c4115be30b42ef97bf169a308411383b10f1a26744c3925d13025c0435a8c3d1a6a303419f857d107e20ec41093630526) (ReplayFast.packedGroup 6 0x1026085901712b21e5c3f943dd8916154421193752796092490082a32a7e0f720aec03b2b7d018622e80610712007c245840b02ba055cb4696f082bb1174030838909161544211801f081609d420483611242057437198a5295e3cba204c0610712122c00f840926ea1a6c34482eb0b0a142c13d91cf0d191476a57868c8a170e247b1868c88bb01842a8937523c6122c21184e52796094cb0682eb049101861c4848b0816100c2a88423003e10249ba8963242611740b3961f23c6579c27285530eca1da4b78850b04360184b9982888a170e24408840312c6029c285824888bb0e2424585510846484c00f840b26ea117494b87670a3a08440d981b50a263dfca0682fb049114761c493292ea207ba22ec389003e122c204840b26ea09d44b1845d09ca462c2a987670eca1da428982110706248434d868902823dd42c2971521fd11761c4848b0aa2108c909801f08124dd4408840312c6135432b85090aa61d943b482490d360becb16940d08ba33b4285c69b05f61614ba385fe82df05bc6ee8dcd09262cd227ec41b0aa1117645a80a708ba5d2cc40821a891700ac9ea815d003e4dacb10937504ea100c272850b0aa24edc255848b252a1224b26806d0d9a3cdc08a448ba76e139426093d502ba4dac9ba82751022100c27e838905ea48047cf851d022a56b47b5902303a6122a28ed3d509ca007c79b44fd89ca4f5410881ed276e13040ae936b26ea09d44088403240204547b595ad0a3a15c405684fd0d1a122c81b457184b60eb228ed3750aa61dec9db84f504ea13949ea821103da0454408815d09824dac90086df0bf256b42018f6b0c4e10f42a884ab09c210d42e1851d154633b458c8d891b06347c0658823034e132228ec0f30d1218c227ec81126ea100c90d80f30d121a6c4b1851d042213f228ed26d0a2a16143b68773145113f62a9876504f65b8a1eec4d509c213042a8801f0aa61da43b286930d121a6c9ba811504ea204420189630846102c204945b05c6161427e868d07ba486c51443dd89ea4e9476d8f39006a0f74427889d0a3a05e40c08f9f05d64cac9d644fd822a3e8427e8f7d274a3b6c8c181790dbd13f690d954089ab13542a842e3845e4f2a124c27505c608b49e0929709fa1d9c5c4857109c2195c94a843508165d44124969c8ae3340426ac02b083613aa171c2752da63ca408a86671022100c17197d5276e1adc255820b0a2a144c1f9840b28b6130422283370f2e56b47b584d510864ebc6c48d8313b6335a26ac627022a1f8443a84952ad607f459c938315fd0b8e13a8f29022a199c40884030a5a514422d87970dd23e842448f9f075e587c9b591e30d3a4a541f9840b0982138426a85712b5a3dac21c86270bee12ac995802d2d8a094c061960d092a0a4c43888771036211417193af19ad1e5e5d08bc713422f02374d6d309ea044c2fc8cd702de33ea36fcba1178e21bc5e045f7815a122c1409036891759a4c238b3884eb258c932820b003e49b424582750d2a483c981828124ca082c936848b04ea1a2c2fb926711fa1a64a76811526d60d8445b46cd8a5a524c0898ba1178a2b1c4d88bbc8bef23f424586cd09d61354932820b24da09d44b1801f0d2a483c981984f041a082499c878b0806108c283840b1f7a1de42fb828101564cac01646cda4ca082c936848b04ea4ce420d87e68917122c932820b24da007c99c878b12c61a64523927323b257ba245c8fd24ca082c936801f24ce53b4408840312c63e2449d845d09161a54272984f241e144c9818773092309e42ff448ba4ca082c936801f26721e2c2018963148e49cc1f3851528b61682244cb7d06c23e7a13ac01f0f16258c3e284f282df0d2c911883d11d6210c41c87e10f0a1b1c10f84f5073612240d385392c324b4c52e92b124e24e040b784c10cce19a4085810d087602b427784cd110e2194a608485107620b4421801f097e106c1f383e90a223b9c0dd8a15028a099413a942d260231b2244c39b0696488c42088df108621d43e18785043e204427a8dd71b3e100c6e38627091212acb978641165e1714c2391b3253a55ac05793f523725f0a244c8111b3e100c6e38dd70696488c4218875165e55ac1f989e082df13d499c96d3102217e4334834b244620f4475884310721f8441d83b1043e069cb0c8a5d256249c43819381098204348f195e3099a221c43294c1091205bc36587c709220fe2244c3f3069612148348489091613247a645f9838a361c6ef95db2582210c41e87e1107223ac6ec895f0a722974b0c92d30e060434323891b142d0dd60658440841f0dd43c684270b3209741f880170baa28442bd820f084e16641f880172f65083e21383750baa083c25f83750f1a109c2cc83f104ba47fc3668017142215ec00a93b709da0824b0a84de841f109c2cc83750baa4f0410783f1002e21a4345951523ba1a4c8b183af05110dd6213859907e2005c12e8013244a47fc43484bf0dd217e445e825d084e16642f085b50b6616c4c1483f1002647fc434827704f20dd44dc84e10a1e48041d692748bf3109c25f88bd04ba16642f085b30b6252241f8801523fe17e4c6a850f09c257922fcc25d084e16642f085b5097e22f4107886905120e7c1c485f907e2005c009922523fe1ba42d894893052005425585c30f2e1d3c3ac86df0cce))) (q (ReplayFast.packedGroup 6 0x3eca123c58d048d18be06482290f0e5dcc9f6883b0b8648544c182628bf318a43de87c3242a238c54587568b0f5754b2e8b7b068e2f622b5c56b0b0d16ee13295de867b0cf462995d713f10cf662f8c55067a32122c3cd2319be0cf46ca456b998628c228bc3c3254622fa285cc4d06962d4227cc27927fd128e0a08137066e134c29686b9130e04dc0a084a30a59134ec1c8cc12df9128e19b803f0946098c0088a5689470cdc0a0813704ae4e4c4bc820b276d12866a38b95067e345a24cc271070110ae1ae9564825f107409744158316063c10d43bb8dda3bdc0188f4a856b49a4144429f8f120a7c3bc41ff9e9600dc7d141bd8452021a095c6812ade4772051c3cd0a15021e3c0980514a901ee0d2936e80b7522494a405984b6016c12f80590dee167ca88846508522a0427385ed1f421384ab297bf2e0251fc6a7807b09a60b34868407b84be016437b84e700b617b47d0817b08520104bdf808700ba138435f95652e0251fc6a7842b0b3e2a040f88f490d9a074c5a1405bafaa01663a6807b04be028c2738ab300b20f94214805b083e138cbde812b221e44b4891912917ee1694b6f412b80561d7a02dd1371bb5016602c80a30e9a04ac9be405980821d3405184e709c601ec12f8ab3025603cc00d805b00be017402c8a15056a24ec0ff82c9042a11b4239911b222620c40de42b5827e27e48bd9297045a1d9c9cd953883ff01ec12f80f30082028c271805f003628543a684e7156604ac49d82c9051207fc9e3944721f507fe14485fd2236444c0ded11b0e9636b46da8d7b164e370c27c8dba825703cc03c938d077647a414440a380f6097c02080a3083e017c37484e11d02021a051c04102560f9405180592bd6021a095c25f008204ac1f8859f0dd104ae03d8429010a40c481a89e10ebd028e02083e5014611cc09580870a9e1d9cabd8d2f202904ae12f86e90b3e01e409540a38082097c374859f07ca40d405196cb0bda40e40ff86d705f606f433e869c81470f943a6807b04be1ba427090351e9207c4020859f01463e8402e807922260ad40e9842a856b07c4020874d00f6097c374859f09c20f940518fa122263ba40ff8f7c814703cc50a801b014507fe36b8fa102f60f940ff8079177107fe1f2825f0dd206f4020808701e649849128ded045e46040ad8a12837b2a4c32c86cd13f104ae02083f108e65b2a051c0f30a2e10542878ee704161db499094510b760bea03dc1bd0852340403d841f07ce0f9402080f30f2e128c3ad97cb01525caa03dc1bd07ce107c21483e5008203cc27384e300f6028c095965b31ce585c31781ff028658cc05492052e5507fe0de8429083e03cc020812b09ce0f9c271965b2ce6585c05183e5027e0ad4be587772e5504ae0798041037a10a420f83e709ce138c05183e5025603fca3e96972e55028e25091c901fe59c203dc07b024e028c8e441bd808203cc24c85872812501c2b5856d0b3e1e8c3e2812703fe479c09c81910dee2acc4fc8847037a07044f884610bf11f162c394070b3e1e5a3d1c587280e15ac24c87c50f463ae4a8d94212b4e17e46f184608f47161ca03859f09321d343cb84e3280e15ac02080872b4e17e423093c72639161e3d1874d0f8a119424c85f90082021c2c3903a8f471f142398f488b0f11cc2328485205e5e6c3a680f305120eec7d098990f45126624c87c50972544224cc7c50932167c3cb859f0b3258241f585870ed21dcc3a6804104b62acc9309297010e24ecabd82c9178a277c87490eb21ca475486e47f7a64251423f3c20d2f751f16bde80f3008251fc35f956131cd1e5e12f825b0dd11d3602080f30b3a2a444b194032c161d34530827d04b6021c2b895bd094a6434b2a956e8e9b2a44818827d04be258c96e86152c16500c548859d008203ccbea97bd0a9e096c12a87550d7e222c8868ab3003234bc27384e10c863e7c87290e11ed243744fb90b08e7f432c62c44a3af16128c32b865918cd1ba618186e88e7b11b44d446e995661bdc66646df85924e4a366cfa1202a0b347ff45f980be1cfa2fbc6290192464c976828e8ae307fcaf5450b80621624a8b434d83021b54183834d104e20a440787ad0fee506a284c6f7155513f6b599596888f111c404828e89ab3c8c3a68f1689171ce439e40a381464e32204c7670eda1dcc9cc957687bb11c410742a38062162453f42498b4e51dc97894c483df119410741e1ab6e63bcb73972529fe3dd422a93dc82df07840f2821a80c34edc24593750aa2108c03083dd02de13949e58fa104920bd415192011f3d05be8f1855309aa1d9c91f94b1080609d49ba806123c6154c3bd8767247e144c900814507ba199c40884f503de10f408a87970bf205bc6c18a711b1107be9ba840900c2478c26a85530ece48fc28992010422007c09f93df09fa43dc13c81ee89fb4ba480a440980c21544245937504ea20442018c29014e116caa294510436059c28484d505f20bdc900901487bb0f74056848b0aa2108c08593cb00c213f44b1840b0806516cb94937504ea2044124845d021610244ac445d97422f0c5639847177910261648667066e0bd481590351dea11743fe43dd89161544211810b2796018427e89630816100ca2d97290cce4dd413a88112656092416483dd08120bd4a8e90351dea045422ec1790f2d) (q (ReplayFast.packedGroup 6 0x553a4a0d4b50fd11f9618387e52369129e2538469095106be05681ae8d03258c3404893844e224ca4b492981920884960839b124f210c31787c326a9246690a9323051d1ace1cf8a8c8ccb1acc33242bb9af60e6c61b41b182ae06c213bc57b057609da484c0f10a4a249485247199616039c25689dc8e2b1c5438c8b4e920b0694382854091df51fc9be975b1141142e2858c2691a32a9c55242c1a8b20b02460c3852c222b8a45fc5b3290522f62d89482917336fc1a58d788a13199c36a8508916f1bdc4fc48b58e0a4cf2443c3e52ced21de590961690e3097457245e9ab924072166cf310bd20b32432c13f0752378a0ced233244e0672430d2c12bba4ac2355c8ff25c60a3a266c6ab099908f600f823c8b7718a440488df245e16ecb8445eb873e0ab450196c70636010c4f898352755079e12980b703ce03cc0f1813300864f042a987670eca09ec9cc85eb027e0d845588e4d293a53622f5c13f008602dc0f380f303c6154c3b38d01017e096c43084bf0836139c3b2827b273253b4142825d2782077c099836109c62ac422f95290c8630944328d53152a5e9c7f68235155e3fb498b85eb0bce4482432d09f222a450489f911f226644f411990b490c34f0405b81e701e6078c0998043027e4ca47268f7f06c2596cad84847803e249a418c1330456065477c80bb2b1120a69bb92c488fb5cb49d08250889b113425b847c890f437c78a90dd2162439c24390da904f2a8402d407b872201ea411c71b1451203e1ce895e832705640c947fd8d6a50e20ffd2df03fd126638d84988fb71e1c45f47c5845a4dca3d1c0e92559160e1139722805300a45c444d78b06135a399c3550e6503b604680ec8adf1bdc2b742b3873e0aca3cbc1c513b51d361e5942a8a9318e42a4471381e6350a379c0f31e1918fe079863e8da70b2488c45e9859e0b6c7ce42cd9f6a404c1668f308bb33ddc81344d98416085cba6445d87523fca229c43b015a11fa134c5a5262d08c62f48bc7036204545d092c1107a23ac42188750f860e6cbd58ac7046213645e1877f12e225d41348bbd304a11743138021236655aca7b80b10c0a514c2d2925b0df61b4c4ae873484d306c408a85e9178e2e841cd8ac70462136419b8baf12e612ec2ec85df24ba261cc3f97010cce1ad43ed84d3037a09a42298bc08bb32ebc2018bbf0bd22f1c0d8811517424b0441d9215158e136419b8bc30efe2f1429692010d462d7c31488ff096208fc5cb839f137108c62ec8231158d17662f48bc7036204545d092c1107614e45e08811177e13645e1877f178a14b490086a32c862e5c258862916bd08c62f48bc7036204545d78ba12582210c43a85391782136419b8bc312e61e342ec9785276e08c45de82090ae64a7421d89fc83d3199c3bf81e88a030a4cbb244d989b22ebcbc281e089b317a45e381b1022a2e84960884310ea0e6c0f08ac70d8e2f0c3bf8bbd304a11744e5802129fe55ac22ac0b10c0a496a0f0cbc5036204545d785e9178e25cc3898ba1258220fc421888f10721bcc5de8403177e153c2a887650ed208241068a41094a129c21d83f3080a4ac45e0853308aa5af426084d907ce14044bb81e10b86020c21c41e18bd22f1c5d092c1108620e421d92b117822f145df86a3107e23d44b98995250a199c0f084f28de712145d085e9178e2f0c4b88975158e60943794713836204545d785e9178e2f0c4b88975095612ec5638bbd17421bce06586270efe0ec496089cb29fe5cf453688431076171c2e28603016221d424a94530f4a1bec3f6895d0d431a841fc41e98b861bcc2a441b197422b1c0e28bc30bd22f1c3bf822916be03240d88b7307325dcc42187c310ea07a45de982530a6528c94e41e9975e06e625d8d0083632f0c5af8629076208b45d785e9178e1dfc4b983a903622e5c382838f127a201441d826507f25cac34f80ad017602dc4c7845d170e100c38941b187522d7c5e18973036a56ac0038631037206c4b9581e904ca09bc62d9369271e45e443041b992e606d400395ab0c620ea45e18b5f0c5202dc13d97870372292437e958b2ea20ab48bc8b8704c6152c1ae8bc48e271abc5df46f38d3e1bc22f4c5e907561ab61d197608bd31ab45e28ba1178653b408a8b73072e4a9442088df1076485442187c3158e1e1c38f8b5f0c5223fc9178b0727d217a44598c1d0bce0c142e385c50c1a47cc9c246ad8d5a2eba376c01707ed1ab61d189730d03507495d45e98c5203245d0822907622f143c2897112ea48045c3898d271e5e64536854b108620ec04785e90062485447f824100ee16043d2814f2af2081a328c6511b4517cebea820f0be61a0437b84e10b3e490c00b827b11721ab425d921a8d5b007cb64931a8d035f5410795652faa083c2f99701097610a437b84e7083613840cc93c1022a134c8108f9f075a1bcc1c481d31ade11722f9c5f3041e5f522f9c6f70b3e0fc400a868b280e139c0cc93d70d26490c9e09701276e04546a784d3041221ac1d640178b3a1a04548820f12c62a048ff83f10026005c2f993c1022a1ab48e697012aca134c38946ada91e17ce35686810be60e8caa346ad8d022a444b1859d07e2005c00991cd2bb20a0c4b1859d23fe1a0454082d30d591a0699c859d12c65b947b38283050a47fc0f881151e7a4f448a5467d85b6) (ReplayFast.packedGroup 6 0x8ea2fdc6a5132901d603d85b30036240c4388257025a165c4ba825f07e60cf412e85c306723bcc80e902100ea3e7c0bc9825013752842414075a03a02248c5809b07763d1c06d80b30f661bec03a805121261f7484a409d8046004c17c8d010285026e01280230026027404d809f1a0239fc0a182f908f20cee34690148673277438c8b0b01ce189cab5886d11b219043bd854e84771a245be41658a9e15443b38fc880f701ec25586eb0a9d01ee349807a82570ea4144407b8476007c03d85d504ae097c2ef812d0dca1bac19e825d0b2e5be42fa83390256059426a833b09d60fb4ae0939306cf09744b5433b90d213aa0b2c6eb04ba1b942ea96f90d16095c2ef812d067a28c414080b9017e010c36e893b149625ca095c3390dd61b9400f825d0baa5be42fa868b047601ec12f85df067a165c19d8a2706ce4f041d782990256059445d4367825a0a249e0985086771a2c00f85df04ba165c19d84d486731bac372801f04ba1754b7c85f50d1608ec03d825704be177c096859709c2139426a8339067712fc09593c122c60ebc49088d08673120414080bf11a2253c24c89208477175437286eb04ba08ec2fd96f880f701ecbea8281278217542ef86e50dd60cf412e85970b860ce419d801f276e082433f83670e2a27f432b853286cf12ac1c4866706ce2ea45d68b49174e2e8c3bf87030a72189c46d4367887a12ac1c483670c422eda33fc01f025a1b94375867f0f7217d424046218f020f0c42088df27da46a43138b6086cf2f6c9f68b6a8677177c25f4339867a12e4118407b8d265f5449a8a3d04ba4d5c2ea812d067a165c19d93c100f62d0c5bf8b6f12522d5a03dca490b2e04b42ef85d5126a0cec9e082570dba28f45149357067a170c03d822906722fd49f68b58867703cc377407b8bbe095c52486dd067a2e0c37586e50bea17ec49a8a3d14524d5c09685c3175a4f043bf8b49067620d447186690c8201ec310882317250cee9e0843d0f8608c425c833b01960d9a524c0f3249d24d6514825d0baa095c372833d0b2e1a4c5249435126929263498a2904ae177c19e89350dbb17ec12e8597143a2934108930d0db928f651485d504ae177c19e86930dca09742cb9873143a2934a1a82110dba17ec9864a2984ba097c2ef833d0b863bcc51484ab30ee2edc5cf8ac529fe036c5d88231267233449054a2984ba175409686e5067a28a45d48acf16ce03249e28bdb0f0229b448c80ad0c425454144491981924bd45368919107528a62ef833d0b862e7c5628b5d04525b524b5cef312d640824bbc20919d90cf612e89772f7e0cf24f6c30f20610cf619e92670272016a19ed267067915ae3528a16867b177c5148133003e09742cb85d70b56290419e82f904f227b219eca290bbe165c099825d0b56290451e825704be04e432a869d24063b8c11793752f7a59a425590150ad64e44317833c94830bc4aad4a3d9452177c81b825d0b5604cc2cb81390cab1a744908655070528c654785f5264d28a612e94ba90ef12dc43b4a17a9de527ca4b4a118d462652500d5b72dce5c94a7f84bb27b927fe1ca838d155927deaa58b7c93cb35e42568b1693b708a41118ae08eb3189c3ac49bd819626c63139211256d05760ae8fa293531a6429648678c521d663c186408ea35f544ba89e08caf195c433474f874e4c1237ac0d503b118ae8b786f514160a7c93945db8bb6621a1e0c7d3111e23d414ac8932586014c3154027834a0d14111839702960a54a7383c10e9e1d44013807a8cd31d3c3ac86408c571e041d897a32be603d4351858b28de169433488c30f2a21543f6895d11c218ac20049a1aeaa07ca4cec8612c32149497e499b9fbe3bfc83f93592105250e12d89429307248402c46eda0d23bec7d4907120da28d47ee43f793e20e12068c6ed219e340437683f708d603444b184e7219e18748d5859b13060b241ad835d05d60bd4270827d2dba266c3b387690aa2082c1068513094a267418798993201267e5cf8a511729267679e91131401266e37690cf0a9d260ebea97bd0aa2153caad836104161d9cbaf49818b4e44724bac599083a5daa4afc70f0e1a2a6a36cc4b925a11a0e51280928b5f12b48d94579a91222fcbc545618082642229ed41724663f0223dcf9f1dca3e6493c8fac825b258c4ba825d0b2e14f4a1f85610ae616c42d985d50b6a26041429653025a11ac27384e107da143c141827d221a114469783ac88a32d1493a412d850a14f44ba943f0ac217544af868308f6594c4c085b50b6615cc12e8597025a008c228828313c25574178954b295e34bc268c30f202904b61428975287e158434185b30b6216bc2b9853d0b2e04b477384d10db25e0a096c975287e1584341812d09d6097c1428975287e15842da857304ba165c141804904fa0becafe9550825b0504096855104be082c1068578930325d412e813912ef097c0cc468392ea50fc2b085b50ae614f412e859708e211d4233825f04fa25dcb9a868292ef552c88682f100911a0e29e895f12ea50fc2b084750baa594c141843d095609742e18d2f202a408c7a394fd03ae2f94b6a8c1e8ac3520c341856092eb0a0c4ba45bd826616f24bac96312be016c37586e5286e03cc2ea825d0b2e28424b9d39312e307e480a495f8c3a14f24a9c39f10d5253e0f9918d2bce)))) (q (q (ReplayFast.packedGroup 6 0x408403d8597305201d4079833d04ae2904aa58d2e80b701ec19e80c11a5e070c03d85970bc216c403a833d04be095c12e95e7065e287488982930416499402d8a4113720c3c46881e1933e2eea060c1c300f6165c2f085b100ea0cf412f825704ba03041978a1d0416499402d8a4113720d9c1539014838701d403d802504b253b4116805b027e54fcc478de310d24ca49ea955c8183070c12e833d004a097c779807b0956199c2e180c102fe07846df8d7b154618a464941e184ba009412f8ef302fe01ec12c982900ea03cc25585970cce170c28c81e11aea139477341e1942e15ac3ae8aa31a59070e19e825f00f6199c2e1836701832e7c5dc8b852e1e15aa03ac07b0b2e1e8c012825904ae0cf412e85c300ea0be42728b3d00562df481080bd00f6209a05ec4bd140102e6116806080eb01d403d80b929da0ea4116806100b502e612e825700ea579c012833d017212f4118825f00f609744ef896a8173007c12e859700f6095c03a95e7067a009412f82590cce60a45508e6f047634bc1b3407584be09744ac807500f6165c3d18389067a009412f84ab04ae097433385c301722d6c5d58ba9076e078443387830c52136c46e88f50b2a2cf45be40b9817257a455d8acf29f24a2c60e40b9845202e4317845916c602f45b440b98b0e2f640f08a16813b2dbc55e8b570c5e2dea03ac07b0b2e1e8c12b825d167a009400f83ab073e0ea403a84bd00f60cf49008025003e0eac1cf83a900ea12f419e825f04ba408405c8ef280eb0a0403d85970f460cf412f825704ba199cc14954b08a234bc1b38f9f1e8e2eec5ca8b9f03a622d2033c01f309d009699c802480c71a34818402584be007c0318067013a01ec2cb87a3004a095c19e825d06760be4140932b2bf201ec04e8063067a0a0403380752401018e03d80630b2e030404e833905f2019c01283ad04221134014938b073e070a226c25d00f6095caf3844d09c2196c218444d80f60844288897509d50eb62e18667067a01ec031825d0b2e095c06095e720423bcc04e833905f23e7c0bc83ad00ce1e8c01282812656466c944844d0816141c789444d947e10c21d6c95b12ca26142fd896086731e8c34e8279075e595410890d8818309747799021013a01ec19e8281018205e47cf84e7253640747a380db2b6d030604e806300f60cf433380c117b22d4c5ee8bab275e20f447592d317ae08c43ad929a81830274140825d2042019c031807b0b2e1e8c1c48257067a199c2e180c10f06078436d88fb108a4d7403a972483c31a7c1978b4681832d445e98a11175102f63518a1680cf027403d805b05f2165c12e983104ae1e8cc14954b00c60cf421e8d2f00f60cf433385c306ce2ee45cf856b1709018e04e807b00c60ea402d406384be01ec2cb809d0f46009412b806300ce25d427083e909ce560cb3e806b003e200a033c2810139018e04e8281003e10c404e802500c602f40b780671efd02f603d85971ada304a031c0631efe59f204ecd0103c20274079802500f60cf412e859704ae0cec34480c10c6234bcafe80bd2bb1030619e809d01820eb42cb825d00f603cc0f082570676097c09680250b8660a421883f30672566c7e2844d054e0ee460d8c1906961e0c34680bd005a4b9c20390cb1846572c21d84ad136111360129035067a097477a8181046202f497387672bf50ce619c9201089611e21d6c27b01390ceeaad945113ed078604e827b00f603040f0809d04be10c402d85970bc20cf412e8667202a0c3ca75823b06ce010c52091fc83c3027413d807b0b66165c2f0842512c6030404e80f3004a0cf412e901503c248e494a87130c4a2904104895926ea08c20f0d01d2042248434682a71836306434480bd2bf6256423c85192e1613941dc8767095a50cc6118c470736379a060cd0103c2009403d859701e60274022833d04ba03041f2982904ae115a0f0cd0104ba408412f8ef309ce3e7c0bc807b013a011419e866703c20f943ad823a83c30094060409d813a097c03d833d04ba165c11881e120423bcc0bc8d011f3e29042a8854f04121d941c1833a83c30cf40f0809d80f60cf412e8597013a29040f884d120423e7c12f8ef302f211341f283ad169513462cb807b01e6009419e825d04ae11341f283ed3052115eafe8d2e813b11341f284e7013911360968482813b01ec12e82fb00b501d64b192a0804b01d419e825f013a10c41f2802503c301ec12e825702ca480204ec07b04ae009419e825d02ca34ba012c25d067a097c7798075004a008c009809d086213841f281e0813b340499c8075067a097c03d85970cce170c2f085b1013a0d9c5a58b9f177208ec1118a17273e1a8c5d9409d89ce139404e423b96962edc5da8b9f1776088c0df861924a629c20dfd20b176a2e7c5dd81d103a6021a04ec23b0a9e1d942a8820b041206fc03a95911a024ce412e833d04be165c21884eb2d26095c50e918b013a0e1c268423b80ea578c12e833d04be3bcc81080250046004c03d81e10862194411841e1a042139c2a78f9f0ed205e4c73982521da091487a40b99f3e05e4118407584ba01ec4ba85b3025a08ec12f8ef3004a165c03a84570b0a178419e81e1017211320f0d0210046004c0f08d010d1205e40a18f9e847701ec2cb85b300ea0cf412e802508ae095c2c286592a96) (q (ReplayFast.packedGroup 6 0x34413e82831ffe0bf40fc42ab8556009480742ab81a20aac2e1828320263ff47ff82fd0a12402a155c4d10a0a11dc7ce80ad08ea0aac27d450588ea13ec2359001201a00e4aaa88530f7609f494d8fe92b423ffa23bc4772002555442987bb201a074cb17827d1fd111de27d846b08ee138480690051212402223ac4fb08e2400423a8f4508ce4014048858d201a0a0c85e8ffe89f7258c26880172002555442987bb074635c400b90011b4a0a0c13e8fff1fd20e6cb1744d1850a3d1223bc4771e8a074c80643078bbe0c1a247c14702921e7223dc1a5040d115e01c953482df086c0b798f306691136506821a8023004453444138aea16d4a8443d3875e24847d043ad98aa2d6c0898be286cf5a2c62e434da9d23352194c1f927de4f8c194939a86934e4c80a433d87be23dc76c433b921e423a198c2310226045216cd7010d7200949e142a9800a02f4821896305b2139c154885922590b6689584e70551093e2f285a5079616243f680530796471c3c784c507a65f0a002c0bd2086469400290310e5e41aa002c4e7008e093c2ce940307e2138c23582d9225a457c7c59153229e075c2928543115222c449287bb000a548216cc24f008e16741f8846b09c6500c198833b224a40848aa8f8722a2453416c81d70a4a150c45488af238e23b4a3c855b2e4d0cee12780470b3a0fc423584e328060cc4818901d05b21b5433b88ed115e419c835905d31c25562127c4e720e241a4273874b066203cc19d906d0b32138c12786c70daa25d4c1490f521da3b9c247424f89ce093c198874b067641b42718bf71fba19dc473885520ce1fa482897d512e90cee19884e70b861b4437b8dc28663093c7ee84e701a2093c27183310552139c12e84e320d241c4836906731d6191cb54433181a244b4895909b224e448c2c7872b0c8e09748969905225243144cc42a994321412127c2532822139c1548bf7066227e409f8ea104aa138ca869031049e4a7c3a595da849f04fc07983eb181e306cba086b31eea093c2a889770b090aa6363833a817b410c15480bd20d101a602e8069086d0cee7508bc8817b139c12980bd04ae2f22198c4e706610ce62cc85e08663095c37b40bd84a60ce4bde854f0aa234043b3820b017a0cc4a134339af7a138c27382550712095c37b84370a9e154468089e104764ce421e8d7b0ef61d941048dad164e36fc951853325de17c2183c4e70ded0aa682190691fba0aa414184e3234a1b44833906f0c8e266446388d72a7a41aa16ec05f14950aa6154906c856b162483742a9856a0b2417982f905da0adc834825f05523bec80e8fdd069a401a154c25f0b8643f479290a92026000c18382a90d8e25d48a2953130b10aa60c082a90fc90ad6bde825d008e29a40b2854f1a024ce450496cc855303dc271915284ef1384833417d84ee60cc162417182fa05c212cc6e3234255bcb15423b8a9e1f9c2a841d58a9e15443b3966a83870d1c5e741bb86926222060c3af130502f61768c1081731e24315407b83ce591a03ad8fd13a9016e77282dd1e0d009605e81d500f6009412c84e52c42030405c80bd00b6258c03a859705520ad2060c1d509ca03040098011004a016c4b181d50b2e01ec05e807501e60964773850f0fee03cc7ba40c1817207542cb807b017a01d4079802504b213940dd8a1504e63b9a05cc0bd0172075402d896300ea03cc03d802504b2165c13d910b09ca216a05ec0b904760304012805b084e258c03a833d04be01ec12c85c3097a02f4b9289a903860d2caed40b98b86165c12e833d00f6095c012805b0182075411d94ed097a02e45208b3d13be02f211dc05b0bae258c03a80f30b2e08ec907930284770cec02d85d703aa0304012842712c601d4079833d04be01ec12c859714820ce411d86890386161424c82a68477075403d80c1004a016c213825f04b2095c12e823a86730754060802500b6109c03a80f3067a097c03d82590b2e095c12e83388477139411d433b83aa0304012805b084e01d4079833d04be01ec12c859704ae0974a76813f0673139419d823b9de6405c7ea9019203e00d44a041d584ba009412f823b1de63e7c019805b084e258c03a9017204e40542c883e3109e22b4811873103aa151211dc0c1004a016c213896300ea097c03d825904ae09740e1823b1dee3e8c7ed82d721e20754823423b92b208ec7728f0505ae16443f981d51e0108eec3c89590476214c1f1859108263ecc3d582d70f9a559c843423bb0f225643e887af283611ec16b97030235070e815902d2076244477a40c180ea40d402d896300ea0304982807500b6258c060932104ba408403d8257067a070c5be832f0666057c27d41c38d32030612e859700f6095c0608a41167a165c12e833d00f6095c012807500b6258c21380c12042175c0e180f30676146c4ff813f1689070e520902101e60cec4dc98090e2609ec941920081830cf412e859700f6095c810807501e60cec02d80c10d1226e431881c3168a3eb40ea907c83871c6c13893988183165c12e833d00f6408403a80f304ae0cec012805b084e097c17d84eb281a579c9108de312b20a9a02dc25d00b6408403d833d1a5e030412e805b204201ec2cb8075067a095c50e988f29921a644dc830f2069030612e805b204201ec19e80c10d325322060c25d00b6) (ReplayFast.packedGroup 6 0x69c3c0829507364b044218b250f86032c52f91b302d61f1a086c295164a089c3c0871f29fa0f0c42187c3186a20e46d083c701ca01bc20380b10fc2299c2428cd11b724ac44ce853914ba04344fa4407852a1e0438f94fd164a368496b8407019636aa14ac4a50e3e44bc25582270f0253f41e1883f11ea223c3e9884514ce29ac4088db32faa36fc45c8294894b12ac11387810e3e53f41e18843107230d405684a51b724ac44ce843b0c0211fc6d044a589562c9406d84a52faa36fa252c71f29fa24bc4088db2880f1c7c668912e83d7042c0b581ea8643511c23f41e19ee618ec7b841db82961aa41fc864f06390466a3694c6814708cc051410783c22d2a079c63b30d500b623c8483013e13ccb6c84e92b4600b4203883280b303cc81d84a500b23bd481a80f32076034480a81810b3a11c44b191ff23b606641699899169503ce0ed9033020e03cc2738fa101e240d402c8ef502f200cc2cf903706422a047a4989909a2046423287c9124a40ba190c10701e6009481c858909ce3e840ed9033206a016477a90310c760914816950d00b23bd40199039206a111c7eb40f383b640cc083860101e640f419090370e961cac53984b50b3207bc81785670a4a168c5138dbc896b40f481b872b03b640d408386010e9640cc32390392f4e34ec6e188e90dee1e544cc850486430c8481c903d020e180481b874b0e565f54bde825d296e4052190d031207a041c300863b206e1d2c3958dc083b7076c2718fa083b7041c81a80591dea042c0bc84e1207a40dc0ed83211e91076e0ed85068643180439581d30e9607c461c41db820e009481e88692b1a46b481b872b2f7a2eea083c1071e9213ec81c8589206a016477a81db206262ac31d82a31fae12d443f88c92f8a094c80a41db820e3d2481b84fb0c0240d420d902d07ca134427384e3207a5e9c3a590330e5613dc6ef8a9d1ba9041e27d8509083640b481c8589206a016477a810709ce138cbd387072065041e81a80591dea3e84083903d09c209148194107a07240d42c480591dea3e840198879202a40dc33386d10e5628d448784ed1fae3ffc08386630642269c13d81db0592137c33b84f52fae239a284d03500b23bd428483e509ce3e840bc97bd04611426818903709f640e431d8601207a1d2c1f286ce8a0f40f481c903500b23bd47d086e9146a14161298fd689f740d42139031083a0f943a897d52f7a135e11d875e89a302b40f88888894b06fc818449f8abe521a243c3e5046111de0bc8fa088eb0bf455988b687ef007c01e827b07ed11ae03f822f00f24952223c1790b950fb62cf87a2878f032464841eb815a03540f5819f040d0c361118792859708a40648927078506b61db844681af0ec416598ad01ae0d2c3c28bbb158a06b45ca8705127a20ec5ae921505660cdc0648bb70c521d5c1fc823f0d46579c5d941adb15a035c1a58bb7315a0cdc15982cb01ae0d2c56294c92c1e29d45d986a317761e141d884ad0c5257645d88cd1176a1c0c1fc883b25824de45a540d781ae2c9a0b6d0c91b75035e1658dc3315a576406b838905760e3c1168d0f1ab5035ec568bb92bb20b2c6e18781044e532425582b3066e0f0c41d917d19a236ec38180d7257e15543b396451ab606b424f80c914e9035e6dd8dc30f02089c1e1883b076230dc89881a70a72035c52f816d088104d618789b90496007c09a42cb8596499cc3842cb8596499c25595d92992007c15987b92686082c18686110c2e247a186d4c9003e0acc23c844b123e1a5cbac42cb895645f49df834b176e12b45d842c1815a16ea159d7e505665c1455442b3a13a0accc568d2e8567290c15982cb01920b0460592c110861f0c1cd8229066e0394036862f2e2d0b2e8c38c92856731e46bc82b3058334bc0998aa9078e5f92159c6291af61e0c68e86a514862aa49a98219183e0b2c6a3839f05664274bf282c1061a35da160c703034e0b02186cd5703821c7466882650a6a35cc21d89e52ead0b2e9a98d2f148634746bd86a50f0618a410c8c1f034a0b043828d7d15520cdcb9d42c1819210042a0880d061a23fa159c6ad155108661108229183d06fe0df821907da005a10cc2830b3a09f425589632f7a343410c825f0d7e095402c830f1a36230210cc2830b3a09f44b183f108d61d5425597d52f7a185468694031ece007c0688475141e086423b812d29123a84165910d0da60b04bbc94110565086600f8d2f068e0864bbc44778956121cc5b839b320111d606897b5117e098a235c4ab12c616741f897d52f7a500c7b3801f01a229142b0857904fa098c2df9427256a0064c30965485970274165859d23fe11ac23a80471a0262b42a8854f2ef224ec0a1820d0ece00a4c86447581a211d204ec09d037f187400b409d92c60a0c068809d05fe0b2ca0181f117f64fbcc4c409d92c6027499c809d0d0a1ce4270801f0b3a11c4be384bf00264994ab78209041a14ccc1d85b709510276a0182cb01a206fc2558d9115220664141849905f607c449088d1013906febea859d04fa3d9c27094030cce0b2c068828305f607c44f4869d09ae5ef42a8854f087a248406083d3041a1da43e788d1037e1294c804475850626d2165c47501a20b2c14186cc88eb139c23a42d18d9a0b2e1658f9f05a23ff223ac0d12a010aae4b182ab0746))) (q (ReplayFast.packedGroup 6 0x258c040801f03e61f1c276408181a237b4a3f401f92c603440709701025a007c1ee8611050614bc1268081037e16742b796e50a9a2542040c0d101c25c0409683dd045a007c308827d050614bcae296b7058a53ac45580808a5f038400f80d12e02184414186bd003e093429746118cb24e1c11c85730a5d0f7606880e12e020f7432c9265270d0f7606883dd033a007c09680e12e02093414186112b8a1af638698168c230a0c29780d1299215aeb14901487bb095400fc12d01a2038400f83dd0aa61d9c19992c502c6098c9be92dd09e50f7609683dd2b8a0344070820904160834199876d04c651d4162827d05060e121eed26501a2082c19986bd07b9007e09680d101c25c0432c9387267212fc00f83dd8d8214ba096c0d101c25c04096878b24ca18442b583dd041608e4199412d81a20384b8096f5025a3404bde816508ce198c126801888cf13a460884ec825b034409643dd81a2153c096c47108ce12e443e97a081c3034416c80d1290622f4c1485b50666082c07092652ac50386a4180d10b6a059445f80e1025a0f7423397a08f9b03440df84710add020604089f9162a37dc8b886d522d11f2602c902a8f8f00941314007ac72001c25a47b384b6199c12f87b30216288c37b940513f11ece12f8bc880f75b6cc4880ff00f51eae1db80c9087d12ce01284f280e7036c039888109651e4ec5f90208f1f12f41f2847887230e443a584e5264253b408a8ce524ce08c434592651b46082c6b88513319d0e4698294ed022a33941c88fa102261dd693382308723045467283911aa91d762bf957d086917069b885c08eb718a448c415db0f205722f8c5ff0be11d568e08912853f2094200401f803e0a7a016c01f005911ae00f846a82fb007c0be473f803e483238dc01f2511096600f82588e2b007ca704681803e1a0205cc01f01711c4e00f895e8d0f007c3434711803e5cda2f5c01f0bd51bee00f873e8ae3007c2b84299803e0a62377c01f12a91bae00f97508b83007c2e046e9803e4412372c01f24c50c9e00f83268dc7007cb7846dd803e5bba367c01f10ed1b3600f92248d67007caaf46ad803e3e5234bc01f13e119fe00f8ee68cb7007c8e64657803e59c2327c01f148d18c600f8f7e8c57007c87b4625803e4432310c01f1715186e00f8a2c8c2f007cc2f460b803e596a2fdc01f236117d600f974e8be3007c3ba45e1803e3dd22e5c01f145516ee00f8e7e8b6f007cb7b4597803e48b22cac01f1429161600f95fc8af3007cc30456b803e43022b0c01f1be1156e00f90cc8aab007c4c44545803e50722a1c01f30d9006600f80188a5f007cb0e4511803e586a287c01f151d142600f934e8a0f007c99a4505803e573a27dc01f1a9513d600f962289e3007c4c744df803e55ba268c01f233112d600f8584894b3f3c7c981d322d5122e1c4981f061d11ee17a9450837762241a281ba88c763fc289444f876611ea086c10d2175101e175955a878f139c2f643c18bea118c25c96ea848f00ec123429f8b364e1cab7848a852b41647f2907911aa404210fcac50a322c8a10cc589207506569ae83bd04522c9a0a2c2250432055c5cf410d804a1112005cda1032a36fc0a28c351af204346e092672d5e488c4218bb70f16088c0058db9034e5a541d887b9164a153c25584b9043e36ac0658a6d040e02b40a6814b2e0a18742408db31a5a3e2449d936b140a34fa10fc1951b7e051461a8d79021a370493396af2446210c3e18bb70446002c6dc81a72d2a0ec45338a6b095612e46d580cb236629b41038071015e05ac0b9848f0c3a234c3058fce821b35e40a28c35044606546df800b1b7214e4086839b25822edc04388430cce19b441c8ceb2c3204e4a6f4145964a06546df8d7902ae2edc11396af292e210c3e18d01095605148d9821f1b5505165358a67032a36fc6bc8157176e5abc68084ab044e525c421800b1b720714b4a83b100e201bc0a281731b4212e46d580cb14da081c04681ab29f505166808145043f12e46d0414582ae2edc5358a67032a36fc6bc94ed1b825abc0e68db31a0212ac1139497108621d41169695076236ac0658a6d03d630140a293d507e627ec64841cd844e0f04a4b4195a782002c6dc97bf176e35e40ca8dc1021b087c0868daa832b007c3458da10172034495d94d109b9002e6d08b2519a236ac06583c7186a08840ca8dc11af253f43c092c1039a210c93097bd315a1f0c43a876525ae46cc056806d00160a5421d8535090214bc271923a8017034430d8f79001506560ca861d1cf906564088db3003e0e240ca8dc10e221ee4933840725761a2c068916f053d101e5db814d1af236fcb5796950a3203d42c18c050cce20fc085965909e106561c48b25078e30d41108cd11b56032c38f8d7907621e04bb9884310761f0c43a81cd045e62b48d9806d080e35641d781a5027211040a28194880f4a9c21d8295a63232420e6cb25078e35e43c0977310861f0c1d88c35044233446d580cb102236cc5338a6b003e2edc252814d052a101c36397d5276e081c8d980af016208240d281a1039a01bc3c792031ab2212446192a72682173c232844f2c36450a1e3cb25102236cca768157278237041e38389094b36fc3be8bb7044a299c5358d792d5e5dcc1e0c83f108a0f021e3c0bf2689087e61a821f0a72) (q (ReplayFast.packedGroup 6 0x24547114111812a082493240c78eea02566b880c7022a06c40a88d87011a36040a68b19044a36146c4877d0d4628dc51d8d01095612ec6bf80cb0c4e04442b58095076e31ea088c22d163204fc1d08d4907661c1425885410f7a067cb6780e2818f35c4b8981c51b0a05446c38d890efa02346c086a314762c640d1856b1e52517c0d495491a3e52ac1da81551bd635241a18d832cd2069c38192cf14ca07dc39b8111022e02bc31e8907121624342e28821040e1eac06393a686874b2486497bd254e12ec30741f78efa1c0c29c8735120e240447a83f90c6a1b6a0d4d713046214b4ae341a392c636240a88d87011a59ec1189725034631ec0468d81029a5c4c3be86a316320edc0648629120a35241cf81a90a8211bc0d383431b06590c68f41a98e4e1c9489a41a3811a0544b92908082a335c43c685df02a215a42b9855b0d16053c1ae9297022a2c641af8231044a36242b58667066e1ad42ba808d1b02114468f86af02aa0ed451b8a3b1b0a5b4c3cb8d83276e5f54bc28209095635fc065862718f600040d186fd0e0a1de429a8d490c1e5154b4341a38c4e15941e884db0a7e21d40d185890c064c420a8d3c11ae205440fb823108a2177c21586812da61a046c481150ad6044c28293b70cce143c34782090f2e360c964873f30b613941e94151af0a35c20a7c5d50d6a1be2046cd71011a478c260936b07e6100c6bf814f022a2c6440882751b063624b0c88a510e655ac6c2414f811a4dac68092970ed21d940ab822d02ce35c44b180611f8e102c21084f3027e04f43188555310216842a1408d946e28ec58c8d1f18f603240a781c502ae53b40d88d89044a052c6b884031afe3464b69862d02a2361c90086a50ee20904408857b1b061ef438180e301ca13240468031035253ea0a8d3c1029f36140a7904f1a31053e0a782751ae1053e08a814f102204546c181a72cd21adc58c8c7b0192347cb27856b1e5214c4bdf8230829f361c2cd8d1f0d4a5b4c6c48c7b0c520ed4381855908021f040a7856f1ae1053e58c80cb076a28dc51d9713034e16bc071843f099600c40578151029d166e4088d828af720446c18d851a3e0ed49e094ed1b0e3624b6986a50e060fe46b886270adf100c6bf41a9835206ac6a48df31b05158614089aa834355e44d980c9034103b60b5811301da11020d0c1a503421aaa0a7c14f0b010a962f3808f006201dc2c087a50f5246fc3f680b5054a09b2282c78d276e082428285df2d465bfcb0485610ade5d24435456f8ad65d244ea45618f1a177c37886b50dee4984b0496ff302a4edc10497d52f0a24ec55f841912761bdcb5185050ad6096c43584352a1e1584b34450592c614acbc685052dad15ae66b856b19c61e2cafd8cd48ad733542b78bf90af614e466e881119b62bec66f856b095a335c25e80dd2b3227e45b7851920d115ee57d8cdf0ad612b466b8cd5097a41aa2b7ccd72d5a33522b5c56b095634042bd89f90ad6336466b8cd119ba33545fc98ad12562dbc671856f0a7241f22bdd3570ad733642b5978519a915ae66c89f919aa15ac5b7856f097641a22b7c5190806336a2b5c66f19a90e0e43583828ac3083c27180472d46186a2aecf571eb63ccc76a8a351e8514f629780190d161e24939978d0de21c3438785108a5f0eac295c52b0d1603443a5452b8d161e24389874689f31e1c3ad44f580e251a20d6c52b0359056e0ad882885ab57ac16a4007873e001a09dc0bb027511d61a5889288a30d5c50f403f807e4d7a1eec0d105110c5e1a885ea85571cf4850414584520512040c1e7062d01961559010803f0b2400c401b8b3a2a440328963003e010412f80d1010255941ec81bf000a153c3b396cb0036017c27a931f0eca15441048535244213b4142957b1a025ef422887a31e790e8e1cd87b680031aa40004381af6a23321a4c7390c650b3e1678922865309ec27c42d583261b7208fc2d5023d0b0e394867485330b248b040ed806e03b211cd83d1de507e62c89636825b0d1430940e1af7e0ce204ec4b90a9d015631f8920803f0f640df809d08e2001200cc0190102258c00f80d1050645ec13e85c30c02002c66a8c5715fa038402a408192c60a0c040827d003e0064068847501c30e8c0fc401184a20044b96408181a2006400f950080330e8c00c896301c20acc0404019804a0344c3f9243025a1e343fe8653003104b69e0859b0c3e17bc00f93cd05060e0449080d12b8a1574222896328165174b7280e1025a1f1ca0b856b272607dc2b884a8825b094400d86cd0691038606880e12b8a5b842ae970081c3007c068859b12c618548fb856104164edca64808192c6007c068827d050625c200fc0d1003e020416182bf1a9e19740968963278608e413e80e10506084c104825524660ca47dd4239825a007c04082c30aea034411c822f08f903862b6857501c104b600f8081058615d42b6827d057e353c14186f3025a07cc2334239803e02046a781f329da119a096c01f01020b0c32e856d0af615d46a782bf03e603442fa8963278608bca41853d04c61acc2b6827d05062302070c28304fa2b8a040c0d1003e0204070801d04a25134b4485750b6a09f430e82831ef61d9414c90af0f9a2cea070c08104ae020400e801f01a2295c4b180152f5a0074a2482392d6d020607f80d10206) (ReplayFast.packedGroup 6 0x32540648757021e11020c3c4b91a0103e607c8b29001635f44c6883b242a210c11283a9073e30e46ae8c9501921d5c227810f847e052c0a68d312bce36da07ccb29001635f44c6883b0762024c11280f91de605cc0878c39092636bc64a811f819211040d38dbd19a23692087c11f1652089404980f91de605e40b983a5021d047e5948225012603e4779816902f205cc0878f9f1afa047c9f793791b49047e594800b030e30e42498daf023e3da413d968e823f2ca406d811f21bd061e0c3800a821f2ca40058d7d131a210c3c38d5d27c6126c0878c38830f1e1c594810f9a02325425582ca81f333bc594800b1afa263442187c3044a01b42d78daf01f24f8c08781131872340408fc4b91b49043e0b48f9f11de405207cc16928fe33bc07c8f9f11424df411681b5243903e60b4810b022630e411681b5250e4874a8d4093a04203440498b29044a002c6be8787131a33e4237883f108636dc3e987c31b4a061c10080df015a096c25584831e5a1d4431d8f2a812735f464a8b2900de29dc539800b0f0e263441f888f11ea03e4164810f1b86047c6db80f508ea053404993b32f46191c2498576823f043c6e180f9001632543148b29131a20ec90a88ff047e20fc47a88210f0e03241db8071044a20440d58dbd1a62255c0a595f50fbe3014220858b034e047a0d5c3512bcd043e25780f9801632543148b29131a20ec90a88ff107e20849c78787076e089453b8a7309862a8cb9785890b4e179c07c86c70e12076c98b40f980162ca464a938f044a18a4261972f0bce263441d921511fe2a8c2d385890192210c3e180e3011e33bc11f883d107e1e1c037807114ee29cc6e18a390d0634c4a5f8db70fea469c408960d0f3a123c3f78dbd0526043c0d584c701f1130e6778b290016263442187e1107e1f4c25580db09860e24add8d011871130e25597d51a363694c5b8cef001632543148b29131a20ec90a88ff047e4e3c132883f0f0e089453b8a731b8628e43418d311b6e46bcc3a809c895f0d74810449f9166325224dc7e1034a1bd4227446f844e0f1441f87d3268e5e62221c34b0a32053407a93b32a062a5a21fc1571bbe02341188b351bba089c1a581b91b9a2f3478493f307e6170c21a43f5806a0f4e8f5855f151107a6a7b81e910750f466a6800a878f3c0c31d8f04876b04bc4ba43a182f22d2a1a1c72d20710c66064822509fd03661ef884d119e214c3dd8849237e163ca9d8457180e4fecbdc80d92c7d0a6e2d380510e2e173214bc5ff0969096611693648437134419640c581920314aca42058cfa423a0fbc2c9251901deb1880768397204456541c3895e48a20ddc1bb3112070c5d141ada04e00e424f8a84807300e47a341a9859224ea0d1c2c91141066e16496468013405c7798159203a00240cd825f00361764005419b87ca021420f86c72042097ca14902109c2578c26b40cf87ca376a004c0cf1de6056400490212036097c812980d1186467c42a825f00361764005841f2032066c2f38feb00fa010412a8fd5132e1fa4a8c8305203e121413c96272cdd066e12f946b2049002612f801b0bca17648128589033610ec78d90190b4a0a6c2e488631186110c42a800911c1066e20f800a82b33bcc12f8429078e17b402090210dee05642328f0f0ba2138c2ca818ba04a40a480c8945203d0566779825f078e09542f680cf204a40a48118fd5203608cc2d385672525045e1648d4e819f033c77941118d7e017c02084e709c2167c92295eb1d020964c8640cf8036409a045c1d3006e4fea027c70523c101360c88337014a10e421a84ab09760fcc088804f16562c6459886270062055c08a816904465c344218875092a022c02689a2809f04440188191014a10d41f98157022a0cdc06c80af019e0234784833702d20d7c1ad8355009d033e04680a5032210e425d8dc902ae045408880cf12c60cdc4c6883b105a29f453c80d502d20d546999729192e294c9c7824304820a92027ca83150e33dc6ed8d37292e1a9441f882121aa16040278051274d04460528157022a064421c84bb019e094c0c8833706b60234b899493072e0ef441f881b1dee0cdc08583df10960b943ca8eed1dfe63ac78140cf84a60644052825d12c605a47828fe500a25ca44b3904a818f174c04040a582720294063818b021633940ab8115045e499c93097bd0a5204443b280cf03820d54a2040cf8436126c29a40c786be02969338157022a08bc052819b02b25ef425f81392b3a042c10297bf24c21d943b48ce50222031c06741119b4a2c7c6d183191b3d029605291e7032208bc2b88528814b0644109846b014a1acc4e18157027200641449267075d031ebde81372be21882046cd71012a24ac04a94ed022a02346c081511b0e031c28c814d022222543eb82970ad6224446f88730f8222344518d850f065c4c38f8a3714762c646bf8d19019616bc94e956b2f4a1d64071807107ea18042f285c7015a02bc97591f90c1a0eac465972b1cfa1f242628c7b04ca360c0e581d7035904460a88d871b0a1e0c0468d81018e053428c8169012a53b408a97130d4628ec58c92192766130408891d31b06069c2618d71125635fc68c89630196189c1fa811703464d6c293854083473b0c2928ea8822f189c0658783087602a490d89bd26b639d42e383b71d92))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c25f82750a8a35a4107841b07ce1ba4327823f04a609345be9021022a023411887d527ba01ecb734023a6721e2c3dc84b9031a008c30e976305021b120c6c7b909e65d8c99c84b90f72499c3c594ed0c3a0eacb238f890d890626a4b970d1bb505ee0a687d312fa044c67241718a721c2c1d996252596191c33c88e7237e220c31187ed11e24c049a6882f01e213341fd411d8566044490080cf097a03ca088d201097a0f9494d920081e7146c08888fd01e504464b180bf06425caa079c1110e0a039c3bf80f3087a2d144ff81a507ca3bd45be80e70c522c2c06483b7066e10cc81880250e32036c181840302e2042c3ec81d902371f8c20040f392c6039cb569339168a27fc818825f207218ec81d40cf96fa039c15984bd019e0acc5be85dd0bae03ca088caad17223512081c62f175503ce00382b304124dd490040cf818a2c2c680843d12c610e4af7842f00da020c03e83f30d2e001c202871924d62772062c3e5240102ce23c8509090500de279959f0dee022c21480cf006e3ea40bd80852a9900deacf86f70116258c01b8205018a3ec416d908c806f033cacf89631ac21bdc04589f9060603cc8458fb11cbe42340bd8279280a14847fc8f57112e227c44d88990bce023c01b91bf0fa21eec46788e90c1a09ac08e811b129602cc30486790e521c8431480c901d6073c32240f393f2022c4b180c51f6605eca0285211eb2227c3e8811b03a6421a067c4292b3e258c37b908120fe41a4062c63b019d02d612f9024811701b400481031f3e00ec8108963204e16441f18849109621543ca808504aa097c7ea90250b4e03cc926901d084640643d38519097a08c2027c8cf0b2200ec2f3879123ea022ca3380b52896140c3068639039e0314027410380da0024081859120420444211842d203240942d283db102a2124a14885509ca407c3f482551fa904460368009020616444b183db10961e5412a825f1faa40942ec97f68207258c81341018d2e0e1a04fc979266e040ca9496c280f734d4249405f859214b202ec96326720a0c2a88d010a9e08243b2827d070a27b201ed40d09d1006e068828307b20a1400d800509aa06646808f3d16950036834825f20da003436b81de801b00340809042801b00f4142906f056a41a4835805d20ba017c2709067001a414412d8110801b52f400688c280bf41ac82e9069083e4144a5e88c3001a09da02ed069050a0ad401e859f08da027c3da841f09c24144155906708be1694a5e84f7090a3794461403d835641c403d9069007a01749be805f084a41b43688101902a169c12a8fdc80bf0f6412f842e80bb01ec080906720d241c42c9805d00be3f7482889490fd100f6080906720d201ec01e8169032206340c4968520e2407436a86470b260f6c42788d7113a19e428f85e905ba4142080c101036a06340c496850e2906d608081b52d72076c0efc25b2039076e83582c920d201ec83886d503b608549be8c0f00ba3f7416780df200e1cbc176903083b741ac4b1906f0e5634e4c3441b583c6077c90e86ea80f741c482182a9017a0014142825f083e3584834906d20a21b44a5e88c711ae19dc1648bf7032201ea0d5d0710f663ea20b9c34b0461055617386ba826b00c4028925931d5047e1f28b30821f0f946ee40df81262eecbdf8093177635f4087811f01be002c3c381571652370c159834719de325416583890269047e25592d101ad043e0498bbb315a35f4594800b01262eec08794ff1b5e0dbc6d2410f9b4a170c06f8d7d01262eec0ab8c391652002c0878dc306b2111436c8d311b6e36bc0aa8492821f037c0498bbb021e33bc08f806d2e69047e6be8b290016263442187c3093d043e0058d7d1652263442187c3107e206c06f80931776055c61c82212ece047c6db810f1a625ef40ce84b900da16bc6d7411f935e408408586d105c9043e6be80931776055c61c8b290016055424997bd097236ba06fcc951afa2ca40058337131a20ec90a80931776055c314938f11fe0d7c1aa835b1b8634c49f782430482037c2e38d7d01262eec0ab8c3914ee2ca4539800b315a03e641d882d10861f0c4599307054a4b5206fccef1b86002c3148d7d1652024c5dd98ad139d024e04981691afa52dcb4c83450d72593c67740939652002c6be898d1082237c42187c30f0e03e404983571a62052c64a938f021e357406f98b71b5e22cc98393e9092613d2087c0f901260d5c6988d7d06ba33bc3c68027252e30e206fc00b192a18a40498d7d0f0e03e40688b2901be30e4c3b83a50956246206fc00b165235f464a80f901260d5c698814b131a20ec11283b1023d024e594800b1afa263441f882101f208940b48dc3012634c41b0814b2bea4ea464a8b290016263441d8787076218a4064938f0a961104132836b0dfa067cb718d5c8127024c28c8db7102236f4594800b1afa263441d921510861f0c1d880f901a208941a886c323c64dac01483f31e1236bcc6a8f81192a03243ab823f235e583406f81730882067c0d38c39045a1baca9540df9652032445980df095602b46d2847f09060fac225962c81f32ca40058d7d131a210c42087c301f2043c64a8d0d05824c1a087c00b1afa1e1c0498b291872043cc5b8daf092605cc4e5410f9b4a30e4594800b1afa263441d9215076208946688dbd034e) (q (ReplayFast.packedGroup 6 0x4fba0aac15516e2278c4f3801319de03a40058787034200a40d59773034a4fba0d5c0cb0c4e1e1c11483b1108620ec42087c310ea237c2d784952f4a01bc2d286050c064c5c2e686ff11860fe442a86a707fd055607497bf13f103a60d0800b005208a400980e902aa278c6738627019606ac0b4815717f64fbc96094f700425dd442180b1015e1f0c41c88750b5e4adc24a94530f4a471c1278539216d06ae0d080e919ce032c005862713c6279c0aa86c70f0e00a411483b129922dc44c689cb15463c24b978741107e210c41d807100de171c2e28603111e21d495b809108864fdc42b895d0d421fba0aac01301bd03a600980df01d20dbc67240e9803205546728cd1097203a4674415596e2278c4f3800b0f0e06840d597731082237c41d882d242a210c3e18029036a332c3828c570c52219c9f488b325b6201447f84b10b8e180c037815506e506d65b8800b034206ac014836318ae1e1cbb9884111be20ec90a88430f864fa445992db09ea48ba0d5c01307362fec0d2d3e326f233920d0cafd03421e34afd8afe834306840d58abc834306944fc8b0500262c243bf8169003215acaf483b1036a068456b8adb091a14e441f883b160623d44088b010a321a8cbd193a30a9244e20ddc93924a106d60d089f9034a15ac1c48583107e223c0098b0915ae0ebc29c8b03102259e458041a5834206940d5cafd2b322bfa0d2c56b00262b6c56b89f9157a57a40d28afd15fe05ee25e817a834b2bf40098b09091a210c3f08067204205e428c8a5d1602204458141a195fa5ab457f41918c9a2452016c025005906369218025141505ee1f298be82ef18a41148787078647449f6883b0b121c241c941598e0a06941d9815906220c2c103965682b31c141d98401007e20dc18493bc82ab23fc028808f00620682033c08b1de500fe1108904805300a49ab89f8805300a457e84ab0052019c01f8b010d8e62b41f28abd2bd214643c9406780522bfa01fc0290956004c58486c72f7a20442b595e91a022c0c2a7855115ae1d9c1058462805305dc0aa8029007e15aa014c17702b2004c2568783095633442b582291a1a5ef41f2801904764abc1f9802d015a199c014806708ea30049388d0880cf30245a18a6516fd00a6014806722b634120bbc159095a33f467897770d8e56642b58b750376146407a814d152e199c4434159802612b425581592eee340c678856b1a022ffc0bb881119fd05de00c9271035e21820acc40302ab33946688ce90ad6004c06f8ce5003212ac6868bfb01d349c4229886080f733445ba8519102233f2033cce919fe2de420185191a0900fe9ab84ad095633946788403007e5ef4c77403f99ca4d5c4fc801319f6343408a8f29095a33c42018cf3258220fc47a884310721a8c41d801904520ec4255803f133a44e467a8281075e3e4c9e397bd094a036cb5c8f04807f18ec31b853a805f462cb048abe80530d1c1a58b78802f069c2a340138f16499c00b86990d16004cafd852d0026499410e827512561e2cafd80170d161a64333926729da1c7c08a808d0462062441f881b005204b4679402981ea05346ed8b330926372a011cdd11b8a3c24596401589fa3f92009c029002e1a64009868b24ce14b4a7680150f161c7c00c874f0d1a008c12f803e80471a64345852d00cd00560098029002e1a54345869924ce4ce4a7684e723b6501c08a82310a5a35bc0ac8f9f03a605da009c0170d0a1a5499c8029097e137c34586990cce499c3c594ed01a21d3c01791db248a13842a98361002600548f1820b064e0d24162833526061a7c1c482310ca2008a017c0d10e9e005c3428695267200a425f84df0d161a64933878b29da0d843468327005e0e4419b81152f5602341de884111be1a2c1b08667095603a4143960d0d3e008cb739695232d00be00b86850d2a4ce401484bf09be1e2c34592670d320d84193830501a253b412e97290e3e096c017807b02aa09e40bd4155802e1a6401480d1072100be01783bb02ba51f40a1407b890a5ee446591c72886179c0aa8913092e4102014c0170d2a1a1434586990cce499c99c84ab0f1653b438f87b9097218749dd802500f6096c1b0972904a600a49b585c1050209e41dd8361060a0cdc21e800b2ef605ec0aa972f0ad653a46ba8d7b2e7e2e7a0bdceef1fa23fe427e8fee82ab179cbdc8913119640fc4098fd880f7005c01293bb0c3a1ee4345869924ce1e2ca76871f182a532401f8067804a1c7c13190150e760a042dc83bb00ce178c80b8913204d00fe036803f00124054b948f9f00760a0413c8feb1e8e27cca4c902680535ed48d795850701008e21e8115046214b404683bd293620fc0bd8dd2802f00a400c9339004600a43c583ab12c612fc00b981919c21e7c4d685530cbe082c9cb40298f161d0c386870f0052144426e40298f16154c106820b267201ec25d87430e1a1c3c3a597590e9e55a493990d70046499ca76828104f206340148d69041e064424b86bf04c626dc0aa846680531e2c2a9820d0416082499c926724e61c7c28a91af081a103c014849716fa0d8432780ab25f200bc1f790170eaa409a0c6c253031a06ac28a840f1fa609420d5d2b5032312a423086911f1213b20c6c569099e16fcaff8691095101ee3c587430e1a1d2c1c4975921ae008c933933929da) (ReplayFast.packedGroup 6 0x1ccc2cb800d04f21b4a00dd2b9097221a40f784ab0026166427180e1017260a433f825d09ce006c02383d90b8604bc1598a1d0b0a189410b96c504f20ca418787c8825f002c06f977b0c321fc48d4838911ba239447a8845032a35ec5cf97a31ae902e612e97bf09ce4ae40238a0b017209349e093b7001a304414c820910d50386273859909c625d409780e10cae4ae400d825d0306282c332851108961242070c5b301c225d412793c11821093e4ba824d89c64ae43c6809d076a4edc105820d04be09342f0825700d50936bea886903de16649db820d0412139c055878d04ba09cc37741db83b62fda120c5df04ba0b649c9421d979a2cd210ac4092a6d005682580152115083e144866108126122102d8d3127508067ed896683d3101c32a41e3827200320efc1ab29fd077631d8f1c83b702f451141d981b60f1a0b1c15f02c61bacac441d3873e00320e7c7032c32490426086672171072e31391a8837f0ea400640eb88ba003206ac0d5088205ac075866a837755f420c4147828e1d320dac0f10b0106be1ad800c834b413480b41a18d2600320c1c2fd22f600320b0c13f00190556102902681db1784006401b88e206fc00d40e985f60b4400640cdad92143a04bc2ff059a0032043ccb7197231cc6f58c6480f729ec038c303001901761798744805b08c404b970515a62b0c567802d087a01ec02e8acd00e22ae4bea878d095612e4564862707360ec4043409780e22b0c1d8802d087a01ec02e8acd15722b3c006839700265f543c68ad3095612e45648627010f4bf404381e9258101c65678ac30f0e00b455c805d159a2b4404b800d2bd259841d18070812f025cb828ad2812f2b44561802d00ba2b3455c83a3258101ee02e8acd005a2ae429c807180262b4a02ec05d005a2ae40098ad3012e00341ce807b0956204456597d5158610f4af48ad10cda1a8c11894ad043e0064038405d805a2ae40098ad315762b0c02e92c1158220ec11894eb242a334413293131591025e0098ad3005a2ae456192c11076485455d805d1582355c132931315923344118405d80262b4c0168ab915864b0403d8acf157618a402e935715a101ee567801315a61dfc55d86290a4600b455c8933126e01ec0068ac3087a0e6c96092d527da210c41d86050c0621d490a882d0462334456480cd26264c6413280971aae4c4456086ff096219341b8407b805a2ae40098ad3073a2b3c55d86290a4624cc49b8ac3087a4b0496a93ed108620ec302860310ea4854416823119a22b240669313263210ec04b92a726222b0414e93bc80e30a04950405d90762b3c3bf84b10d46072a016c22d04624dd45624029aa3e08b437193d51a02102c20784be801b15ac01681af005203a40768071097a01741f2964b090600940069894805b06d40d281612cba27e40d081af005203a40768071097a017441f87d30f0e05a40aa822902163e240c181852bf60f94036876725de568c21c843100f61c6c01641b5834a0584b2e81a1035e00a407480ed00e212f402e8787040229b405692a082c303a407680dd00e103b60d78787034206940aa80e900262634bb9965d067e11445fa407182aa045442181cf037606940da965d13f2210446f8875107e223c41d81a1035e00a40b4815501d208a41d889eb13de074c678949301960084c23956b0eb201b4038806f0c0a180c05783f30b4a170c0768443086e10d46798fc707d205840a1848883a703a40da81a502d206bc0e7965d13f220fc47a883b00321e1c01483b10976100c67998ef01ea1a8cbd1854922b1073e0098cfa8377004c0aa8f28836b004c67d81af005206940b480e92f0a06d467841af837606bc67b41bb802634440aa8c0307361e04bb981a0835f03a425e81551806004c68881a5034208a441f888f035e342c06e89f92bf64dd440887650412341cb248532835f20f4475884310721f841cd87810a72069c9c092b103ba18040d741a581d206944fc878d2f7e57ec11841a583761e140aa80e9034208a40d281cf03a62d0c5bb92c1080608c42d48b7483a700a43c2815501d20ec40d08013045e4dd46798f29022a100c40892a519e233d441d86270e0614e40de94f70d920fe20e7c0e90026073a0ddc0e9002606ec0e7cb7f045e4dd467d41bb834a03a400c878502aa068411481bb16864b0411884bd07ca4bbc23c8b75087611244308b78837703a40aa822f26ea0454074822f26ea069401486a30f0a0ec40d0839b2582210c41d884113d627bc43a88df2f7a12ec67880cb0c4e0084c23875907f2181430180af0dfe1c0c98841a581d22dec117937519ed055607481b902a9014e11483c5107e23d444787d30a32053496197a308ea4ecc54b805300e217141fe87cb23c9055607481a10452004c0d281551a22340c3c397730b5233ea0aac155278227e43c081a5038a068411483b1019606ec0148021308e5dcc421883b10821f0c43a88df0b5e4adcab587590062014ca5194130b4a1ec442a83ff0d46152407a41bb81d25ab467b41b58d8e03a40da8337143e134a0aac15519e106960aa83890026069461241b583422634a7f89eb13de06ac11841a5845a4a5c3b281ba82ab5ab4074cce502aa339c074892d13f10556009800b0f0e068401482290c4e032c0aa864111c623943e1884501c65dcc05683890ed6))) (q (ReplayFast.packedGroup 6 0x55ac8d994ff015e02c40a341c1810e00345129097030e070464c88111935070603c80872cba009c2be883f11ea089c3c3812f0323323c25e8145a5de0512097c0270f0e33444088c8d0b52328a043c00d00f2009c3c38087025e10f45a08459005a2da4a4b883d002623ac5b582310cda4b4c5ae8b65097a33449778b60825f021c0c88223025d06465f29599022904be009822f025e32849ba80de825f009c3c3808700260d9c00681ab068e0efc41e88eb107e208433692d3025e326c644954918c637ac05e8811193214049b1412f825e5664575412f804e1e1c1a383bf0cda0dbc42187c3107e206c41d83b12b3226ec4df8c8b095a611c8d9812f032106ae0098079004e2bd45f88cbb193e06ac6548cd1196a038629c80e083571e1cbb9884111be210c43a87c3045212b401098472ad646cc22a81ca832302bc05880d505c904be0fe866d068e263441f881b072e1e1c53681c705c9021e0ab8b5d2d5a06c203cc079004e06440978087095a322c644878d197d021e09781c5004e064404380790d8e32244dd89bf0f1a055c9bc8cbf16ba02f409c977b127a06ac6638840825f01e45f2802700f206449ab878d045214f4097968b2546021c3638c89137626fc930809d16ba5dec64581ab29ed04be006812f00f23222097c12f000f0d743c6814f0bb6001c10493b6825f009c04380792faa04bc5f2419180f22baa0c3caef10222bc2043c53d01be01e69e085df0856009c0c38229010e14ac1b392a301ba021c2958078830f1e34afd8aec82cf1d24006408781ba021a00dc53914ba042c00d408787121a04013878715da5dcc03cc45118c61e344e289c115da3284363802724c208c4bea9785067e12ac0ef8c96804f009c0098cb8804f01e45b3802717de059c1d4800d273a20fc47a871f075200341d28b67278232dc043864b195e3f4c12991ae82cf009c5f7822d00f22d9c38f93c1196e059c006939d107e23d43258caf193a5ab49bc80bf030e45fc04391892462251c7aa4167804e2fbc22e8c9c804f01e40b3802703220d843c68c9d2bf6002a0c8c02700f22d9c0b38c65067e578441d814b15e608a44e889cd07620d7465b800b03220734657419195e620442018cb3194e069c1ba4027804e01e45b3816718ca0cfcaf0884302960e6c57982290016019c579902102f2126c639839f2029009e03c8b6702ce319419f95e110861f8441f87d3029607140068113004e264c4078c9d1f3e31cc0368cb312764aa40058811097a0b1a0b3c167196e0d5c35c89870015059e03c8b67069627444e681cd195e20440b386c30a2663fc6594079832231941aa819d03223194aa4807900fe49843b3896e83235efc005967b196e0d0438f815717de578441e88eb107e2084182800d0cda021c9698cb30e3a07044088caf26c60a4c1c14145af7a05146528b6110220d2c6518c8b08ea2724bd14145af7a33445b28c8f080608ec65683f308e904be57584ab017a1e04186884111be210c43a883b071e04143138021308e55ac0e584b1137e169409741399916061c5f2412f8c0a1c1452881912729041625c8c8a817b31b405e8be12d5a31aa070d2c1107a23ac42188390fc20e6c52e92d32c32034e0858762817b2b9c639801318ee31a463692c1044202f463a878318d612f4afd937507ca258c97784790ed20834637843b1f86218463840bd98d6037463640a1aaca0032031c40317d1017664c8403192d006e29c81ce800b001421397bd000a177c12b801b04ba1074213825f00c6017405084d5090d0286031825d04be0014213841d0036177c140825700ba02840b2811081732eac5a98bdd14a22e6a050d0211de625fc01680db1e8d01761ec80bd00ba044481083e513c2135a02ed42500b9018e00285df04ae0974213800d00c605945be406387b200940028427003609740ed825704f2107412f8ef300c63fac7ed946280c7006c140825d1e8d006e00285df04ba00144b1841d084e166412f80b9004a095c2eb828900f6060c02380ff0036084c10692270142182c0698205000e01ec0c180ff008e519497387670aad006e12f8599000a107405c82570bae258c144825d004a01ec0c180e1084e09cc00d826f0b6e56cc9b6401b84de01ec082877700f60f9409f801b00c504166808f8881c303fc023871125f256c40829465000e081205cc0b9004a0ada05cc04504ba0014213800d004a095c13d917b00f602e4bde8298817303fc10a8d8a80372784bde81650ebe1c648104005804a097400d800500f6025c505916f0172037c3c4852f074e3c7cb9c40b98016001412f8199025e02e44bf8b9f0f0e00b40a2807b07120f0c41f8821012e0a4c00d871f01c2043416c8bb3170a4e4c9b140e1812e0a4c070807a8173001404b829300f6097c0cc801b0dc20034297948b073e02e2097c01b000a097c12e819900f6025c810829312b2090429780e1a9160e7c083401b800a097c12e819900f6025c149801b29160e7c1d580b992b2041a00dc25f04ba001403d809729120ce400d83a7001a1b840cc80df299240847cf8179177219b4814401b8b621364209400584ae166427183d901c202e4c14825d0cfe006c00281652f7a08ec38c917d2042087c00584ad04cd006e05c825d29120ce4070804709ce097c0f788690036489c9198139024e) (q (ReplayFast.packedGroup 6 0x8c59981d91bb5008e23a8023080634d45968d5f0192113a011c475043a008c1f495ef102262d4430886f0876130431585130eda1dcc2f84185883608c40c281a722da06447838ef11dda19244a641a79ac23f7c83f9081215a414c80590831fea08cc1e586490bce4c5a0c8cd6122da05e403281731f3a3ed47d282350bce19241e58268830b06140c3cf031dfe1b4478341859ac205ec7ef907f21023eb4829900b21063fd41e5864901de179c047887a82f745b40bc8d2682e73fd47fd8f9b121e3fa2032d08100ca0cec7d941719e663d6c7a28f57121e3d4a0b5d7350019054e06d802c829b0a341b5401188fa00420a4d427086a0aca0a3c41b2b490516bea80130b3e50042fd413980265b3493040fb94d209740a1886b01f61db4b5189b6825f5ab404641058fb60f1207cc4771de9033e067920081eb12f40b240e584e61782066c6f7019a13948f1891681c3153403081ba813b027419840dd865613c206ac0c901c61e0c2fc40d3aa4a4cdc8c540cb944224c205ec25b016502c604680b12da62ccc6ed95db0595026e04d85e0816710a4bde806d00ce09540b280c4816305cc04640af84aa0592043c9b5001901e61de94f913b501be8e091ba80c7180c3028243262d01760648629076e1dfc1ca805d01ca1ef43df9215105a12c422088eb05220524031405d872a032431483b70efe01bc02e880b106a242c2b2829100c7246c1b9405d8fc2081c0b583d480a70c1c21c40279de6036c0f0401b81921e1c9f697730dae16242e2938f14a65e6402880f88033006400d808c804310ac006401b8032004c6438ae9004e2d6c0298c7f1022320400d878d2782037435b809d17c6593c63e963d034e14e400680cb18be0e74298401b8032014c63f88111902004c6438c8315d2006c22e8be30a72008425e840320d612b463e401b80323214013805318fe20446408ae916b6089400d8013190e0034967806317c5014e00c8c790032004c6438c8315d2258c06e84bd2d5a56646428be316b6146483e90690a7212b4640815318f9006e00c805318f205ec00d40538032023402e801900a6042c013807918f24dd4b2584bd07ca08343449895085e022c03e82a112c61a6c36780b3055e16b203cc019004e0eb4031d6ad18f10176002810b0965014e085802700324f041d6835d13161a4cab288f9012e0014b5b95e4804f006463c8019045e4dd40464021803231e200dc08d0033008400c805d00362d0422e81b08037008402e8b5d00420174016802700262dac960883d11d6210c41c87e1107e23d40298231073608a43c384bd0036051202ec013003259ec0ab8be501be0064b3d8aeb003259ec6448223004e0064b31806d2582210c3e185af06b61b3407092612f7a1d9425c93611949014e009802100f22da465d815717e20e6c0d540218042004c0138af700f232ec64a89632e22089c3c38ca12bf612f49ba83e50ece1da497784830416083465584a723de0fcc23a8cb08043089c01387870762021c010870300a64b041cd8539034e2184938883f108620ec0de92ff14be10ec1e685e5012202b405887d30f8620e42c7860100c60d2c0578c891382035496185af00b902be3c780af020a11fa031c10b073600641648079004e1e1c4e9817131320e7c05e4053803201e40298bf108ba327a029c027010e006416487870696018c08a9653027e0ea40568259005202f41c7984700a63262031c087004e5c441a58021044e00641648787015e014c06980f500c62f9207ac45d0031034e64696ad17d502be41d8703004e1e1c1d8862725de0fe42a584bd0d4631840578c8c8043009c043822700320b243c383b1004204e41a59711107e20ec42088f511be034c0a3812f0d4603d402997a30a925e920a3c02101a60064432811481a700645f6845d193500860138087044e01e43c392c1107e23d40108cb50322326a010c811010e4b0441f888f0fa6089c0a3834b0042326428c80f5029a4ecc06981848043089c04380272582051c1a5883f11ea1f4c41d839b0f0e0ec4668812f0d46146407a814d2f460614333854902160084b258c8a828f009c03c8787193e324c66884bd25de32a209cc01900f22fc44328cb4815f00641a8961323da02f4149838f311a24f2043c07915ea0d2c0138787076215f441f883b107a23d447580af15aa021c09c81870d461464bd18aeb0a92258c8404139815e2b541cd80270f0e14e4430938108762bb4300878f15d502be00c845d15d9021e03c8af50696578441e88eb107e23d4013878725a65ba40c3401980f2021cb2e800d004e15f441f884311ea21d40578013028e04e456a8bf117e600643258be517d6100c5f49847253a0454056843b0d6104e60e096ad00f2324c57581c1045a051c00980af00f2021cb2e80270afa210c3e1883f1036089c00683b1192a04e433684ad038d07066448079193e2bb4116814700f2021cb2e80270afa210c3e1883f1036089c00683b1038219b40dc8d010956325c0e3d847236607ac17241c1802632820a3c013001a0d9c1c58399017a4de465040af801a01e4043965d004e15f442187e1002602bc57a89d313ae32ec4078c9f196a334465484ad03bd02be0098087001a0e5c03c965d004e15f442188750f86089c51281c115ee27646588c95080632ac25698470926) (ReplayFast.packedGroup 6 0x48ec4c881050592167c02c801303d1041600b82c900ca48ec4c883ed027103be91e83ae818f06147a940a3a2e63c0c7d88fe31ff23d5c83b823300a2023c1e781b480eb023c4798ee12c02331413686ed0ffe1fec20d885d0f5a1e5465e900280cb45d400b82c900ca01d2049d1731ac2580484c8ee111e6549cae980930dda18ec0e14093aa4e106c801942f29323d447da4065859263f4164923b02710156022805500b100fe01a81fb0e56158c97540239e0e1cac780401b8c760fd200bc25b001a005c17b82f305d2006c840900b206a420c01f9081206a420c396900b0c9208dc77f907f1ac20a247a982531fbe169c151802320d25a5c25c966e807f09ec1014023927e417a00dc00d002e0bcc17b80c700360d7412982e9066e004c01f802304f6079cc58830e804700cc09f80190026024c01182bb163a019436880a303ae422201fc00d002e0d7412982f705e60ba419b803f018e07840f3851d25b1031e81c87c91dea5e9c81e8035118900fe0068033027e00fa02bc08d16664e3c6ed403f83c20a2400980192d2e00fc02b95db00cb2c743688f071fce0a8c847405783f2006201fcd611eae422c781802320c600c408c80db039d00ce02c90390f923f5cbd383bb1301006e01982f705e6004c00d827b03ce0d741ad8065007d006e009803305ee0bcc19b828904ca00641ae835b003600fc09f9252807f5e9c5dc403385e60ba4009803304f6079c01f8231312a12f402c96dd054d00feacc80c68067004c17b82f3066e0a24132825300320d6c00d80331e0a3bd43968f068067008c0198f591fca04d484740338046004c1189895097a5ab41ec805903ba0aa2011d08b0686423200dc02d17b64e3c5d64017801a0cdc00b825306ba0d4400c801b1ada09ec0118fdf1fea0a3401f83d1006500fe7fa828d210241fc01984ab049210e43d0905e8067004c77f8fad02ea02fc1d4808d2da624640828b3315b22c3a011c017001a006c6b6801906ba0cdc68680bf015a00341d4813100260234113810510861f0c98380292b6d006e0068017026235b405f8230802f003419b81af087a094c1a8802300ae006c140827b007e03e400b8eff1f5a00cc07783d103b503be239846903dd005e14080f90032072c0519705015a037c245839b162e34746bb814b002d00fe01f970500cb02b41878d57241500fe0f58fd68037015c01181af003200341298337003600fc077970500c903be07c8fdf20fe420477f8fad1ea60a8c0e880a380162b7427c8c1e80cb03e40e581db097201947728ed503a2037c9a48add19a6307a032c1791f66037c3988fae807f0a2413281cc803700348b98057004606bc00c835106ba094c21e833705ce0bd41d58279073e35840b8801b007e3f7c83f90811dfe3eb47fa900b210603bc04785e70c92028c43d905f0792411423281c6807f35848b6803f02f605e40b980651f323e747da82350bce29bc2d39444807f3c147728f071dde3bb477880ef0c9245dc14594db0586053200dc171003200b401f81870036036c376403f805a03241db8b5301722f645c78bdd17562e6c52986290efe0c54189803e803705c41c4818700363f7c83f90811f5a402c84180ef07c2192482280a308ca417a00dc4ab0032002c5a58b9f25aa00b421e800b12da2d2c4b4801b173d015e01181af00320cdc02b8281046207f40ed81cb20fe5f4484041cba2da002c31d9109078d015e0d7801904a60cdc02b823101f207f400981cb1ea6077c76a41fd81f212ac0fcc0130355015e01181af001a0d7412982e705ea09e40b8823100ae076c0e38187078e376a02bc1711ac245cc25f848503f23f7c8408eff1f5a3fd480590830466014404785e701de19244fa805720be125c82941f983f2061c6d141f982f6368a0f7d08120fa411439887548047078401141cd80320d441ae8337012a4f6c0f59705039907ae3e493c91de907861f2989483bf07040bc8f32839b0edc016809531763c74a6597810c7218a49c7922f175a2e0c40487270d4a104204ac02d16924e3c5a84023804606bc00c800d04a60cdc00981bd04f6507c0e6843900b20114738823103b61a3454c876f2fd6025408a839b0439076e92f8efa839b004c00c800d06ba0cdc255823101f207347828f031dfe3b947778eed0bce16242d381db1e0e0bac77880ef06ca1fac77e84e11dee07e478041db8da21cb43038b3f09f236620e6c00d01f2004c1ae8337039a3f7c83f90811f5a3fd42d397210bce076c175900b01de0d943f5907309c241140fc907c83b74204255801321061cb40e7c08d2b9a13e459a41cd801a45b40bc8fb31f323e6c2f385890b4e07341758f9d06ca1fac7d584e11f461fe47d38f6f0d1907360bd95da81f303e481a41bd802645cc0de843900b2072c7a98f331daa29647ab8f591e863d3c31d8446839708c40e38f051e063bec31d95cc838f07047ef907f21020a8c83441c1a2da05e47d98f9905463ea20dec013095607047a981bd0461070611881bd206a22147d641bd81f206ae04695cd022a13e41cd8b348047003417a964b0045069e01681d917b106166a6899a8047003417382f5050205c401184f282e305c476a4023801a0a048b9839f04f20eac17a82e7071206bc00c835106ba094c21e8337030a250c37683f3011a045411885171086)))) (q (q (ReplayFast.packedGroup 6 0x1bb2035c0791082237c4218839001618a400980df09560484320833108ca13b401192a7098204641d096191769016e822808107c500d63e48ef5006a01aa001c0170592000c00a801300974fbc02c87c91dea5ca401a825300d5000e04c8281002e0b24085835506be094c1c48169002a0cdc00980a504f25ef493098ad09720064001848100b610ec05382e5103a206c43a883f263206546b9400380321d9c16483af06c604dc093818f02160e240b4833709ce138c1f584651ac248fc02582932d02217c16f91d7032e190c40b881b0186000c90a883f00165dec3ab828f032a169c400905b20c9012e3b287690bfe35841b182c90202313c02584b50b46028c0538f071eb6404c832907b00621e62053c0df0016416c3958120814741d47fb9089140e418204cc355002e0b2408280a331b60262051c10502ba0d5400b82c909de07cc14082790065026691d8017059204e200ac25b0029022677b904905363f62040d07f1dfe09847ef401d83b20f1c0e3802c802b005c164801d010200540f38253011202649e0822d252e0d84994988f04b21d9cb61833481330a0400a4089803a022420d8d008113007400a83e5008a005c16480810502079c9e0822d06c207b404c95b10a0d00560448081003a005c164833700264f04b56836104a60c1400a81b1011a10fc11393e7073220fc40d806102160b94336872b00c901863e2822d09e606dc030955c811300741298089045a340420d921e8113005c164808107ca094c05184e704f2006400e94ed09c60794085838907d20cdc9e08d01252e06e41b084ab1f8e106c3bd87670eca46540448217136e0a4c16f881b107e0efc046408985920d846b0833702de185c1918579011210ec22d85e30462029c0778fdf1dfe3d4c839900b2e3600c41e780f710f503be14a80ef1e023c1c77781871e22515a077c17f27ba5c9498c96670311029e83f8fe3201e41dc46a905680073c0c83f8fe3000641dc4a0905681470204129801d002e0b2405340938126028a053c3e9278208b468094a5252e0d8420d967d03661d9c30b4081803a04cc1158847024626ac00e406ba072043c3e4404dae5245cc7728f991f663ec47998fa304c20f7a019c2c92a4e5ec484c95d300d60f7c38f8849075e46fca6b401d803a005c164803303c20202019c013002e0b2407d801d01fe0c940538435317e01341298115127654ccb418033231613941ab91e3251a15fa019c3dd086a00cc2d08467124207cc331837d1ec60c8c27d87790a9a03ba08ac017059203ec00e80ff064a029c026818f06aa62940f9936d0aea0f7491f837b0eb903ee053843507e662fc255804d066e0f7400c8265261e12ec00c966f0902023459584f91b91029e0268059002e0b2400e84e70e960f94794404d8026013200ac0151e0901361c4801d0216005c1648337009a029c1498c1105be206c41f807901f3625404640a7866e005c00e810b07120b2400c804d075e09e4864804700aa62fa032d085208e63b47f04055886a0fcc255989509765b4c04681152cc2210c3f0883910ea27ec6e38f6b1b9a297429292b0808f011c27380fa809b005c16483af071200740858337031e0d54026829301fe463c0f9837705be0c942ba8415103648fc41f807900aa10d4a7181ba80ab0f94046404d80aa0074c4a810b002e0b2419b813924c2067c3bd804d011a5a4408a4055af7a005c164801d09ce0ebc13c90c904a6106c27184bd09760f9c93081390eca1da44458c4f014e0a5a00ec01300ca007402a972904a6005c13d812d312a0b241188f2901f104b61649175247604b4c6d90c6825b05741648eeb2b520dfc490810f9dea3f5c13083e280cb004c03240ef889a5d32032c01d00aa01941298337003262540de406580ca015400b899105924a3491d82e3045e1d7200ec28100260072070d08120fa3eb47a990452de63fd200ec01705920ebc13c806500aa0124c5f843501de043c1bb8379003a0d5c15c847b251a172c275849d01c2268200ec65906c2353cbc88b0d003a4922087c01704a6015403280ef05920ebc13c83892eca043c1b0960d2aba057c7cb410f8cce015400b8337312a0544118811500f2206409640ef859245d491d98db027101aebd890992da2574a032c05509e5016e7808fe12792411a02ac0170592016c032827b0502004c02c859f124248e434e835707ca507ca3e8d4f00a90196035805b00ca094c00b82c90032004c2cf833701de04262a897d5041617ea077c4bd037901ae02d806504a6005c1648279028a004c1c482c90b3e10f419b83af00ea1b9c270841b0cce12f425d93b70f1a0824105820d2bda02ac03583e925f2042414982e1103620fc1de815080eb17ec10880ee80b7005c03a805913aa0b2402d827b021e0b243a589210aa20f5c2a7410f88365274276405b802e01d402c805b0602019412980c7021e1bb40e08152821f005c129806500ea04c44ea40c78aba3d4a03ac28104f20194129801700ea45cc00981312faa1bb4063855d026a077c78283c70046043a09ac02d034e036c0c34131859212f409a8231012604c418298fc826b0cc47d641319ac204641988ee4823305e40bd87091f31024e8b6907e80eb45cc6b082c921323b8447995272ba601d41b183af0e3e024c0ef817b08360642032c01700ca) (q (ReplayFast.packedGroup 6 0x32407187bd242a23fc3ab87530a162ea45cc838d25b50156001972b0002098c01580550006012c000802b00b2018427380130306567c60d82ad019d01864ac9753054e280c067404b800200ac001804b04f6594c00080030056012c13d8f4704ca4094779801900c2405c0d6897b271e03e2030cf4700c240742ec80db023d018600984ab202a12f40d5405b92b23e7c0e880948097098cb95804b00ab02fc09480348097409cb95901504c601540258435284e0c5cc4a868c80975cac8128589214201340254055a386176418b80131831013620d84e72b3e138c008404ba02a0b244ac8f9f204601bc33895668057012c000802b010a098c0ce81488097000c00085bd297659ec273803780b2567c0098b1a80570004015808b086a098c0ce9426805700040459233244e066401580030dca05a4271800101163bcc0019015204a409c1318589006e10dc2ec927b199e1214025827b214255b41c2404ba03a01cc7a340378116106c00884e72b3d00ae000808b2e69000e0018001005600dc93b86f7031a0214041804b14d2032c9e0886a809700040018281006e012c0308003000200dc01597010096020c03e818d24ee0ebc34b98d912a5012e04286bf0852271c2f9403780560a040018001011602145be8019002600dc02596ad0a59012e12a8931008d00de045808516fa00dc045808500c2012c241852c8097022c04280130095011e1d78af9065e1db44354037806e10a4023402b80060004045802b009a095417c874900fa01541768b3d240212f404d405580060be43a480bc809b00044d28003000200dc177802b04f20a0409583ab011602cc12a8019009a0154196927f065d01562419200809b022c025c4ab006712f4058402b810a000e009800100064c5400080030dee139cbdf803280233bcc812902120321c1c80f400380020e24001826300320b240088439086a625466494271fa6567487c83a5006a042c0a1930b09460152008c00305020b24000801123860674023802b09c607546808466808f0fb40ea402b92b2567c511815517b204d4a4a40118002000c140827904c60b2425e841b0022011c27384e3005614b40c59020808f000400182c9050209e41318011097a00d64ac8230802312f425d94bb0b56489c979822f0cb6552400880ab075e4dfcc174003801a00044d2800d00060be4000895929760bbc1318035087210d493e92090b7e229c1184035801a000c17c8001297600ce4ac8486805f25640168ef320423d1c7cf901f01b6091480e81472031008e7799025204e407400d9016803b03240ac40179de64064b2f9016802b047400c4003801a0ea4000800d2b3e0a0413c839f0006598c17680192b3e098c11f83892bde050400a86fb0876075425584bb2ede37bc6c7862f166d005613194272386044421a84bd2042138c015818a800752ec4ac8097052602e2000c25b002e094c001801500020b2400e9039043200d200ec0130592610c3b581e704b1000e00193c10001000e0018017059200641b0825300020e948d7828100260c141c48015066e3404255801d0216008c33384e705ca5ca41dd881b107e016c0ca93508047037c164802320b62e7c6bd8d750a32420a011c00b29f2048441f802310360b943368177164d007694b876705021f141b08253074a46bc0db95832aba26dc1f696aa8007000c418800080071584000c001000614ac00a80170592012a001c0010006005400b825305920d84182801d00265d9a00ed0391dea1f2427e8fd68003000c000801d0d8e005c16482811f120054009878d075e09e41298357005e011c86480330dce153c1e08065264e22aa019c0170592004c13c83af0f1a0d5c01790c9302a582432f401d8026005400580170592000c1b0830504a60004140810b071210f419b83af04f2037c30c83630066007417284e709ca206cb9483bb23c64f1c41f805b032a34a4889403381be0b2482d866d00f230dc5dc883f1086206c3f082df101e0a4c0b6401da11a3c1c8478fe71eb63feca5f85e72346492a000c0750d8e005400583890006005c164833700260a041d7827901be45cc3bf825306ae0064314800100f2007441f88412e52013440d88df0066199c34782e102120a4c9db84ab01c208243208089223a168c2dd4033859213bc0f980328003002c31493530efe0b241a68b9f145e34745198fb31f623e640a5800100c5007600a800b002e0b24009800300ea0ebc13c80190c520d5c9a9825301be1dfc140878d0d8e0e2419b8079107e210c41d881b10ea0074333868f09c205141708093276e12ac11b82930412048443585bb0b12180c37e876f0b464cfc1fc83f30c9a27ec98b8a5b013a0b9200ec0791082237c41f88211076002c314801301be1dfc3c686c70de2358403580c7302a1a7c00e8d2b07f20c7c2558001063a19a438087030466090c98b82932192298a03ac0170592000c1298389002a0cdc1408279003201d4026834d00f20cc44218483097221d424084ab08764c646178113176101d600c800b0026186416483af06c20c141c4833700ea01ac1a6905b1f6901d62cf807480d701e442088df001618a400980df018e358400e84ab0c8201ac77f8fdf210619b4384406b801618a403c884111be12ac320883f103601ac7728f9905ca1b44384401d803a) (ReplayFast.packedGroup 6 0xac0b080f504621a3403140358036000c2ef800f004600944b18005002a060c067803c8063095c0014015a02e615c00a402b80060094007801b00e1008e00d800f0006008c9198199004a060c07f85dd04ae00ac0728ced0b6d00ae00d8183000600140184015a02a409c814872d1226158c3cd400f80060094015810b0006006c002896304f20a0400a8257006a003c00980030bbe00ac01b96ad00bd00de001801b0bbe349412b80d50352011c52580f50945003e1dd8fcb00ce409c80b90291e8e3fac19e8fd5079208d43c880d9011e214c028800e806b00540018257005600144b18fcb003662b401a83a7024e05a400280e500ca08e40d285e90842080201ac0030036005491992f30bba175c13c90f30b7600140ce8031812613a200ac9630006001400d85df005609e414081bf0046006412b843d00ea00c459e801480630eec7e58067204e405c8148f471fd63ff4016833d1faa0f24c31803f0c925ac433d94670f22115c2f3836d10920144abc805c805b019c80b8a1b1fa900ae001802500060014279402382d6006e12e8002801b01cc02a86f68007003401189630002000c00d802b0106095401693c10dee13940c6852b00de02949ab80fd230a03e421180c3266500b600d8963000200340158255010601f437b818d000603a401680310dee1964c3f841f0b3e4cfca9680ca805b00ac4b180010036022c001800d04aa00cc16b8fb11f6616247cc8fad28e62324428807d031a14ac01680c31f460fdc1ef8f32806740d47d090390f92091c7eb40318cb203144bc809f0422082c10b8385017100b600d896300020034015825500fa61fc37b818d000614ac20f80c1267e0fdc7b1850e803700344b180030002098c00d802d0dee258c2738417027a10d493e82892312034cc139426805b00344b18001003600ac37b8263000614ac01181a901aa014c273843509ca16fca13927b0a1e1ae406684b704e209fc06184a32029006e0158963000600041318019001a14ac01186c7031a2564016801b00622e749cc827b03e1006e4ac90151dea40e43e4903b00b2006cacb843510a6212ca13882b0f2a0c141a781770b9d00c6b4f8399072e2d52015c963000202840064023af7e00360068d01001a008c4b18001005600c405d80b7006634942688035045a12ec11e4035849601f41314033801a00c405b80230032258c000802b0006012403682552b16028c025403192c6008c01584bd00be258c001809d0019008e0118d010019008e4b18001011600ac00684bd0046098c20b80348047258c0009021204e40942c4808b005600340e2800305123d1c9a28265003202a480d80910462015c9fc89592852139c80b400d92c6003401580010062008c045825502ca3492011c03112c6003401580030002098c01192fb00bd008e80a80230bb2026403483e707d20a6434b8013013603ba018c963001a00ac21e8003000212ac018806d0852022c692960701c2006412a80c9232618a43de9215051e099401981a301624dea019c2d101ce13aa018c963001a00ac01884bd00bd00c64b18001000600ac0068263047e0064255843d202a00dc1258031015a09ec019895900860354063932104fd00ce01680c901c61ef40fa92150eae2ea2018c963000600ac006800104c600dc125853700320a241328ef31e8e00c481290270b1212ac01983f308364c3c80b83e3035a25ec424938f238e0234a609247096e406c98585fc806f258c0009025204e1624001802b001a098ca138037086a11cc022804d28fa0a6408b82d0806f258c0008003005600341318019284e3d1c14482650067405421a805b09ce00da006c03300190126024800c806f0b2401b40478592011a003c007001903ee164820e813f0b2404f40f985920e0a07bc13b0019030616480c081e70b240be40ef85921952073c2c9129d0396164815a81c30b242c340ddb12e003206dc125001903561648f8881970b2415e40c78592434a062c2c931b5030e1648920817f516400640bd8592532205cc2c92e9902ceaf2800c81630b2449840af86a60032053c50d00190296164953281473f14006409daa7e003204dc2c92ab502661648cce812b23e40064093859207ca044c2af00190216156800c81031a6c006407985de003203ac2ed001901ce179800c80df0b240a1406b82820032032c2c9057d0186178800c80ab0be4006404b809602fc900404b961612acb958265009608a4097403380060124000802b0032022c0198055000202ba02ad201019e03ca019c049000200ac04580130065012e07385f7161500ce25580330031012602a804904f6594a024c00100aa09ec0258263003200ac0018061087210d41dd814924fa12ac2df804900ca01acb8c82b101ca12d2035c00104c610d42df8439095649f40a48019000601ac1789209248e02c2032d0391dea1f2481d90351e92018c4bd83d30dae040a024c26300c210d42df84390956052413d8019060603a402480dd04e61a1cc4a80b080c3004c030805900ca139c035d59f312e306a032cb4513fe033c28d406192b25d4c02c82a71406031202ac04b0002098c01580032e56015421c814900c204a405d80b701ba03a2030c317095602b40008263047e006421e806100c6004c60d8c1901aa0ee2031cef5030240d2030c43d005a))) (q (q (ReplayFast.packedGroup 5 0x214c3e881c910961e542c680e9052609547ea85a7249a00740e28de306d24a3c078901f0052488200ec0030026037c00c800f000210f41879253014e4f84afa8319103e2c5c41d9496802b0004006807b004a03a41498013001e000c0d082b3014e022400a8255049600b437580f71ad5005600182b3002600cc18781632c060cca006c0030016004c06f877f003218a41db800f00020a0413c828303a606fc21e80150216015403a8fcb001a405c81080391e8e3fac81390291ffa023ca9d87210c924fe43c891f107aa1b2c08d400d80ea01541c4800b0c520edc00682b306364df400d959f04ae2cf200dc00b164e00c46bd400d80aa002c00980df0efe0b6400693c30942170c34f870526ae136a00ac28304f20a0400081ff0036405c8108f9f1fd6409cc34859110a61f4400a89591de658c44b34015a04e61a442987bb109246fc4268f4700da005405a86d1009d006e00d83890006002c00c800f000200744ac8ac5173e00c606b862e803b006c00182b30002095427980791679006e14081ff037e074c1c480030026037c00c800f00021b1c16c801b202e408491b801512b1006e21e800b0efe18a4250801b12b22b145a5801d170900b61878aa7020d00ae80a90230e62409a011c0590006021c009807b056649140758085061d008600280a08037097c010401584aa01b400480b513023f52007d7bf0006003c00981572ece005412a80010046405400d82b280470054001800f00020a0413c8157002643cc1b1825500da007c00d82b3204e00247a387911fd5006e62594e4802b006c0028003001e007c0128fcb000248cc0b4819d0046005200dc00f0006007c0008263002608bc0ce801b03ee11f2007c1e3001d008e117959d2e85006e06f82b3002f409c814872b2045003e000800f00e2005caf580e90cb208bc23580af14264604930401780020662007c001001e06840cc825f02cd00561598016801f00041178193050209e40b48003033257ac3b082d501b602bc036807f0156003c00a807905663e7c7fe891d0011005604b8b130165003e001800f0ada167c059400fad9611941f8400181a209740004003801e097c001400f802a008c007801b0006258c012802b0306095c07f802d04f603ec0cd402d802a008c001801b0bbe258c002800f004a00ac12b8019005a34940c180ff0bba175c14480f304e658b4966805e805b060c1498fcb00ce409c80a90171faa40a401698572b6a1cb4b7d80c92b864bac424884f0c52157c2b185e7233e235c1478673270a2e94403402b80060094007801b00f5005600d8003001e008c012803112c6001400a803501ba) (ReplayFast.packedGroup 4 0x9e47a3800d1fd500463c6814f0d8e405c004800500da1bdc6b384e10021003604783df27f221240e291bf2a4643ca003c0030026037c0078001000e0014010800d00b20054273959f02c20aea00ac0590006004c06f807b0b3e00544ac925306d20b4a00ac3d900da01040118008801b000c0008019000e0084002800b0026037c3bf800f07120a04141800d09ce01d4acf8015164e35ec00d80270595003614083890006000400c800700420014005801301be1dfc007800d00f2138400a895904c62b145cf802f01ae0b2a00ac3d900da0954ad380410012086c159400d837e074c00380050006004c06f8001012e059cacf82930039001e00c8003001618a400983b7001e00040068015000e00940b09021202a000c06f830f24a60aec28c806b005201842728081295e602424c86ad2046444c29c8db080534054005877f03060374814829327c21c8c365829f2be9009600a81610006001c1598015001a0064009800f000200a4012806106364df4016830f295e03b2016d03520721b5c00d40298566037c0c180dd05260c3c81a903d0daa00766bd8d5b14a230da003c1a100020b6404a800d000e02fa00ac00d000201ec0128015202e3e7c812803b2a5e214c3e887af003a256403b8ef2803b00047cf9015007601ec01290252a5e)) (q (ReplayFast.packedGroup 2 0x7c00880bd0056000c005801301be0004003801f001e004405e90270c0a180c14082791e8e3fac0069017001200140368263002a139c27083ed005d005600f8013002e037a008c003000e007c00980df001e000416c86df0056000c0008007021a003c16c86df0016004c06f801f204e181400886030502) (ReplayFast.packedGroup 0 0xf0002000c00980df000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41719 : (runProg 6 (evenMask 217) (s41719,get4 s41719 0) p41719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h82 h84 h86 h88 h106 h108 h110 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s41719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R (R Z7217 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4426 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z5109,Z1791,Z1791⟩,⟨Z2753,Z5991,Z2753,Z2753⟩⟩,⟨⟨Z182,Z3696,(R (R (R Z7285 u18 18) u82 82) u108 108),Z182⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4602 u38 38),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z1975 u110 110),(R (R Z5459 u87 87) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z2994 106),(R Z6479 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7674 u110 110),(R u65 Z441 65)⟩,⟨(R Z1339 u82 82),(R Z4820 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2210,Z5564,Z2210,Z2210⟩,⟨(R u63 Z3126 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z585,(R Z4110 u120 120),Z585,Z585⟩,⟨Z1495,Z4979,Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R (R Z5719 u38 38) u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R Z6997 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R (R (R Z7233 u18 18) u82 82) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4478 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1850,(R (R Z5139 u38 38) u96 96),Z1850,Z1850⟩,⟨Z2806,Z6079,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7352,(R u65 Z232 65)⟩,⟨Z1247,Z4686,Z1247,Z1247⟩,⟨(R Z2024 u111 111),(R (R Z5480 u38 38) u87 87),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z3019 63),Z6591,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z3915 u87 87),Z7710,(R Z485 u42 42)⟩,⟨Z1369,(R (R Z4860 u36 36) u72 72),Z1369,Z1369⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z5600 u96 96),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3182,(R Z6858 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z619 15),Z4158,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1532,(R (R Z5003 u38 38) u96 96),Z1532,Z1532⟩,⟨(R Z2593 u82 82),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3327,(R (R Z7042 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R (R Z7249 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z934,(R Z4524 u96 96),Z934,Z934⟩,⟨(R Z1893 u38 38),(R (R Z5162 u38 38) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2884 u24 24),(R Z6155 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z295 u72 72),Z3774,(R Z7469 u108 108),(R Z295 u72 72)⟩,⟨Z1283,(R Z4739 u72 72),Z1283,Z1283⟩,⟨Z2083,(R Z5512 u38 38),Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3998 u72 72),Z7731,(R u106 Z505 106)⟩,⟨Z1401,(R Z4906 u87 87),Z1401,Z1401⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5640 u120 120),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3221,(R Z6896 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4333 u38 38) u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z5024 u38 38),Z1629,Z1629⟩,⟨Z2645,(R (R Z5787 u36 36) u120 120),Z2645,Z2645⟩,⟨Z3395,Z7121,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u65 Z126 65)⟩,⟨(R u84 Z1016 84),(R Z4570 u36 36),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1922,(R (R Z5433 u36 36) u87 87),Z1922,Z1922⟩,⟨(R u113 Z2956 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3830,Z7637,(R Z376 u24 24)⟩,⟨(R Z1310 u18 18),(R (R Z4765 u72 72) u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2170 106),(R Z5540 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3096,(R Z6726 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z551 79),Z4070,Z7831,(R u79 Z551 79)⟩,⟨(R Z1443 u96 96),(R Z4958 u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2515 49),(R Z5675 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R Z6927 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z703,(R Z4378 u96 96),Z703,Z703⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5090 u87 87),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2694 u120 120),Z5823,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3456,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7221 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z4434 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R Z5116 u96 96),Z1799,Z1799⟩,⟨(R (R Z2776 u22 22) u38 38),Z6007,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z194,Z3703,(R (R (R Z7289 u18 18) u82 82) u110 110),Z194⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4614 u38 38),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z1980,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1980,Z1980⟩,⟨(R u106 Z3001 106),Z6535,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z455,Z3877,(R Z7684 u110 110),Z455⟩,⟨Z1344,(R Z4825 u72 72),Z1344,Z1344⟩,⟨Z2230,Z5576,Z2230,Z2230⟩,⟨(R u63 Z3137 63),Z6785,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z593,Z4118,Z593,Z593⟩,⟨Z1500,Z4983,Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R (R Z5724 u38 38) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7018 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R (R Z7237 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4502 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1857,(R Z5146 u96 96),Z1857,Z1857⟩,⟨(R u63 Z2815 63),Z6091,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,Z7382,(R u65 Z239 65)⟩,⟨Z1260,(R Z4698 u120 120),Z1260,Z1260⟩,⟨(R Z2029 u111 111),(R Z5486 u87 87),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3031 63),(R Z6609 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z491,(R Z3939 u38 38),Z7715,Z491⟩,⟨Z1381,(R (R Z4867 u36 36) u72 72),Z1381,Z1381⟩,⟨Z2314,(R (R Z5608 u36 36) u38 38),Z2314,Z2314⟩,⟨Z3188,Z6873,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z630 15),(R Z4178 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1543 86),(R (R Z5009 u96 96) u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2608 49),(R Z5763 u36 36),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R (R Z7046 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3632,(R (R Z7254 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R Z941 u20 20),(R Z4536 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5167,Z1899,Z1899⟩,⟨(R u49 Z2921 49),(R (R Z6183 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R Z7574 u110 110),(R u15 Z308 15)⟩,⟨Z1288,(R Z4743 u72 72),Z1288,Z1288⟩,⟨(R Z2104 u42 42),(R Z5521 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3073,(R Z6681 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4010 u36 36) u72 72),(R (R Z7787 u108 108) u110 110),(R u15 Z517 15)⟩,⟨Z1410,(R Z4910 u96 96),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5654 u38 38) u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R (R Z6906 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z677,(R Z4346 u87 87),Z677,Z677⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R (R Z5793 u38 38) u120 120),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3412,(R Z7153 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R (R (R Z7273 u18 18) u82 82) u108 108),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z4578 u36 36) u120 120),Z1038,Z1038⟩,⟨Z1954,(R (R Z5443 u87 87) u96 96),Z1954,Z1954⟩,⟨Z2966,Z6263,Z2966,Z2966⟩⟩,⟨⟨Z406,Z3843,Z7641,Z406⟩,⟨Z1317,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1317,Z1317⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5546 u36 36),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3106,Z6741,Z3106,Z3106⟩⟩,⟨⟨Z565,(R Z4081 u36 36),(R (R Z7843 u108 108) u110 110),Z565⟩,⟨Z1456,(R Z4964 u87 87),Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z5686,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6971,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,(R Z4384 u36 36),Z718,Z718⟩,⟨(R u106 Z1753 106),(R Z5094 u87 87),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2718 49),(R Z5829 u120 120),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3463,(R (R Z7189 u18 18) u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R (R Z7225 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4450,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,Z5126,Z1812,Z1812⟩,⟨Z2787,Z6023,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z201 1),Z3721,Z7332,(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z4630,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1993,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1993,Z1993⟩,⟨Z3006,(R Z6551 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z465,Z3881,(R Z7700 u108 108),Z465⟩,⟨Z1351,(R Z4836 u72 72),Z1351,Z1351⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5585 u120 120),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3153 127),Z6812,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,⟨Z1506,Z4990,Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z5731 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z7028 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7241 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z811,(R (R Z4514 u36 36) u96 96),Z811,Z811⟩,⟨(R Z1866 u108 108),(R Z5151 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2849 127),Z6119,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z3749,Z7423,Z258⟩,⟨Z1265,(R Z4724 u120 120),Z1265,Z1265⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5498 u87 87),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3042,Z6631,Z3042,Z3042⟩⟩,⟨⟨Z497,Z3971,(R Z7719 u110 110),Z497⟩,⟨Z1390,(R (R (R Z4873 u38 38) u72 72) u120 120),Z1390,Z1390⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5616 u36 36),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3197,Z6883,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4314 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5013 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5774 u36 36),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R Z7050 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R (R Z7258 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R Z969 u87 87),(R Z4548 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1906,Z5192,Z1906,Z1906⟩,⟨(R u49 Z2932 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3814,(R Z7583 u108 108),(R u79 Z344 79)⟩,⟨Z1294,(R Z4749 u72 72),Z1294,Z1294⟩,⟨(R u106 Z2110 106),Z5530,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,Z6703,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z529 15),(R Z4030 u72 72),(R Z7818 u108 108),(R u15 Z529 15)⟩,⟨(R u84 Z1422 84),(R Z4918 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),(R Z5661 u96 96),(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112)⟩,⟨(R u63 Z3233 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4359 u87 87) u120 120),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z5804 u38 38) u120 120),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3420,(R (R Z7173 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3683,(R (R Z7277 u18 18) u82 82),Z152⟩,⟨(R u86 Z1058 86),(R Z4584 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1962,(R Z5449 u87 87),Z1962,Z1962⟩,⟨Z2983,Z6311,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z415 1),Z3856,Z7660,(R u1 Z415 1)⟩,⟨Z1324,(R (R Z4808 u72 72) u87 87),Z1324,Z1324⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5551 u38 38),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3118 u108 108),(R (R Z6751 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z573,(R Z4085 u38 38),(R Z7850 u110 110),Z573⟩,⟨Z1470,(R Z4969 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6979,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4390,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1761,(R Z5100 u87 87),Z1761,Z1761⟩,⟨(R u113 Z2732 113),(R Z5854 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R Z7194 u18 18) u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7229 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4470 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5135 u120 120),Z1817,Z1817⟩,⟨(R u86 Z2797 86),Z6059,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z7345,(R u65 Z221 65)⟩,⟨Z1239,Z4646,Z1239,Z1239⟩,⟨Z2006,(R (R Z5475 u38 38) u87 87),Z2006,Z2006⟩,⟨(R u106 Z3010 106),Z6575,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z481 u42 42),Z3885,Z7706,(R Z481 u42 42)⟩,⟨Z1361,(R (R (R Z4850 u38 38) u72 72) u96 96),Z1361,Z1361⟩,⟨Z2252,(R Z5589 u38 38),Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z6825 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4150 u36 36),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1513,(R Z4999 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2570 113),(R Z5752 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,(R (R Z7037 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7245 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4518 u38 38) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1870 u108 108),(R Z5156 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2870,Z6139,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z283 86),Z3767,Z7443,(R u86 Z283 86)⟩,⟨Z1273,(R Z4733 u72 72),Z1273,Z1273⟩,⟨(R u112 Z2058 112),(R (R Z5507 u87 87) u120 120),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 Z3051 127),Z6647,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z3976 u72 72),(R Z7725 u108 108),(R u106 Z501 106)⟩,⟨Z1395,(R Z4882 u72 72),Z1395,Z1395⟩,⟨Z2358,(R Z5623 u38 38),Z2358,Z2358⟩,⟨Z3208,Z6891,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4328 u87 87) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5019 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z5780 u36 36) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R (R Z7263 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u84 Z1006 84),(R Z4558 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1917,(R (R Z5422 u38 38) u87 87),Z1917,Z1917⟩,⟨(R u113 Z2947 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3826,(R Z7613 u108 108),Z364⟩,⟨Z1301,(R Z4756 u72 72),Z1301,Z1301⟩,⟨(R u106 Z2116 106),(R Z5534 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3092,Z6719,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z543 79),(R Z4046 u72 72),(R Z7825 u108 108),(R u79 Z543 79)⟩,⟨Z1430,(R Z4953 u87 87),Z1430,Z1430⟩,⟨(R u49 Z2509 49),(R (R Z5669 u36 36) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4365 u87 87),Z692,Z692⟩,⟨Z1712,(R Z5054 u120 120),Z1712,Z1712⟩,⟨Z2687,(R Z5809 u38 38),Z2687,Z2687⟩,⟨Z3445,(R (R Z7178 u18 18) u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3690,(R (R Z7281 u18 18) u82 82),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4589 u38 38),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z1971 u110 110),(R (R (R Z5454 u36 36) u87 87) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2989 u42 42),Z6411,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z429,Z3863,(R Z7669 u110 110),Z429⟩,⟨Z1333,(R Z4813 u72 72),Z1333,Z1333⟩,⟨Z2193,(R Z5557 u38 38),Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R (R Z6756 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z580,Z4092,Z580,Z580⟩,⟨Z1480,Z4974,Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6987 u108 108),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4413,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5104 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z5872 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R (R Z7199 u18 18) u82 82),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R Z7218 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4428 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1796,(R Z5112 u120 120),Z1796,Z1796⟩,⟨Z2755,Z5995,Z2755,Z2755⟩⟩,⟨⟨(R u84 Z183 84),Z3697,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4609 u38 38) u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z1976 u110 110),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2995,Z6487,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7678 u108 108) u110 110),(R u65 Z446 65)⟩,⟨(R Z1340 u82 82),(R Z4821 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2212,Z5565,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,(R Z4112 u120 120),Z586,Z586⟩,⟨Z1496,(R Z4980 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R (R Z5720 u38 38) u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z7006,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R (R (R Z7234 u18 18) u82 82) u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4482,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1851,(R Z5140 u96 96),Z1851,Z1851⟩,⟨(R u63 Z2808 63),(R Z6081 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z7365 u108 108),(R u65 Z233 65)⟩,⟨Z1248,Z4688,Z1248,Z1248⟩,⟨(R Z2025 u111 111),(R Z5482 u87 87),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z3024 63),Z6595,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z3923,Z7712,Z486⟩,⟨Z1370,(R (R Z4862 u36 36) u72 72),Z1370,Z1370⟩,⟨Z2295,(R (R Z5605 u96 96) u120 120),Z2295,Z2295⟩,⟨Z3184,(R Z6864 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z620 15),Z4166,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1533,(R Z5004 u96 96),Z1533,Z1533⟩,⟨Z2594,(R (R Z5759 u36 36) u38 38),Z2594,Z2594⟩,⟨Z3328,(R (R Z7043 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R (R Z7250 u18 18) u82 82),(R u65 Z66 65)⟩,⟨Z935,(R Z4530 u96 96),Z935,Z935⟩,⟨(R Z1894 u38 38),(R Z5163 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z6159,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3793,(R Z7480 u108 108),Z300⟩,⟨Z1285,(R (R Z4740 u72 72) u96 96),Z1285,Z1285⟩,⟨Z2095,(R Z5518 u120 120),Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R (R Z6673 u108 108) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,(R Z4002 u72 72),(R Z7763 u110 110),Z506⟩,⟨Z1404,Z4907,Z1404,Z1404⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5650 u120 120),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3224 u110 110),(R (R Z6901 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z669,(R (R Z4334 u38 38) u87 87),Z669,Z669⟩,⟨(R Z1630 u24 24),(R (R Z5026 u38 38) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,(R Z5788 u36 36),Z2647,Z2647⟩,⟨Z3397,(R Z7123 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R (R Z7269 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4571 u36 36),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1923,(R (R Z5434 u38 38) u87 87),Z1923,Z1923⟩,⟨(R u113 Z2958 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3831,(R Z7638 u108 108),(R Z377 u24 24)⟩,⟨Z1311,(R Z4766 u72 72),Z1311,Z1311⟩,⟨(R u106 Z2171 106),(R Z5541 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3097,(R Z6727 u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z555 79),Z4074,Z7832,(R u79 Z555 79)⟩,⟨Z1447,(R Z4960 u87 87),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R Z5677 u38 38) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z6938,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z4381 u36 36),Z708,Z708⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5091 u87 87) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,(R Z5825 u120 120),Z2700,Z2700⟩,⟨Z3458,(R (R Z7185 u18 18) u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R (R (R Z7222 u18 18) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R Z4436 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,(R Z5117 u36 36),Z1800,Z1800⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6011 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R (R Z7290 u18 18) u82 82),(R u1 Z195 1)⟩,⟨Z1141,(R Z4616 u38 38),Z1141,Z1141⟩,⟨Z1981,(R (R Z5465 u36 36) u87 87),Z1981,Z1981⟩,⟨(R u106 Z3003 106),Z6539,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z459,Z3878,Z7687,Z459⟩,⟨Z1345,(R (R Z4827 u72 72) u96 96),Z1345,Z1345⟩,⟨Z2231,(R Z5578 u120 120),Z2231,Z2231⟩,⟨(R u63 Z3140 63),(R Z6788 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,Z4120,Z594,Z594⟩,⟨Z1501,Z4985,Z1501,Z1501⟩,⟨(R u49 Z2543 49),(R Z5726 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7021,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,(R (R Z7238 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4506,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1860,(R Z5147 u96 96),Z1860,Z1860⟩,⟨(R u63 Z2820 63),Z6095,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3745,(R Z7383 u108 108),Z244⟩,⟨Z1261,Z4702,Z1261,Z1261⟩,⟨Z2030,(R Z5487 u87 87),Z2030,Z2030⟩,⟨(R u63 Z3035 63),(R Z6611 u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z492 106),Z3943,Z7716,(R u106 Z492 106)⟩,⟨Z1382,(R (R Z4868 u38 38) u72 72),Z1382,Z1382⟩,⟨Z2318,(R Z5611 u36 36),Z2318,Z2318⟩,⟨Z3194,(R Z6875 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z631 15),Z4182,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u86 Z1544 86),(R Z5010 u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2609 49),(R (R Z5765 u36 36) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3355,(R (R Z7047 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7255 u18 18) u82 82),Z88⟩,⟨(R u84 Z951 84),(R (R Z4542 u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1900,Z5178,Z1900,Z1900⟩,⟨(R u49 Z2926 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3810,Z7576,(R u15 Z309 15)⟩,⟨Z1289,(R Z4745 u72 72),Z1289,Z1289⟩,⟨(R Z2105 u42 42),(R Z5522 u36 36),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3074,(R Z6683 u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4014 u38 38) u72 72),(R Z7788 u108 108),(R u15 Z518 15)⟩,⟨Z1413,(R Z4911 u36 36),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5655 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R (R Z6907 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z679,(R Z4350 u87 87),Z679,Z679⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5031,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5794 u38 38),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3413,(R Z7154 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3670,(R (R (R Z7274 u18 18) u82 82) u110 110),Z139⟩,⟨(R Z1046 u22 22),(R (R Z4579 u36 36) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1956,(R (R Z5444 u36 36) u87 87),Z1956,Z1956⟩,⟨Z2969,Z6267,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z408 1),Z3847,Z7642,(R u1 Z408 1)⟩,⟨Z1318,(R (R (R Z4803 u36 36) u72 72) u87 87),Z1318,Z1318⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R Z5548 u36 36) u120 120),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3108,(R Z6744 u110 110),Z3108,Z3108⟩⟩,⟨⟨Z567,(R Z4082 u36 36),(R (R Z7844 u108 108) u110 110),Z567⟩,⟨Z1464,(R Z4965 u87 87),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z5693,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6975,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4385 u38 38),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u106 Z1755 106),(R Z5096 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2719 49),Z5830,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R (R Z7190 u18 18) u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R (R Z7226 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4458 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,(R Z5127 u96 96),Z1813,Z1813⟩,⟨(R u86 Z2788 86),Z6031,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,Z7333,(R u1 Z211 1)⟩,⟨Z1235,(R Z4638 u120 120),Z1235,Z1235⟩,⟨Z2001,(R (R Z5471 u36 36) u87 87),Z2001,Z2001⟩,⟨(R u106 Z3007 106),(R Z6555 u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z471,Z3882,(R Z7701 u110 110),Z471⟩,⟨Z1355,(R (R Z4838 u72 72) u96 96),Z1355,Z1355⟩,⟨(R (R Z2238 u108 108) u111 111),Z5586,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3154 127),Z6817,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,⟨Z1507,(R Z4991 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R Z5738 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z7029 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z7242 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4515 u36 36) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1867,(R Z5152 u36 36),Z1867,Z1867⟩,⟨(R (R Z2855 u87 87) u120 120),Z6123,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3756,Z7426,(R (R Z270 u22 22) u38 38)⟩,⟨Z1267,(R Z4726 u120 120),Z1267,Z1267⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5500 u87 87) u120 120),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z6635 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z3973 u72 72),Z7720,(R u106 Z498 106)⟩,⟨Z1392,(R (R Z4874 u38 38) u72 72),Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5617 u38 38),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3199,(R (R Z6884 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R Z4318 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5015 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z5776 u36 36) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3373,(R (R Z7051 u18 18) u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R (R (R Z7260 u18 18) u82 82) u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4550 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1911,(R Z5418 u87 87),Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3816,(R Z7584 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨Z1295,(R Z4750 u72 72),Z1295,Z1295⟩,⟨(R u106 Z2112 106),Z5531,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,Z6713,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4038 u72 72) u120 120),Z7822,(R u15 Z530 15)⟩,⟨Z1423,Z4919,Z1423,Z1423⟩,⟨(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),(R Z5662 u96 96),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112)⟩,⟨(R u63 Z3234 63),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R Z4361 u87 87),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5044 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R Z5805 u38 38),Z2681,Z2681⟩,⟨Z3434,(R (R Z7175 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,(R (R (R Z7278 u18 18) u82 82) u108 108),(R Z163 u36 36)⟩,⟨(R u86 Z1059 86),(R Z4585 u36 36),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1963,(R (R Z5451 u87 87) u120 120),Z1963,Z1963⟩,⟨(R Z2986 u42 42),Z6323,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z3858,(R Z7662 u108 108),(R u1 Z423 1)⟩,⟨Z1326,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1326,Z1326⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5553 u38 38),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3119,(R (R Z6752 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z574,(R Z4086 u38 38),Z574,Z574⟩,⟨Z1471,(R Z4970 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R Z5709 u36 36) u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6980,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4398,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1765,(R Z5101 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z5855,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R (R Z7195 u18 18) u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7230 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4472 u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1845,Z5136,Z1845,Z1845⟩,⟨(R u86 Z2798 86),Z6063,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3727,Z7346,(R u65 Z225 65)⟩,⟨Z1241,Z4674,Z1241,Z1241⟩,⟨Z2007,(R (R Z5476 u38 38) u87 87),Z2007,Z2007⟩,⟨(R u106 Z3011 106),Z6579,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z482 u42 42),Z3886,(R Z7707 u108 108),(R Z482 u42 42)⟩,⟨Z1362,(R (R Z4857 u72 72) u96 96),Z1362,Z1362⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z5596,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3165 127),(R Z6834 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4153 u38 38),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1516,Z5000,Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R (R Z5753 u36 36) u38 38),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R (R Z7038 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R (R Z7246 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4519 u38 38) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5157 u38 38),Z1871,Z1871⟩,⟨Z2871,Z6143,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z290 86),Z3769,Z7453,(R u86 Z290 86)⟩,⟨Z1274,(R (R Z4736 u72 72) u87 87),Z1274,Z1274⟩,⟨(R u112 Z2061 112),(R Z5508 u87 87),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 Z3056 127),(R Z6655 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R Z3978 u72 72),(R Z7726 u108 108),Z502⟩,⟨Z1397,(R Z4893 u72 72),Z1397,Z1397⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z5624 u38 38),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3210,Z6892,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4329 u36 36) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5020 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5781 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7264 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4559 u36 36),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1918,(R Z5429 u87 87),Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z3827,Z7634,Z366⟩,⟨Z1304,(R (R Z4757 u72 72) u96 96),Z1304,Z1304⟩,⟨Z2121,(R Z5536 u96 96),Z2121,Z2121⟩,⟨Z3093,Z6720,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),Z4050,(R Z7826 u108 108),(R u79 Z544 79)⟩,⟨(R u84 Z1434 84),(R (R Z4955 u87 87) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2510 49),(R Z5670 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R Z4366 u87 87),Z694,Z694⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5055 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2688 84),(R (R Z5814 u38 38) u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3451,(R (R Z7179 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z176,Z3691,(R (R Z7282 u18 18) u82 82),Z176⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4590 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1972 u110 110),(R (R (R Z5455 u38 38) u87 87) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2990 u42 42),Z6415,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7670,(R u65 Z434 65)⟩,⟨(R Z1335 u82 82),(R (R Z4815 u72 72) u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2203,(R Z5558 u38 38),Z2203,Z2203⟩,⟨(R Z3123 u108 108),(R (R Z6757 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z581,Z4098,Z581,Z581⟩,⟨Z1490,(R Z4976 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R (R Z5715 u36 36) u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,(R Z6988 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),Z4415,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R Z5105 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z5955,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,(R (R Z7201 u18 18) u82 82),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R (R Z7219 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R Z4430 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1797,Z5113,Z1797,Z1797⟩,⟨Z2764,Z5999,Z2764,Z2764⟩⟩,⟨⟨(R u84 Z187 84),Z3699,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4610 u38 38) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1977,(R (R Z5462 u87 87) u96 96),Z1977,Z1977⟩,⟨(R u106 Z2997 106),Z6495,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R Z7682 u110 110),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z4823 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2214,Z5572,Z2214,Z2214⟩,⟨(R u63 Z3128 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z588,Z4114,Z588,Z588⟩,⟨Z1497,(R Z4981 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z7011 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R (R Z7235 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4490,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1854,(R Z5142 u96 96),Z1854,Z1854⟩,⟨(R u63 Z2811 63),(R Z6083 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,Z7368,(R u65 Z237 65)⟩,⟨Z1254,Z4690,Z1254,Z1254⟩,⟨(R Z2027 u111 111),(R Z5483 u87 87),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z3025 63),Z6603,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z488,(R Z3931 u96 96),(R Z7713 u108 108),Z488⟩,⟨Z1371,(R (R (R Z4865 u36 36) u72 72) u120 120),Z1371,Z1371⟩,⟨Z2300,(R Z5606 u96 96),Z2300,Z2300⟩,⟨Z3185,Z6868,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R Z5006 u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R Z7044 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u65 Z68 65)⟩,⟨Z937,(R Z4532 u96 96),Z937,Z937⟩,⟨(R Z1896 u38 38),(R Z5164 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2914 49),Z6163,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,Z7567,(R u15 Z302 15)⟩,⟨Z1286,(R (R Z4741 u36 36) u72 72),Z1286,Z1286⟩,⟨Z2099,Z5519,Z2099,Z2099⟩,⟨Z3068,(R (R Z6675 u108 108) u110 110),Z3068,Z3068⟩⟩,⟨⟨Z512,(R (R Z4006 u72 72) u96 96),Z7781,Z512⟩,⟨Z1406,Z4908,Z1406,Z1406⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z5652,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3225,(R (R Z6904 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z671,(R (R Z4335 u38 38) u87 87),Z671,Z671⟩,⟨(R Z1631 u24 24),(R Z5027 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2652,(R Z5790 u38 38),Z2652,Z2652⟩,⟨Z3399,(R Z7124 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7271 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z1023,(R Z4572 u36 36),Z1023,Z1023⟩,⟨Z1951,(R (R Z5440 u87 87) u120 120),Z1951,Z1951⟩,⟨Z2961,(R (R Z6231 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z378 u24 24),Z3832,(R Z7639 u110 110),(R Z378 u24 24)⟩,⟨(R Z1314 u18 18),(R Z4767 u72 72),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2172 106),(R (R Z5542 u36 36) u38 38),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3099,(R (R Z6731 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),(R Z4078 u96 96),(R (R Z7833 u108 108) u110 110),(R u79 Z556 79)⟩,⟨Z1452,(R Z4961 u87 87),Z1452,Z1452⟩,⟨(R u49 Z2522 49),(R Z5678 u38 38),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),(R Z6941 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,(R Z4382 u36 36),Z709,Z709⟩,⟨(R u106 Z1749 106),(R (R Z5092 u36 36) u87 87),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2706 49),Z5826,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R (R Z7186 u18 18) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R (R (R Z7223 u18 18) u82 82) u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4438,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5118 u38 38),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6015 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3718,(R (R Z7291 u18 18) u82 82),(R u1 Z199 1)⟩,⟨Z1142,(R Z4618 u38 38),Z1142,Z1142⟩,⟨Z1989,(R (R Z5467 u36 36) u87 87),Z1989,Z1989⟩,⟨Z3004,Z6543,Z3004,Z3004⟩⟩,⟨⟨Z460,Z3879,Z7697,Z460⟩,⟨Z1349,(R (R Z4828 u36 36) u72 72),Z1349,Z1349⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨(R u127 Z3151 127),Z6806,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,(R Z4130 u87 87),Z602,Z602⟩,⟨Z1503,(R Z4988 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z5727 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7022 u108 108),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7239 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4510,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1863,(R (R Z5148 u36 36) u38 38),Z1863,Z1863⟩,⟨(R u63 Z2826 63),(R (R Z6103 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3746,(R Z7389 u108 108),Z247⟩,⟨Z1262,Z4706,Z1262,Z1262⟩,⟨Z2040,(R Z5494 u87 87),Z2040,Z2040⟩,⟨(R u63 Z3036 63),(R Z6615 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z495 106),Z3955,Z7717,(R u106 Z495 106)⟩,⟨Z1388,(R (R Z4870 u38 38) u72 72),Z1388,Z1388⟩,⟨Z2319,(R (R Z5614 u36 36) u120 120),Z2319,Z2319⟩,⟨Z3195,(R Z6876 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),(R Z5011 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),(R Z5766 u36 36),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R (R Z7256 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u84 Z952 84),(R (R Z4544 u96 96) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1901,(R Z5190 u120 120),Z1901,Z1901⟩,⟨(R u49 Z2927 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3811,Z7577,(R u15 Z320 15)⟩,⟨Z1291,(R Z4746 u72 72),Z1291,Z1291⟩,⟨(R Z2107 u42 42),(R Z5523 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3079,(R Z6691 u110 110),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z519 15),(R Z4018 u72 72),(R Z7798 u108 108),(R u15 Z519 15)⟩,⟨(R Z1418 u20 20),(R Z4912 u38 38),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u112 Z2500 112),(R Z5657 u96 96),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R Z3229 u110 110),(R (R Z6909 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z680,(R (R Z4357 u87 87) u120 120),Z680,Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5033 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5795 u38 38),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3417,(R Z7164 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R (R Z7275 u18 18) u82 82),Z141⟩,⟨(R Z1048 u22 22),(R Z4582 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1957,(R (R Z5445 u38 38) u87 87),Z1957,Z1957⟩,⟨Z2978,Z6287,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7653,(R u1 Z411 1)⟩,⟨Z1320,(R (R (R Z4804 u38 38) u72 72) u87 87),Z1320,Z1320⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z5549 u36 36),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3110,(R (R Z6748 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z568,(R Z4083 u36 36),(R (R Z7845 u108 108) u110 110),Z568⟩,⟨Z1465,Z4966,Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R Z5706 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z6977 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4386 u38 38),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u106 Z1756 106),(R Z5097 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2727 113),Z5831,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R (R Z7191 u18 18) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R (R Z7227 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4462,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1814,(R Z5128 u36 36),Z1814,Z1814⟩,⟨(R u86 Z2789 86),(R (R Z6035 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3724,Z7341,(R u1 Z212 1)⟩,⟨Z1236,Z4642,Z1236,Z1236⟩,⟨Z2002,(R (R Z5472 u36 36) u87 87),Z2002,Z2002⟩,⟨(R u106 Z3008 106),Z6559,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z473,Z3883,Z7702,Z473⟩,⟨Z1356,(R Z4848 u72 72),Z1356,Z1356⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5587 u96 96),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3162 127),Z6818,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4146 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1510,(R Z4992 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R (R Z5750 u96 96) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R Z7031 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R (R (R Z7243 u18 18) u82 82) u108 108),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4516 u36 36) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1868 u108 108),(R (R Z5154 u36 36) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2860,Z6131,Z2860,Z2860⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,(R Z7429 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,Z4730,Z1268,Z1268⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5501 u87 87),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3049 127),(R Z6639 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z499,(R Z3974 u72 72),(R (R Z7723 u108 108) u110 110),Z499⟩,⟨Z1393,(R (R Z4875 u38 38) u72 72),Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5619 u38 38),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3200,Z6885,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R Z4322 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5016 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z5777 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R (R Z7052 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4552 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1912,(R (R Z5420 u87 87) u96 96),Z1912,Z1912⟩,⟨(R u113 Z2943 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3817,Z7585,Z354⟩,⟨Z1298,(R (R Z4753 u72 72) u87 87),Z1298,Z1298⟩,⟨(R u106 Z2113 106),(R (R Z5532 u36 36) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R (R Z6714 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z531 15),(R Z4042 u72 72),(R (R Z7823 u108 108) u110 110),(R u15 Z531 15)⟩,⟨(R u84 Z1428 84),Z4920,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R (R Z5663 u36 36) u38 38),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,⟨(R u63 Z3235 63),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,(R Z4362 u87 87),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5045,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),(R Z5806 u38 38),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3437,(R (R Z7176 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3686,(R (R (R Z7279 u18 18) u82 82) u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨Z1069,(R Z4586 u36 36),Z1069,Z1069⟩,⟨Z1966,(R Z5452 u87 87),Z1966,Z1966⟩,⟨Z2987,(R Z6329 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z424 1),Z3860,Z7667,(R u1 Z424 1)⟩,⟨Z1327,(R (R Z4811 u72 72) u87 87),Z1327,Z1327⟩,⟨Z2189,(R Z5554 u38 38),Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R (R Z6753 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z576,(R Z4087 u38 38),Z576,Z576⟩,⟨Z1478,Z4971,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R (R Z5711 u36 36) u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6981,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4402,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,Z5102,Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z5856,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R (R Z7231 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z758,(R Z4474 u36 36),Z758,Z758⟩,⟨Z1847,Z5137,Z1847,Z1847⟩,⟨(R u86 Z2799 86),Z6067,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7349 u110 110),(R u65 Z226 65)⟩,⟨Z1242,Z4676,Z1242,Z1242⟩,⟨Z2009,(R (R (R Z5478 u38 38) u87 87) u120 120),Z2009,Z2009⟩,⟨Z3013,(R Z6583 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R Z483 u42 42),(R Z3895 u72 72),(R Z7708 u110 110),(R Z483 u42 42)⟩,⟨Z1364,(R (R Z4858 u72 72) u96 96),Z1364,Z1364⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R Z5598 u36 36) u96 96),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3166 127),(R Z6835 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4154 u38 38),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1519,Z5001,Z1519,Z1519⟩,⟨(R u113 Z2573 113),(R (R Z5755 u36 36) u38 38),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R (R Z7040 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R (R Z7247 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4520 u38 38) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5159 u38 38),Z1886,Z1886⟩,⟨(R Z2881 u24 24),Z6147,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z292 86),Z3771,Z7462,(R u86 Z292 86)⟩,⟨Z1280,(R Z4737 u72 72),Z1280,Z1280⟩,⟨(R u112 Z2067 112),(R Z5510 u96 96),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 Z3057 127),(R Z6659 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3990 u72 72) u87 87),(R Z7727 u110 110),(R u106 Z503 106)⟩,⟨Z1398,(R (R Z4901 u72 72) u120 120),Z1398,Z1398⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z5627,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3214,Z6894,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4330 u36 36) u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),(R Z5021 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),(R Z5782 u36 36),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z7111,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7265 u18 18) u82 82),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4560 u36 36),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1919,(R Z5430 u87 87),Z1919,Z1919⟩,⟨(R u113 Z2953 113),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z368,Z3828,Z7635,Z368⟩,⟨Z1307,(R (R Z4758 u36 36) u72 72),Z1307,Z1307⟩,⟨Z2122,(R Z5537 u96 96),Z2122,Z2122⟩,⟨Z3094,Z6722,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z545 79),Z4052,(R Z7828 u110 110),(R u79 Z545 79)⟩,⟨(R u84 Z1435 84),(R (R Z4956 u36 36) u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2511 49),(R Z5671 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6923,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4370,Z695,Z695⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5056,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2689 84),(R (R Z5815 u38 38) u120 120),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3452,(R (R Z7181 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3692,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),(R u84 Z177 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4591 u38 38),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1973,(R (R Z5456 u87 87) u96 96),Z1973,Z1973⟩,⟨(R Z2991 u42 42),Z6451,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,Z7672,(R u65 Z437 65)⟩,⟨(R Z1336 u82 82),(R (R Z4816 u36 36) u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2204,Z5560,Z2204,Z2204⟩,⟨Z3124,(R (R Z6758 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z582,Z4100,Z582,Z582⟩,⟨Z1491,Z4977,Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z5716 u36 36) u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z6989,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4418,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R Z5106 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z5959,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R (R Z7215 u18 18) u82 82),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,(R (R Z7220 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R Z4432 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z5114,Z1798,Z1798⟩,⟨(R Z2775 u22 22),Z6003,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z189 u72 72),Z3701,(R (R (R Z7288 u18 18) u82 82) u110 110),(R Z189 u72 72)⟩,⟨(R u86 Z1122 86),(R (R Z4611 u38 38) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1978,(R (R Z5463 u87 87) u96 96),Z1978,Z1978⟩,⟨Z2998,Z6531,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R Z7683 u110 110),(R u65 Z452 65)⟩,⟨Z1343,(R Z4824 u72 72),Z1343,Z1343⟩,⟨Z2229,(R Z5574 u120 120),Z2229,Z2229⟩,⟨(R u63 Z3136 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,⟨Z1499,(R Z4982 u38 38),Z1499,Z1499⟩,⟨Z2541,(R (R Z5723 u38 38) u96 96),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7017 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R (R Z7236 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4494,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1856,(R (R Z5145 u96 96) u120 120),Z1856,Z1856⟩,⟨(R u63 Z2814 63),(R Z6087 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7372 u108 108),(R u65 Z238 65)⟩,⟨Z1259,Z4692,Z1259,Z1259⟩,⟨(R Z2028 u111 111),(R (R Z5485 u87 87) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z3030 63),Z6607,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z3935 u36 36),(R Z7714 u110 110),(R u106 Z489 106)⟩,⟨Z1376,(R (R Z4866 u36 36) u72 72),Z1376,Z1376⟩,⟨Z2312,(R Z5607 u96 96),Z2312,Z2312⟩,⟨Z3186,(R Z6869 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),(R Z5007 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),(R Z5762 u36 36),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R (R Z7045 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4534 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5166,Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3797,(R Z7573 u108 108),(R u15 Z305 15)⟩,⟨Z1287,(R (R Z4742 u38 38) u72 72),Z1287,Z1287⟩,⟨Z2102,Z5520,Z2102,Z2102⟩,⟨Z3071,(R Z6679 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4008 u72 72) u96 96),(R Z7782 u108 108),(R u15 Z513 15)⟩,⟨Z1407,Z4909,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5653 u36 36) u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),(R (R Z6905 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z676,(R Z4338 u87 87),Z676,Z676⟩,⟨Z1659,(R Z5028 u38 38),Z1659,Z1659⟩,⟨Z2658,(R Z5791 u38 38),Z2658,Z2658⟩,⟨Z3403,(R Z7133 u110 110),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R (R Z7272 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z4577 u36 36) u120 120),Z1037,Z1037⟩,⟨Z1953,(R Z5441 u87 87),Z1953,Z1953⟩,⟨Z2965,Z6255,Z2965,Z2965⟩⟩,⟨⟨(R Z379 u24 24),Z3842,Z7640,(R Z379 u24 24)⟩,⟨Z1315,(R (R Z4801 u72 72) u87 87),Z1315,Z1315⟩,⟨(R u106 Z2182 106),(R Z5543 u36 36),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3101,Z6737,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R Z4080 u96 96),(R Z7834 u108 108),(R u79 Z557 79)⟩,⟨Z1455,(R (R Z4963 u87 87) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2524 49),(R Z5679 u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6960,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R Z4383 u36 36),Z714,Z714⟩,⟨(R u106 Z1752 106),(R (R Z5093 u38 38) u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),Z5827,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R (R Z7187 u18 18) u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R Z7224 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4446,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z5125,Z1809,Z1809⟩,⟨(R (R Z2779 u22 22) u38 38),Z6019,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R (R Z7292 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),Z4626,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1990,(R (R Z5468 u36 36) u87 87),Z1990,Z1990⟩,⟨(R u106 Z3005 106),Z6547,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z462,Z3880,Z7698,Z462⟩,⟨Z1350,(R (R Z4829 u38 38) u72 72),Z1350,Z1350⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5584 u120 120),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3152 127),Z6807,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z603,Z4134,Z603,Z603⟩,⟨Z1504,Z4989,Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z5730 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R (R Z7027 u108 108) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7240 u18 18) u82 82),Z35⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z4513 u36 36) u96 96),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1865 u108 108),(R Z5149 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2846 127),Z6107,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3747,Z7411,Z249⟩,⟨Z1264,(R Z4722 u120 120),Z1264,Z1264⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z5496 u87 87) u120 120),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3037 63),Z6623,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,(R Z3963 u120 120),(R Z7718 u108 108),Z496⟩,⟨Z1389,(R (R Z4871 u38 38) u72 72),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5615 u36 36),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3196,Z6882,Z3196,Z3196⟩⟩,⟨⟨Z643,Z4186,Z643,Z643⟩,⟨(R Z1549 u96 96),(R (R Z5012 u36 36) u38 38),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2621 113),(R Z5767 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R (R (R Z7049 u18 18) u82 82) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R (R Z7257 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u84 Z953 84),(R Z4546 u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1905,(R Z5191 u120 120),Z1905,Z1905⟩,⟨(R u49 Z2930 49),(R (R Z6191 u18 18) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,Z7580,(R u79 Z341 79)⟩,⟨Z1292,(R (R Z4748 u72 72) u120 120),Z1292,Z1292⟩,⟨(R Z2108 u42 42),(R Z5529 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3082,(R Z6695 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z524 15),(R Z4026 u72 72),Z7802,(R u15 Z524 15)⟩,⟨(R Z1419 u20 20),Z4916,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),(R (R Z5660 u96 96) u120 120),(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112)⟩,⟨(R u63 Z3232 63),(R (R Z6910 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R (R Z4358 u87 87) u120 120),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5802 u38 38),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3418,(R Z7165 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3682,(R (R Z7276 u18 18) u82 82),Z146⟩,⟨(R u86 Z1057 86),(R Z4583 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1960,(R Z5446 u87 87),Z1960,Z1960⟩,⟨Z2980,Z6307,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7656 u110 110),(R u1 Z414 1)⟩,⟨Z1321,(R (R Z4807 u72 72) u87 87),Z1321,Z1321⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5550 u36 36),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3115,(R (R Z6749 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z569,(R Z4084 u36 36),(R Z7847 u108 108),Z569⟩,⟨Z1467,(R Z4968 u96 96),Z1467,Z1467⟩,⟨(R u113 Z2528 113),Z5707,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6978 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4387 u38 38),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u106 Z1758 106),(R (R Z5099 u87 87) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2731 113),(R Z5835 u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R (R Z7192 u18 18) u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R (R Z7228 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4466,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5129 u38 38),Z1815,Z1815⟩,⟨Z2796,Z6043,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z213 1),Z3725,Z7344,(R u1 Z213 1)⟩,⟨Z1238,Z4644,Z1238,Z1238⟩,⟨Z2004,(R (R Z5473 u38 38) u87 87),Z2004,Z2004⟩,⟨Z3009,Z6563,Z3009,Z3009⟩⟩,⟨⟨Z476,Z3884,Z7705,Z476⟩,⟨Z1357,(R (R (R Z4849 u36 36) u72 72) u96 96),Z1357,Z1357⟩,⟨(R Z2241 u111 111),(R Z5588 u36 36),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),Z6822,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4148 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1512,(R Z4993 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2569 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z7035,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R (R (R Z7244 u18 18) u82 82) u110 110),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4517 u38 38) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1869 u108 108),(R Z5155 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2862,Z6135,Z2862,Z2862⟩⟩,⟨⟨(R u86 Z281 86),Z3765,Z7436,(R u86 Z281 86)⟩,⟨Z1271,Z4732,Z1271,Z1271⟩,⟨Z2057,(R (R Z5506 u87 87) u120 120),Z2057,Z2057⟩,⟨(R u127 Z3050 127),Z6643,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z3975 u72 72),(R Z7724 u108 108),(R u106 Z500 106)⟩,⟨Z1394,(R Z4881 u72 72),Z1394,Z1394⟩,⟨(R Z2347 u111 111),(R (R Z5622 u38 38) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3201,Z6889,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4326 u87 87) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5018 u36 36) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z5778 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,(R Z7063 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R Z7262 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4554 u36 36) u38 38),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1913,(R (R Z5421 u36 36) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2946 113),(R (R Z6207 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,Z3823,Z7586,Z357⟩,⟨Z1300,(R Z4754 u72 72),Z1300,Z1300⟩,⟨(R u106 Z2115 106),(R (R Z5533 u38 38) u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3091,Z6715,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z539 79),(R Z4044 u72 72),(R Z7824 u108 108),(R u79 Z539 79)⟩,⟨(R u84 Z1429 84),(R Z4952 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),(R Z5667 u36 36),(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u63 Z3237 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,(R Z4363 u87 87),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5049,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),(R (R Z5808 u38 38) u120 120),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3439,(R (R Z7177 u18 18) u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3688,(R (R Z7280 u18 18) u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1075 u87 87),(R Z4587 u36 36),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1969,(R Z5453 u87 87),Z1969,Z1969⟩,⟨(R Z2988 u42 42),Z6343,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R Z7668 u108 108),(R u1 Z426 1)⟩,⟨Z1330,(R (R Z4812 u72 72) u87 87),Z1330,Z1330⟩,⟨Z2191,(R (R Z5556 u38 38) u120 120),Z2191,Z2191⟩,⟨(R Z3121 u108 108),(R (R Z6754 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z579,(R Z4088 u38 38),Z579,Z579⟩,⟨Z1479,Z4973,Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R (R Z5712 u36 36) u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6985,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4410 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z5103,Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z5860 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3506,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R Z7232 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4476 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1848,(R (R Z5138 u36 36) u96 96),Z1848,Z1848⟩,⟨(R Z2800 u120 120),Z6071,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3732,Z7350,(R u65 Z227 65)⟩,⟨Z1245,(R Z4682 u120 120),Z1245,Z1245⟩,⟨Z2010,(R (R Z5479 u38 38) u87 87),Z2010,Z2010⟩,⟨Z3018,(R Z6587 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z484 u42 42),Z3903,Z7709,(R Z484 u42 42)⟩,⟨Z1366,(R (R (R Z4859 u36 36) u38 38) u72 72),Z1366,Z1366⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z5599 u38 38) u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3177,Z6838,Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4155 u38 38),Z618,Z618⟩,⟨(R u86 Z1531 86),(R (R Z5002 u36 36) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2575 113),(R (R Z5756 u36 36) u38 38),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R (R Z7041 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R (R Z7248 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z917,(R Z4522 u96 96),Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z5160 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2883 u24 24),(R Z6151 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u86 Z293 86),Z3773,(R Z7463 u108 108),(R u86 Z293 86)⟩,⟨Z1282,(R Z4738 u72 72),Z1282,Z1282⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5511 u36 36),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3061 127),Z6663,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z3994 u72 72),Z7730,(R u106 Z504 106)⟩,⟨Z1400,(R Z4903 u72 72),Z1400,Z1400⟩,⟨(R (R Z2371 u42 42) u48 48),Z5630,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨Z3216,Z6895,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4331 u36 36) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),(R Z5023 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z5786 u36 36) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R Z7114 u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4568 u36 36),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1920,(R (R Z5432 u87 87) u96 96),Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R (R Z6221 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,Z7636,(R Z374 u24 24)⟩,⟨(R Z1309 u18 18),(R (R Z4759 u38 38) u72 72),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2135,(R (R Z5539 u96 96) u120 120),Z2135,Z2135⟩,⟨Z3095,Z6725,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z550 79),(R Z4062 u87 87),(R Z7829 u110 110),(R u79 Z550 79)⟩,⟨(R u84 Z1440 84),(R (R Z4957 u38 38) u87 87),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2514 49),(R Z5674 u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),Z6926,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z702,Z4374,Z702,Z702⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5088 u87 87),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u84 Z2693 84),(R Z5816 u38 38),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3455,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3694,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u84 Z181 84)⟩,⟨(R u86 Z1112 86),(R Z4598 u38 38),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z1974 u110 110),(R (R Z5458 u87 87) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2992,Z6467,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R Z7673 u108 108),(R u65 Z440 65)⟩,⟨(R Z1338 u82 82),(R (R Z4817 u38 38) u72 72),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2205,Z5561,Z2205,Z2205⟩,⟨(R u63 Z3125 63),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z583,Z4102,Z583,Z583⟩,⟨Z1494,Z4978,Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R (R Z5717 u38 38) u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z6991,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4422,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),Z5107,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,(R (R Z5963 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3524,(R (R Z7216 u18 18) u82 82),Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41719 ok41719)
