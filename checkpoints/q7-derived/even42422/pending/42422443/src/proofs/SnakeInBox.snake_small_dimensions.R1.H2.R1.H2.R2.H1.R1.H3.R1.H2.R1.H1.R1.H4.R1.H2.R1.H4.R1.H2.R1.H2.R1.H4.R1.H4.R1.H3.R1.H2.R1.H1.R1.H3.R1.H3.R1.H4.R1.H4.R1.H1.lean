import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s31181 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 9002947954557074407474) (lf 155653)) (node (lf 121508719730829) (lf 9150566924451595370512) (lf 121508719730829) (lf 121508719730829)) (node (lf 1736836) (lf 9150666041026793046100) (lf 1736836) (lf 1736836)) (node (lf 136905372803241) (lf 7305649320498383061004) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 756683911430455428) (lf 3440961) (lf 8707908153360427843666) (lf 756683911430455428)) (node (lf 88859811120682653817520134) (lf 6862945485923151052828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936862535504150670) (lf 1062930883168428052) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111225898279995991999184976) (lf 90169885884436) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 25841409253391) (lf 8855274917277769089064) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650899) (lf 1062964968028889170) (lf 16577650899) (lf 16577650899)) (node (lf 7986798679) (lf 97867541135396) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 119852807847971) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 1080981565829988396) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 9002776794681489833992) (lf 876645) (lf 876645)) (node (lf 139105067049149) (lf 8560280133385698639910) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3326229) (lf 9002920938456868274236) (lf 872488965)) (node (lf 10551960966120767406094) (lf 7822176175558769311768) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7047094343) (lf 12818907144) (lf 7047094343) (lf 7047094343)) (node (lf 16040943787) (lf 97865930522636) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3408207) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241189) (lf 981870486713892892) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948559) (lf 909832139498405930) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 111060607123476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233932) (lf 3441021) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12550856883) (lf 9150539916047970631720) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 7674476113383164837896) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 8117396144929766834212) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893321) (lf 6420169578360718196752) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487963) (lf 7822347324439237607470) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 8707854088174666743850) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8117513257211776352326) (lf 1006706695)) (node (lf 2214797329) (lf 783709903146827800) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 1098953083654496264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623227781164) (lf 8560117989505461846028) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 81000834017453136398098436) (lf 3473751) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 128105521160329) (lf 963856087936237596) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410819158163) (lf 15839256684) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 7748542319452104507412) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 963859940119330832) (lf 12013756563) (lf 12013756563)) (node (lf 16443220153) (lf 1080959575597105196) (lf 16443220153) (lf 16443220153)) (node (lf 51133398294557) (lf 8117233999950018412552) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 7748542328248197529636) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 819734300642869264) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9298276005921082507318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 8707773004689676255240) (lf 7449944167) (lf 7449944167)) (node (lf 2023663) (lf 115461338054716) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 8707854105766852788298) (lf 7305658333200028598407)) (node (lf 1400995) (lf 1134990677303197720) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 1044940126306500620) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 9002920912068589207564) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723143) (lf 3260771) (lf 5301723143) (lf 5301723143)) (node (lf 1053944579064422562) (lf 92364077367336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416787) (lf 1044943972181205062) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 9003056024455457079316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537345173) (lf 136350381572140) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957927) (lf 116553870311468) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 8707601867903835865096) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 9003001990056021557284) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 981863889644388368) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 1117010363385823308) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (node (lf 2105585) (lf 115462680232016) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7748569360841078079544) (lf 1106053)) (node (lf 8117414157133615939724) (lf 6198808653873847435288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 8117306059743079727116) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1138699) (lf 3547567) (lf 9003056064037875679324) (lf 1138699)) (node (lf 100616656707719) (lf 7895963154052764991516) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 891802892548751396) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323209296) (lf 7453223277486374420500) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728584) (lf 3342709) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1360147563759845390) (lf 954855485617045544) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16577650839) (lf 1062977068226936936) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 111061680865316) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 1080980466318344227) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 1117012562409111596) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 108860778528776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 101166478721066) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 8117513251714218213436) (lf 2483134469)) (node (lf 1564833) (lf 9150341748868272947224) (lf 1564833) (lf 1564833)) (node (lf 180326886932550) (lf 909832137216704520) (lf 180326886932550) (lf 180326886932550)) (node (lf 1941613) (lf 111060070252556) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 31338833158153) (lf 783712102170083356) (lf 31338833158153) (lf 31338833158153)) (node (lf 131955422773392) (lf 1044928579018416170) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255348851) (lf 127553281785876) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 16308986035) (lf 9150548923247225389096) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439131) (lf 8707493781512778776584) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710125199416) (lf 7453331372673524531236) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393365) (lf 7895909104260166680592) (lf 12416393365) (lf 12416393365)) (node (lf 11585104750433446215706) (lf 9150539919346505515054) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 8117414143935113560072) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 127555295051826) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 8707854103567829532742) (lf 4764852231)) (node (lf 10805813393) (lf 819738700165857304) (lf 10805813393) (lf 10805813393)) (node (lf 128657491869899) (lf 738667311078342668) (lf 128657491869899) (lf 128657491869899)) (node (lf 1135039063399416036) (lf 9002857861673805905932) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3391835) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8560118005452542083208) (lf 1134992876326453276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1089990970819895442) (lf 909832140035276850) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2007157) (lf 9002920916466635718676) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 89620667007004) (lf 1220629) (lf 1220629)) (node (lf 16443220133) (lf 927841584031383596) (lf 16443220133) (lf 16443220133)) (node (lf 68725718556749) (lf 6125057697579801018376) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615675) (lf 9002920925262728740900) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1080943082922672144) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 963883575726948428) (lf 4094124077) (lf 4094124077)) (node (lf 7449927719) (lf 8707800026287440527368) (lf 7449927719) (lf 7449927719)) (node (lf 2105473) (lf 134153036005436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1677795335) (lf 3309875) (lf 8117513262709334491216) (lf 1677795335)) (node (lf 10773348923201055662114) (lf 7896161310237346398232) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 100949364644900102929465414) (lf 12819005460) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 8707800028486463782924) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3178861) (lf 9731956871) (lf 9731956871)) (node (lf 33538124898341) (lf 981877083783659560) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810645) (lf 936859779543466058) (lf 1810645) (lf 1810645)) (node (lf 16980582645) (lf 6936723459416915230756) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 954858789453594670) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 136347495530540) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 6789149491433807593480) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 101166210285606) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 7896134284241535614992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 1135043453861691468) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 7453151215494289850380) (lf 8121032805) (lf 8121032805)) (node (lf 3219847) (lf 134154378182736) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 8707809059874974351416) (lf 1138823)) (node (lf 270359) (lf 8855139800492854706200) (lf 270359) (lf 270359)) (node (lf 56630687883271) (lf 1564767) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 91268860657676) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3539273) (lf 2885804043) (lf 2885804043)) (node (lf 6715398561535624495238) (lf 9297915703657241051164) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965263) (lf 945846088077295652) (lf 7583965263) (lf 7583965263)) (node (lf 132507192074449) (lf 8560027921910960783380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 855780147877691534) (lf 1134999473396219944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150809) (lf 6051162634893771505672) (lf 14430150809) (lf 14430150809)) (node (lf 16577781975) (lf 127554355527716) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 684626313297985552) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 1135043453861691436) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876131) (lf 120955406614536) (lf 1876131) (lf 1876131)) (node (lf 139104127525053) (lf 114360618450986) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 9003002003250161090620) (lf 11074084997)) (node (lf 1237135) (lf 83567984345112) (lf 1237135) (lf 1237135)) (node (lf 180326886932488) (lf 945830694914506760) (lf 180326886932488) (lf 180326886932488)) (node (lf 68727060930605) (lf 127552744914956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 3277139) (lf 42333143965709) (lf 42333143965709)) (node (lf 10920940896786378440712) (lf 819740899189112860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63228026183699) (lf 13289119814) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332435) (lf 7748479269057321205780) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (node (lf 12416606357) (lf 9298140890235679752232) (lf 12416606357) (lf 12416606357)) (node (lf 1126020867820241098) (lf 81372987424776) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16712114409) (lf 8560136017098110894116) (lf 16712114409) (lf 16712114409))) (node (node (lf 6789122479188201341064) (lf 7600815242275805528080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393267) (lf 963870381587398710) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 7453376393276635529224) (lf 16443580645) (lf 16443580645)) (node (lf 14093889000144529899614) (lf 111063023042616) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 7748569370736682729546) (lf 10134560903)) (node (lf 1319057) (lf 837753098675372056) (lf 1319057) (lf 1319057)) (node (lf 51132727140427) (lf 9396019212) (lf 51132727140427) (lf 51132727140427)) (node (lf 138554573168868) (lf 8117459182130410602508) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798148) (lf 3244381) (lf 85771571798148) (lf 85771571798148)) (node (lf 32438747504683) (lf 9298113862040845713436) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 909835989198389318) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306045013) (lf 8707800032884510294036) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046451145187346) (lf 819747502097350696) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1098979476094877844) (lf 1116992771199516716) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12839492372788973043788) (lf 6789140484234552836104) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980599003) (lf 8707800041680603316260) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 9150368766067990708240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1135020364117164108) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 8707809033486695284744) (lf 15638257863) (lf 15638257863)) (node (lf 8658034801) (lf 127556637229126) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2751602697) (lf 3506487) (lf 8560280156475442823248) (lf 2751602697)) (node (lf 11342749829) (lf 9298113859841822457880) (lf 11342749829) (lf 11342749829)) (node (lf 131405666967755) (lf 909832138022010900) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911055) (lf 8707809035685718540300) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3342701) (lf 13892706443) (lf 13892706443)) (node (lf 59927477723179) (lf 7600842277067709333544) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482325) (lf 1062960569982378058) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8707610890496253411364) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 1135002774548742190) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 1080977167783411756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 8707610875103090622472) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 127554489745446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 7896161305839299887120) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253529727008) (lf 8855401038958056620110) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8121032745) (lf 8559955859918876213260) (lf 8121032745) (lf 8121032745)) (node (lf 3293443) (lf 134154512400466) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 9003074058645175894072) (lf 1335435)) (node (lf 221199) (lf 6715371531134182948888) (lf 221199) (lf 221199)) (node (lf 126458200178887) (lf 666607518017028104) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846266603) (lf 93467883945996) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3293515) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 85767007600668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448785) (lf 1062939679261450276) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314385) (lf 93468420816916) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817673) (lf 3219847) (lf 114909770817673) (lf 114909770817673)) (node (lf 8781505959233624260750) (lf 9298086847040151207976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1745049) (lf 6789032397843495747592) (lf 1745049) (lf 1745049)) (node (lf 2039929) (lf 8117369123332002562084) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 8855121781696298680336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 963865983540887598) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 8117369107938839773192) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 129753781469226) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1155205) (lf 3440927) (lf 9002920943954426413126) (lf 1155205)) (node (lf 1318945) (lf 1080947480969183256) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 1044909887320743944) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824881924623630630956) (lf 7748434228663000907788) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168335497) (lf 8855274910680699322396) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 14093639762) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 8560181044298291658772) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 79167790276624) (lf 12013707411) (lf 12013707411)) (node (lf 16443138213) (lf 95662612267052) (lf 16443138213) (lf 16443138213)) (node (lf 1126020317460381850) (lf 7305577260705321746440) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956185273) (lf 8560181053094384680996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 8855193839290336739344) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 8855392018564662329398) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941733) (lf 9002902895471056437256) (lf 1941733) (lf 1941733)) (node (lf 2105535) (lf 127555697705016) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 8560235117180634153034) (lf 13355835527)) (node (lf 352291) (lf 963853888912982040) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 909832137485139980) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 7674755338759085572108) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3318163) (lf 5301739535) (lf 5301739535)) (node (lf 90068884532266470469812234) (lf 9298275991627431346204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1531274456545771540) (lf 945864779774967878) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 13724936101522781798484) (lf 8707809040083765051412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268876947) (lf 1116985074618228776) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 1080966172666970156) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788570325020) (lf 7674584199774221926408) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 16846250203) (lf 8707809048879858073636) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 7896044212248988041232) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570745373) (lf 1117009263874179148) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 120959835799626) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 9003074071839315427408) (lf 92919001325703)) (node (lf 30239724216359) (lf 9150666008041444212760) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967695) (lf 945837291984273428) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 9003001976861882023948) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403915789) (lf 7822239234749645635624) (lf 59926403915789) (lf 59926403915789)) (node (lf 12617996332616565440534) (lf 1062963868517261392) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147507) (lf 7674611236765148987428) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 113260637044812) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 1080980466318344236) (lf 1515577) (lf 1515577)) (node (lf 17248788689) (lf 6789167505832317108232) (lf 17248788689) (lf 17248788689)) (node (lf 139105067245805) (lf 7748542329347709157414) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638229) (lf 8043744265628499492880) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 9298276019115222040654) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 6272631652368769122316) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408135) (lf 129757942218856) (lf 3408135) (lf 3408135)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 8707809056576439468082) (lf 155655)) (node (lf 6936696433977169445004) (lf 9150666003643397701648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1867908) (lf 9298239993616737894484) (lf 1867908) (lf 1867908)) (node (lf 1117024664621465828) (lf 7453223273088327909388) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 756688309476966532) (lf 3473729) (lf 9003056058540317540434) (lf 756688309476966532)) (node (lf 100617059377319) (lf 756690504405811228) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071971074416656526) (lf 765702102982148132) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577380161132323242088) (lf 6789140490831622602772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82209907356971112272592904) (lf 3178869) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 61026049777679) (lf 9150422822457658785832) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 1044956072647655516) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 101166076067876) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 119857706909772) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 1117010363385823276) (lf 3825541145) (lf 3825541145)) (node (lf 942181) (lf 97865662087176) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 8707854085975643488294) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 7748569363040101335100) (lf 1409359877)) (node (lf 1319067) (lf 7895963151853741735960) (lf 1319067) (lf 1319067)) (node (lf 5436399625) (lf 860285394489851912) (lf 5436399625) (lf 5436399625)) (node (lf 16846250187) (lf 101164465455116) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3440975) (lf 11476885643) (lf 11476885643)) (node (lf 31338833174537) (lf 1080949679992438812) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 936842187357421610) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 114359142055956) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233928) (lf 3506557) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12282388627) (lf 9298113868637915480104) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 7748263089678137262088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 8560118002699601379364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393367) (lf 702640711807500304) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 7896161322331974303790) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 8707691939896383438856) (lf 7315726437) (lf 7315726437)) (node (lf 1056879) (lf 9003001993354556440618) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 8560235114981610897478) (lf 2617319431)) (node (lf 270361) (lf 7822203197156533583896) (lf 270361) (lf 270361)) (node (lf 99740291233316286277107722) (lf 860268902083624972) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 9002839847275296391180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3490135) (lf 86321394720907) (lf 86321394720907)) (node (lf 828755251310133384) (lf 981870486714155036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970954121427) (lf 16376127604) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315699) (lf 8117477200926966628372) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 756694357796782104) (lf 14161240211) (lf 14161240211)) (node (lf 12416491669) (lf 1116988373152940076) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605901) (lf 8559955857719852957704) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615731) (lf 8117477209723059650596) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 79169937834000) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 954865381221695546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 9002920909869565952008) (lf 7986815079) (lf 7986815079)) (node (lf 2023615) (lf 120958896275516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1122313) (lf 3522863) (lf 9003002010946742485066) (lf 1122313)) (node (lf 1466531) (lf 7822347312344609701912) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 1044912086343999500) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 7748569336651822268428) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3309923) (lf 5301985295) (lf 5301985295)) (node (lf 1053937981793255562) (lf 927833887449907240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916693) (lf 1062958376529264710) (lf 14295916693) (lf 14295916693)) (node (lf 16980549875) (lf 9003074038853966594068) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 138549404860460) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 117653516156972) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733455517) (lf 9002749773083725561864) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732084845) (lf 8707908128071660404772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569869) (lf 1080943082922934288) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 1135024762163740748) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584161895) (lf 81373255860236) (lf 7584161895) (lf 7584161895)) (node (lf 3162371) (lf 120960238452816) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8117504242315940200504) (lf 1138821)) (node (lf 8117414155484147122316) (lf 702645107706527768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839118407) (lf 9298239994716249522262) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621465768) (lf 8560027917512914272268) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1006739467) (lf 3162439) (lf 9003074078436385194076) (lf 1006739467)) (node (lf 127005875314855) (lf 8043537106642709839900) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465229) (lf 909832139095752740) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132188991568) (lf 7674584206371291693076) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512712200) (lf 3252619) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 96218744414351) (lf 963862685006004264) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108003719927611542) (lf 1062977062656868447) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130743) (lf 114360215797796) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 6198790635077291409424) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 1135026961187029036) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 111059801817096) (lf 1892581) (lf 1892581)) (node (lf 141304224522429) (lf 103365502009386) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 8560235109484052758588) (lf 2483200005)) (node (lf 1269911) (lf 9297915701458217795608) (lf 1269911) (lf 1269911)) (node (lf 180325276237832) (lf 909801897895477256) (lf 180325276237832) (lf 180325276237832)) (node (lf 68726792478797) (lf 114358605185036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957888523) (lf 3260753) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728185999397) (lf 7822203199355556839452) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 12819251250) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 129752305074196) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 9298122875837170237480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 9002641686692668473352) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 7674692301558441803812) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780617) (lf 9150287701274697891856) (lf 10805780617) (lf 10805780617)) (node (lf 11585104749883086422042) (lf 9298113871936450363438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7315693605) (lf 8560136001704948105224) (lf 7315693605) (lf 7315693605)) (node (lf 974959) (lf 129754318340146) (lf 974959) (lf 974959)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 9003002008747719229510) (lf 4765048839)) (node (lf 1319069) (lf 7822239225953552613400) (lf 1319069) (lf 1319069)) (node (lf 119860593516682) (lf 860280996711710732) (lf 119860593516682) (lf 119860593516682)) (node (lf 131957302051044) (lf 7453376395475658784780) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 3490139) (lf 79174300680324) (lf 79174300680324)) (node (lf 1044936279962468488) (lf 7822347314543632957468) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089990970954113170) (lf 936846585403932722) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867123) (lf 7748569341049868779540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496403) (lf 85766403620892) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443220117) (lf 954863182198259756) (lf 16443220117) (lf 16443220117)) (node (lf 51132995575837) (lf 6272631650169745866760) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255135803) (lf 7748569349845961801764) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1116971880478507024) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 981897974504865868) (lf 4094124061) (lf 4094124061)) (node (lf 6912794663) (lf 9002947931467330224136) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 114362497499206) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924421) (lf 3326259) (lf 8560235120479169036368) (lf 1140924421)) (node (lf 88255274378863047984037892) (lf 8043735262827291246616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465358) (lf 9932890132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 9002947933666353479692) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 24741897609229) (lf 1080956277062205480) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482325) (lf 945866978798223434) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 7453232293481722200100) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408773) (lf 981880387217866798) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669463) (lf 138546787221548) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135028616763703452) (lf 6936723444023752441864) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329235005) (lf 108862791794726) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 8855364976076177129488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094107681) (lf 8855392031758801862734) (lf 4094107681) (lf 4094107681)) (node (lf 8121098345) (lf 7674512144379207122956) (lf 8121098345) (lf 8121098345)) (node (lf 3227907) (lf 120960372670546) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8560280143281303289912) (lf 1204359)) (node (lf 270351) (lf 9150287705672744402968) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 860264503768612872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 7674593209172499939340) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 3162443) (lf 5033287691) (lf 5033287691)) (node (lf 8486322024707362447522) (lf 783712100156801052) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436465169) (lf 990882084351082532) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 8707601874500905631764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 3506553) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664260774) (lf 7822347321140702724136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2040023) (lf 6124949611188743929864) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 129753378816036) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 7600743184681767469072) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297257) (lf 7822239238048180518958) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 115460130095146) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1122437) (lf 3490077) (lf 9003056046445689634876) (lf 1122437)) (node (lf 1564823) (lf 927825091356885016) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 990896930509520904) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 129751768203276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 3293523) (lf 42334217707533) (lf 42334217707533)) (node (lf 10920940896786378424328) (lf 8855256896282189807644) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 102158438020456222141603906) (lf 13557555274) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 7453376399873705295892) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 16443187379) (lf 9150666016837537234984) (lf 16443187379) (lf 16443187379)) (node (lf 990912328639266970) (lf 6567707497755597504520) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 136905641238713) (lf 7674737337554715590692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 7822176171160722800656) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 1080963973643862070) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908965) (lf 7748524298456525225992) (lf 1908965) (lf 1908965)) (node (lf 2105595) (lf 114361557975096) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8560226109981379395658) (lf 11208302727)) (node (lf 1335331) (lf 7822257240352062128152) (lf 1335331) (lf 1335331)) (node (lf 59928820162635) (lf 860285394758287372) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 8560181039900245147660) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 25841543503883) (lf 8855401011470265925660) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158293) (lf 909835982755938374) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 9002947938064399990804) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981044251920580612) (lf 927833893154439208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675118133396) (lf 1135007169977434156) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12839352759550854397980) (lf 6936714436824497684488) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980598971) (lf 9002947946860493013028) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 9297942718657935556624) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 963886874261880908) (lf 4094009373) (lf 4094009373)) (node (lf 15638257831) (lf 9002956938666584981512) (lf 15638257831) (lf 15638257831)) (node (lf 1056889) (lf 129755660517446) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2751668233) (lf 3522871) (lf 9003002014245277368400) (lf 2751668233)) (node (lf 15369314469) (lf 8043744270026546003992) (lf 15369314469) (lf 15369314469)) (node (lf 114912858300559) (lf 909808494965243924) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 9002956940865608237068) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 59926403964941) (lf 7822203205952626606120) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832803989) (lf 945870277333106768) (lf 14832803989) (lf 14832803989)) (node (lf 16980549845) (lf 93469494558756) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691192343) (lf 1135002771931029550) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 1117005965339246636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810641) (lf 9002758780282980319240) (lf 1810641) (lf 1810641)) (node (lf 114852675792889672121417788) (lf 129753513033766) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 8855391997673941401616) (lf 103914386186381) (lf 103914386186381)) (node (lf 175930450870304) (lf 9298122896727891165262) (lf 175930450870304) (lf 175930450870304)) (node (lf 108807751488355205487820840) (lf 8707529812508821061644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 127558113624156) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 7748524327043827548220) (lf 1335443)) (node (lf 188431) (lf 6862945483724127797272) (lf 188431) (lf 188431)) (node (lf 117661570228358) (lf 860277697908342792) (lf 117661570228358) (lf 117661570228358)) (node (lf 15906726091) (lf 6936741460621285212172) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3342667) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 927827290380140572) (lf 1384489) (lf 1384489)) (node (lf 62127843418129) (lf 12819152934) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107210014928) (lf 101165002326036) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 720655664502898824) (lf 3375485) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 7896161319033439420456) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 6936606350433440595976) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 8707664933691781955620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598984) (lf 9150269686876188377104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614182553) (lf 1080959575597350958) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925283) (lf 9002812823478508863496) (lf 1925283) (lf 1925283)) (node (lf 9335178535360133824700) (lf 134151828045866) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3473695) (lf 7748569368537659473990) (lf 1220741)) (node (lf 2214830105) (lf 1116976278525018136) (lf 2214830105) (lf 2214830105)) (node (lf 50032947060747) (lf 1062954524547579912) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016382146554406048989228) (lf 9002812825677532119052) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128105521160359) (lf 9150422815860589019164) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 14765514844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 8707754996888236507156) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 89619861700624) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 927837185984806956) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 7453151213295266594824) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 8707755005684329529380) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107127819) (lf 9150341744470226436112) (lf 6107127819) (lf 6107127819)) (node (lf 138001260109979) (lf 9150539923744552026166) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 7748542312855034740744) (lf 15906676901) (lf 15906676901)) (node (lf 2056439) (lf 129754720993336) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 8707809069770579001418) (lf 11208417415)) (node (lf 417827) (lf 981868287690899480) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 909804096918732812) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 7748542315054057996300) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3514795) (lf 3154239499) (lf 3154239499)) (node (lf 102816082649227) (lf 783718697226567720) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287651155091476) (lf 990900782491205702) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13724936103172250566740) (lf 8560280123490093989908) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312403) (lf 95668450738220) (lf 10537312403) (lf 10537312403)) (node (lf 11437233557518980268054) (lf 1116994970222805036) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14832853205) (lf 7748371176069194350600) (lf 14832853205) (lf 14832853205)) (node (lf 16846250171) (lf 9002956954059747770404) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 927820693310636048) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107357) (lf 1135023662652096588) (lf 12685107357) (lf 12685107357)) (node (lf 16577781927) (lf 8707908112678497615880) (lf 16577781927) (lf 16577781927)) (node (lf 2105597) (lf 127556905664586) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 8560280157574954451026) (lf 92918464454789)) (node (lf 56627600613383) (lf 9298239960631389061144) (lf 56627600613383) (lf 56627600613383)) (node (lf 131405532717255) (lf 990873288258060308) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 8707908114877520871436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 59927477723149) (lf 8855256902879259574312) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 990907373118521426) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 7748398213060121411620) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893331) (lf 116553870311459) (lf 10268893331) (lf 10268893331)) (node (lf 3825655849) (lf 1117009263874179116) (lf 3825655849) (lf 3825655849)) (node (lf 2105553) (lf 6936741458422261956616) (lf 2105553) (lf 2105553)) (node (lf 139105067245757) (lf 8117477210822571278374) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638221) (lf 8855401004873196158992) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 8043744303011894837332) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457287) (lf 134155988795496) (lf 3457287) (lf 3457287)))))) (node (node (node (node (node (lf 155659) (lf 3260685) (lf 9003056040948131495986) (lf 155659)) (node (lf 8117288054694580748428) (lf 9298239956233342550032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302557828) (lf 8855419057754612645974) (lf 15302557828) (lf 15302557828)) (node (lf 9150666052579048063144) (lf 7674584201973245181964) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 756688309946753158) (lf 3506497) (lf 9003074072938827055186) (lf 756688309946753158)) (node (lf 96218610196615) (lf 7600815248872875294748) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416623758) (lf 12819136548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 6936714443421567451156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1360112928808026126) (lf 9297996775047603634216) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16577650887) (lf 1044956066809110620) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 103365099356196) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 131952334995532) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 1135024762163740716) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 101164197019656) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 9003001991155533185062) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 8117504244514963456060) (lf 2483101701)) (node (lf 1319063) (lf 8043537104443686584344) (lf 1319063) (lf 1319063)) (node (lf 7047012361) (lf 891817738707189768) (lf 7047012361) (lf 7047012361)) (node (lf 16846250155) (lf 103363488743436) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3457359) (lf 13624369291) (lf 13624369291)) (node (lf 57728185999399) (lf 1116978477548273692) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 945849386612178986) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011597586640) (lf 115458653700116) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155217544) (lf 3539325) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16308953267) (lf 8043744278822639026216) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357895706) (lf 8117197971152999383048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 8707691955289546227748) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780629) (lf 7600761199080276983824) (lf 10805780629) (lf 10805780629)) (node (lf 11585104750433446281258) (lf 8043735274921919152174) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7852597349) (lf 9002839845076273135624) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 8707908131370195288106) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 8707809067571555745862) (lf 4764803079)) (node (lf 270353) (lf 9150368770466037219352) (lf 270353) (lf 270353)) (node (lf 99740291233317385788735498) (lf 666609717040283660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 7748479264659274694668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3539287) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 1080949679992700956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 981902380739747986) (lf 16375513183) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16309182643) (lf 8560199058696801173524) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 89620398833688) (lf 14161436819) (lf 14161436819)) (node (lf 16443187365) (lf 1135002771930857516) (lf 16443187365) (lf 16443187365)) (node (lf 51133398229021) (lf 8707529810309797806088) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615723) (lf 8560199067492894195748) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 927820693310373904) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 8855392020763685584954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 7748569334452799012872) (lf 7047274567) (lf 7047274567)) (node (lf 1958079) (lf 127555966140476) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 8707908148962381332554) (lf 13745036271623)) (node (lf 1351717) (lf 8855364980474223640600) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504266) (lf 738671709124853780) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175194347) (lf 8117504218126684389388) (lf 16175194347) (lf 16175194347))) (node (node (lf 81605370723237347941498886) (lf 3342691) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1053944578863022218) (lf 954855485616783400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832804051) (lf 1062958370959122502) (lf 14832804051) (lf 14832804051)) (node (lf 16443662549) (lf 91270471270436) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295441557) (lf 837765199141748782) (lf 14295441557) (lf 14295441557)) (node (lf 135802102669491) (lf 119852807847980) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 6272640657369000624136) (lf 16980353237) (lf 16980353237)) (node (lf 70926889558125) (lf 9003056033251550101540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 1116971880478769168) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1117024657037197388) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 6567707499954620760076) (lf 8121032807) (lf 8121032807)) (node (lf 3187075) (lf 127557308317776) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 9002947957855609290808) (lf 1204357)) (node (lf 8117414157133615890572) (lf 702645109854011416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6912925767) (lf 9298276023513268551766) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621449384) (lf 8707601870102859120652) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2885787659) (lf 3375433) (lf 9003074085033454960744) (lf 2885787659)) (node (lf 100617059360903) (lf 8855193845887406506012) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434573) (lf 909817291058266148) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 7748371182666264117268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971431) (lf 1080956277062467624) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761493) (lf 1099005865245966440) (lf 1761493) (lf 1761493)) (node (lf 16577880279) (lf 115459727441956) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 684626311150501904) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1117024657037197356) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 108863060230186) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9002956967253887303740) (lf 9463472261)) (node (lf 1269903) (lf 783709901133545496) (lf 1269903) (lf 1269903)) (node (lf 180326886850568) (lf 936823495659749384) (lf 180326886850568) (lf 180326886850568)) (node (lf 68726792478765) (lf 115458116829196) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42333143932939) (lf 3162451) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112224777) (lf 9150368772665060474908) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 12819300408) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 12685090995) (lf 8855419032465845207080) (lf 12685090995) (lf 12685090995)) (node (lf 121510733373595) (lf 6051198663690790535176) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 7748479277853414228004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458905) (lf 756683905188560912) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 9298276001523035996206) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564517) (lf 8707709954294892953608) (lf 7852564517) (lf 7852564517)) (node (lf 974943) (lf 134152364916786) (lf 974943) (lf 974943)))) (node (node (node (lf 79187223900077411688054791) (lf 3162407) (lf 8707908146763358076998) (lf 79187223900077411688054791)) (node (lf 10805780625) (lf 7896026202248525037592) (lf 10805780625) (lf 10805780625)) (node (lf 128656686538890) (lf 765688908842614796) (lf 128656686538890) (lf 128656686538890)) (node (lf 138554573168874) (lf 7674737324360576057356) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798154) (lf 3539291) (lf 85771571798154) (lf 85771571798154)) (node (lf 1044936279962452104) (lf 8855364982673246896156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1744981) (lf 1044940128856637490) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 8117504222524730900500) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520901284) (lf 963870381587218476) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 68725718556701) (lf 90169080578056) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 8117504231320823922724) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1134986279256424464) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 1080977167783411788) (lf 8389107771) (lf 8389107771)) (node (lf 16040927463) (lf 8117513223126915891208) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 115462009143366) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 8707809073069113884752) (lf 22541666230281)) (node (lf 10773348921001831055364) (lf 8855392002071987912728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929432590) (lf 891817739512496148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 8117513225325939146764) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3260781) (lf 13892722831) (lf 13892722831)) (node (lf 59926403964965) (lf 1116985074618040360) (lf 59926403964965) (lf 59926403964965)) (node (lf 2007253) (lf 990902975072010314) (lf 2007253) (lf 2007253)) (node (lf 16712114389) (lf 8117315080136474017828) (lf 16712114389) (lf 16712114389))) (node (node (lf 7822122132367603810436) (lf 1080959579020197934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 954876376337989676) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 8117315064743311228936) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 114360350015526) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663780156267462668) (lf 9150512881256066826256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175925887434784) (lf 9150539936938691559502) (lf 175925887434784) (lf 175925887434784)) (node (lf 66528037642281) (lf 7748299120674179547148) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260675) (lf 127557442535506) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 8707854095871248138296) (lf 1335431)) (node (lf 778273) (lf 756688303235072024) (lf 778273) (lf 778273)) (node (lf 127007486173319) (lf 630578720997998600) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 8117315066942334484492) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3244363) (lf 5033517067) (lf 5033517067)) (node (lf 8486285992611741450374) (lf 819740897712635932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 1044940127917113380) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057856721) (lf 9002749779680795328532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 3539321) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071961176664260750) (lf 8855364989270316662824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761433) (lf 6272523563778688778248) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 134151425392676) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 7822104113566684741648) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416524441) (lf 7822257252446690033710) (lf 12416524441) (lf 12416524441)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131196) (lf 120957688315946) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 7748542346939895201862) (lf 10000375941)) (node (lf 1564815) (lf 954846689523761176) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 990866691188293640) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 134149814779916) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 3342675) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716168335525) (lf 837755297698627612) (lf 101716168335525) (lf 101716168335525)) (node (lf 102157552558725185994768402) (lf 13960208464) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 7674737328758622568468) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 95668450910254) (lf 10134659219) (lf 10134659219)) (node (lf 12685041813) (lf 9298239969427482083368) (lf 12685041813) (lf 12685041813)) (node (lf 1126020867820241050) (lf 6789068426640514777096) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16712114361) (lf 7748524313849688014884) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946378251) (lf 7895963147455695224848) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 1116992771199696950) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638241445) (lf 8117459179931387346952) (lf 15638241445) (lf 15638241445)) (node (lf 2105591) (lf 115461069619256) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 9002947967751213940810) (lf 13355786375)) (node (lf 303139) (lf 927825091357147160) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 891817738975625228) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211051) (lf 8707754992490189996044) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 3293533) (lf 1140973579) (lf 1140973579)) (node (lf 32438613270539) (lf 9298122869240100470812) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045589) (lf 936857580520210502) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 8117513229723985657876) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046450943836164) (lf 963862690173468712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675520786580) (lf 102259682132012) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 12839492372788973043740) (lf 7305649318299359805448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846315739) (lf 8117513238520078680100) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 819734302119346192) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 981901273039798348) (lf 8389107757) (lf 8389107757)) (node (lf 16040911047) (lf 8560280116893024223240) (lf 16040911047) (lf 16040911047)) (node (lf 1056881) (lf 114362765934666) (lf 1056881) (lf 1056881)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 8707908152260916215888) (lf 79790579942186610048679940)) (node (lf 1026913085091496068) (lf 8855401009271242670104) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 936853735786283028) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 8560280119092047478796) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3375473) (lf 13892706439) (lf 13892706439)) (node (lf 33538124849165) (lf 9150368779262130241576) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 990906273606893648) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 6936741473815424745508) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838675991) (lf 100066497495094) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 1135020364117164076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105565) (lf 93467615510536) (lf 2105565) (lf 2105565)) (node (lf 114852565098911132447113276) (lf 8560118003799113007142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572230797) (lf 9150539902853831098384) (lf 121506572230797) (lf 121506572230797)) (node (lf 175930450837536) (lf 9150666037728258162766) (lf 175930450837536) (lf 175930450837536)) (node (lf 136905372803303) (lf 9002677717688710758412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326211) (lf 129757136912476) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 729663413244969092) (lf 3277077) (lf 7748542341442337062972) (lf 729663413244969092)) (node (lf 778263) (lf 756688305382555672) (lf 778263) (lf 778263)) (node (lf 126457663250566) (lf 738665112055087112) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726059) (lf 7305676342096147333132) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174565) (lf 954848888547016732) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 12819185706) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 103364025614356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 8043735271623384268840) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136353804877976) (lf 7305541231908302716936) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926621122665) (lf 7305739405685070168100) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10330428900450345582600) (lf 6198808649475800924176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1116994424628641944) (lf 1116988373153185838) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990819) (lf 7748461248061741924360) (lf 1990819) (lf 1990819)) (node (lf 9445872510601273245884) (lf 8560136020396645777450) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1351813) (lf 3490079) (lf 8707800060372300988486) (lf 1351813)) (node (lf 2214830097) (lf 1134990677302935576) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 1062924286098661384) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630434348) (lf 7748461250260765179916) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 927827290380402716) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 15570821224) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 9002902902068126203924) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 79169333854224) (lf 12013723795) (lf 12013723795)) (node (lf 12685090981) (lf 954858784151683116) (lf 12685090981) (lf 12685090981)) (node (lf 51133398294605) (lf 7674512142180183867400) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712016057) (lf 9002902910864219226148) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107389979) (lf 9297915697060171284496) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 8855401025763917086774) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2007269) (lf 8117477194329896861704) (lf 2007269) (lf 2007269)) (node (lf 2056431) (lf 134152767569976) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 9002956974950468698186) (lf 13355901063)) (node (lf 1351843) (lf 1080947480969445400) (lf 1351843) (lf 1351843)) (node (lf 59929625501773) (lf 936825694683004940) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449960527) (lf 8117477196528920117260) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 129204361715851) (lf 819747494782402600) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832804051) (lf 990900776048754758) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028083) (lf 8707854076080038838292) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670547) (lf 10939367468) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512781245968695318) (lf 1135009369000722476) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353243) (lf 8117306057544056471560) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 8560280132286187012132) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 954842291477512208) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 981902372551442508) (lf 16980091067) (lf 16980091067)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 129755928952906) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 92919001325701) (lf 3375425) (lf 8707854110164899299410) (lf 92919001325701)) (node (lf 56628003266567) (lf 9298275989428408090648) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813078204559) (lf 1044940126843371540) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 9003056020057410568204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 11068532865973856059404) (lf 9150404808059149271080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12618104422856248573974) (lf 1044950575089516626) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 8117333094534983532580) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893319) (lf 116559171977292) (lf 10268893319) (lf 10268893319)) (node (lf 3825655833) (lf 1135023662652096556) (lf 3825655833) (lf 3825655833)) (node (lf 1712289) (lf 8117333079141820743688) (lf 1712289) (lf 1712289)) (node (lf 139105067180253) (lf 8560199068592405823526) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386137229) (lf 9150548910053085855760) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674885) (lf 8855401042256591503444) (lf 15369674885) (lf 15369674885)) (node (lf 132506789388457) (lf 6789140486433576091660) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 134156257230956) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 8117459206319666413624) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 9298275985030361579536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15302557828) (lf 9150566962934502342742) (lf 15302557828) (lf 15302557828)) (node (lf 1080992019110461608) (lf 7748371178268217606156) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 756688309946753156) (lf 3522881) (lf 8707908158857985982556) (lf 756688309946753156)) (node (lf 127005338443943) (lf 7822176177757792567324) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071970524325265550) (lf 891817740586237988) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577380161132323242064) (lf 7305649324896429572116) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728588) (lf 3309941) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1360147563759878158) (lf 927833887450169384) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14430036119) (lf 1062970465587028060) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 108862657576996) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 136350381572172) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 1080983764853276716) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 103363220307976) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 8707908129171172032550) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 9002947960054632546364) (lf 1409392645)) (node (lf 1319055) (lf 8855193843688383250456) (lf 1319055) (lf 1319055)) (node (lf 7047094281) (lf 891787499385962504) (lf 7047094281) (lf 7047094281)) (node (lf 15772246187) (lf 108861046964236) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3490127) (lf 13624500363) (lf 13624500363)) (node (lf 57727112241161) (lf 1134992876326191132) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 1044940128319766570) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 120956211920916) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8855401018067335692328) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 8559919828922833928200) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 7305757420083579682852) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 7822122127965194256400) (lf 10268876937) (lf 10268876937)) (node (lf 11585104750433446281242) (lf 8855392014166615818286) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 7748479262460251439112) (lf 7047258149) (lf 7047258149)) (node (lf 1007735) (lf 114361155321906) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 8560280150977884684358) (lf 2617368583)) (node (lf 10805813401) (lf 9297942723055982067736) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 860277698176778252) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 8560136003903971360780) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3359067) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1044928033423917192) (lf 1116978477548535836) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089988771796639890) (lf 891817741525762098) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9224480056519836713138) (lf 8707773011286746021908) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 85764860043292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 100060658843692) (lf 12684927125) (lf 12684927125)) (node (lf 68725718605853) (lf 9002677715489687502856) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 8707773020082839044132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 954842291477250064) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 954876376337989708) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 8117504215927661133832) (lf 7047274535) (lf 7047274535)) (node (lf 1153058960071049406) (lf 129754989428796) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1140924423) (lf 3227955) (lf 9003056054142271029322) (lf 1140924423)) (node (lf 10773096719422698307588) (lf 9298086838244058185752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 765693306889125908) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 8560226075896518934540) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 963862685005742120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916693) (lf 1098987173548294214) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 6789149506826970382372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 95668450983982) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 131948912148524) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366109) (lf 9003074047650059616292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 1134986279256686608) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 1135039055815114828) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 7305577262904345001996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195139) (lf 129756331606096) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 8117513249515194957880) (lf 1335429)) (node (lf 270363) (lf 7822122132363240767512) (lf 270363) (lf 270363)) (node (lf 5839052807) (lf 9298276037806919712880) (lf 5839052807) (lf 5839052807)) (node (lf 1925227) (lf 9002749775282748817420) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3424585) (lf 5033271307) (lf 5033271307)) (node (lf 127005875364007) (lf 9150341751067296202780) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523155985) (lf 936838888822538276) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107217) (lf 8117306064141126238228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 3424633) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971407) (lf 1116985074618302504) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868629) (lf 5460866824533992112136) (lf 16711868629) (lf 16711868629)) (node (lf 16577880247) (lf 120957285662756) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 6715299469142098378768) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 1135039055815114796) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 115457848393736) (lf 1990885) (lf 1990885)) (node (lf 139104664395965) (lf 111062083518506) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 8560280145480326545468) (lf 10000343173)) (node (lf 1564827) (lf 819738698689380376) (lf 1564827) (lf 1564827)) (node (lf 1477237857751449608) (lf 945860934235734024) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 68727060930637) (lf 120955675049996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 3227987) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 9297942725255005323292) (lf 57728185999369) (lf 57728185999369)) (node (lf 47834460741651) (lf 12819333180) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896979) (lf 8707691946493453205524) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422773267) (lf 3473791) (lf 3422773267) (lf 3422773267)) (node (lf 12416606373) (lf 9150566937645734903848) (lf 12416606373) (lf 12416606373)) (node (lf 138003407790235) (lf 6272559592575707807752) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130745) (lf 8117414159328276348964) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393353) (lf 756683907336044560) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648923) (lf 954863182198439990) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906709733) (lf 9002857859474782650376) (lf 15906709733) (lf 15906709733)) (node (lf 909407) (lf 108863999754296) (lf 909407) (lf 909407)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9003056051943247773766) (lf 9597689991)) (node (lf 1319065) (lf 9150404799263056248856) (lf 1319065) (lf 1319065)) (node (lf 128657491845258) (lf 12818939916) (lf 128657491845258) (lf 128657491845258)) (node (lf 138554371817700) (lf 7748524300655548481548) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 3178845) (lf 85771370446980) (lf 85771370446980)) (node (lf 1400875) (lf 8855392004271011168284) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 936852082962071612) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 8560226080294565445652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 89620667269148) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098981675520901268) (lf 1080963973643681836) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725718491165) (lf 6567779555349635563528) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599019) (lf 8560226089090658467876) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 7822203192758487072784) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1117005965339246668) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577798375) (lf 8560235080896750436360) (lf 16577798375) (lf 16577798375)) (node (lf 1056893) (lf 120959567364166) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1677860873) (lf 3424567) (lf 9002956978249003581520) (lf 1677860873)) (node (lf 10773348923200854310916) (lf 9150539907251877609496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912858300615) (lf 891794096455729172) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 8560235083095773691916) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3309933) (lf 11745222795) (lf 11745222795)) (node (lf 33538124898317) (lf 1134999473395957800) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745045) (lf 1044946171204460618) (lf 1745045) (lf 1745045)) (node (lf 139104664461525) (lf 8560036937906308562980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 1135002771930857507) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 963883575726948396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 8560036922513145774088) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 120957419880486) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 9298086833846011674640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 175930450870328) (lf 8043744299713359953998) (lf 175930450870328) (lf 175930450870328)) (node (lf 7584161833) (lf 8117234002149041668108) (lf 7584161833) (lf 7584161833)) (node (lf 3285391) (lf 129756465823826) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 9003056044246666379320) (lf 1204363)) (node (lf 221207) (lf 6420223625954293252120) (lf 221207) (lf 221207)) (node (lf 127008023044231) (lf 860268901815189512) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3260747) (lf 9597722763) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 837755296490553372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965261) (lf 1044925280483532836) (lf 7583965261) (lf 7583965261)) (node (lf 141303419347153) (lf 91269397528596) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817677) (lf 3187075) (lf 114909770817677) (lf 114909770817677)) (node (lf 1071961176664227982) (lf 9150512894450206359592) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2040021) (lf 76974940848136) (lf 2040021) (lf 2040021)) (node (lf 9150697582724241866934) (lf 7674647265562168016932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 7895891089861657165840) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 954858784151928878) (lf 16711622825) (lf 16711622825)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 127554758180906) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 8117477228414757322822) (lf 11074117765)) (node (lf 855771900466610318) (lf 963853888912719896) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 58829174317131) (lf 1044940126038065160) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 7674647252368028483596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438002440724053245970) (lf 14094426194) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 8117459186528457113620) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 10403094675) (lf 10403094675)) (node (lf 16443220147) (lf 9298275998224501112872) (lf 16443220147) (lf 16443220147)) (node (lf 1126020867820175514) (lf 6936642379230459625480) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018089) (lf 8117459195324550135844) (lf 17249018089) (lf 17249018089))) (node (node (lf 3959660571) (lf 8043537100045640073232) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 7822347328837284118582) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 2105583) (lf 120958627840056) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 8117513259410799607882) (lf 11208351879)) (node (lf 319523) (lf 954846689524023320) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 891789698409218060) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 9002902897670079692812) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3342685) (lf 3154255887) (lf 3154255887)) (node (lf 90068884478223274941366282) (lf 9150666010240467468316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531287651155091538) (lf 945864786217418822) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 13724918087124272316500) (lf 8560235087493820203028) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046451145187332) (lf 1116985077504344104) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1499191) (lf 954865381221548076) (lf 1499191) (lf 1499191)) (node (lf 12839492372788972978204) (lf 7453223270889304653832) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846315707) (lf 8560235096289913225252) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 9150404794865009737744) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107741) (lf 1080980466318344268) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 8707854069482969071624) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 115462277578826) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 9003056057440805912656) (lf 92918464454791)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 936830092729516052) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 8707854071681992327180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3408241) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723173) (lf 819747496258879528) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248672326) (lf 1044949469739343952) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 7305676355290286866468) (lf 2023543) (lf 2023543))) (node (node (lf 5838659591) (lf 102265520750650) (lf 5838659591) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 981901273039798316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810593) (lf 6567806576947399835656) (lf 1810593) (lf 1810593)) (node (lf 114852675792886373586534460) (lf 8560136018197622521894) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521223348365) (lf 9298113855443775946768) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 9298239990318203011150) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 6125057699778824273932) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 134155183489116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3293461) (lf 8117477222917199183932) (lf 1089541)) (node (lf 778255) (lf 7600815246673852039192) (lf 778255) (lf 778255)) (node (lf 126458200121478) (lf 860280996443275272) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943819) (lf 8560054939110678544396) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3359055) (lf 11476787339) (lf 11476787339)) (node (lf 22542605918217) (lf 963856087935975452) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226540220432) (lf 891817740988891178) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1085498367919587536) (lf 108861583835156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11289920815357025861650) (lf 8855392010868080934952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 7674674287159932289060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893333) (lf 702640709660016656) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 1135002771931103278) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016482) (lf 8117396129536604045320) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1056891) (lf 8707755008982864412714) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3522847) (lf 9002947965552190685254) (lf 1105927)) (node (lf 270365) (lf 6715398552731947221016) (lf 270365) (lf 270365)) (node (lf 99739700883462732043010058) (lf 1098983321566609416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824868412175078228012) (lf 8117396131735627300876) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017453136196747268) (lf 3424599) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128105521160357) (lf 954848888547278876) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605361361107) (lf 15570108511) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 7674755343157132083220) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 89619861962768) (lf 14161207443) (lf 14161207443)) (node (lf 12685090965) (lf 963865983540641836) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605909) (lf 7748299118475156291592) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 7674755351953225105444) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 783705503087034384) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 9150548930943806783542) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876133) (lf 8560199052099731406856) (lf 1876133) (lf 1876133)) (node (lf 2056383) (lf 111063291478076) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 8560280153176907939914) (lf 13356032135)) (node (lf 1368227) (lf 1116976278525280280) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 945832893937762316) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 8560199054298754662412) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154239495) (lf 3228003) (lf 3154239495) (lf 3154239495)) (node (lf 837765199679471754) (lf 837761893560320040) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1745107) (lf 1044943978019749958) (lf 1745107) (lf 1745107)) (node (lf 16712114419) (lf 8707908119275567382548) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408787) (lf 131952334995500) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968597014) (lf 113254932774956) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832853149) (lf 8560027915313891016712) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 8707854084876131860516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 963849490866470928) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 1080981565829988428) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870068535266164902) (lf 9003074032256896827400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 2105593) (lf 134153975529546) (lf 2105593) (lf 2105593)))) (node (node (node (lf 684626317392527492) (lf 3408193) (lf 9003002015344788996178) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 756690502258327580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071971074416656582) (lf 1044916484390510612) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722695761) (lf 9003074034455920082956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 1044950569250971730) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 8560054952304818077732) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282175639) (lf 117658683621452) (lf 12282175639) (lf 12282175639)) (node (lf 8120639543) (lf 981902372551442476) (lf 8120639543) (lf 8120639543)) (node (lf 140752254009504) (lf 8707628889501600137224) (lf 140752254009504) (lf 140752254009504)) (node (lf 139105067180221) (lf 8117504232420335550502) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572181645) (lf 9298122862643030704144) (lf 121506572181645) (lf 121506572181645)) (node (lf 1867988) (lf 8855419056655101018196) (lf 1867988) (lf 1867988)) (node (lf 136904835899561) (lf 6936714439023520940044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293449) (lf 7748569357542543196210) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p31181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c2c4483d91ba162241dc8e50b1120e64718588844320f4110483790760882405c83f04411fee41c82208ff320dc11040e590160392026c7f900991fd63fd804c800f1fd400347f18fe2001a3f6c7ed000d1fae3f580068fcf1f9c00347e38fc6001a8cec03b09e61012291c56d0a4513de2b784f689f715bc27d44f98ade13e227ec56f09f911a62b8846888db15c4236443f87f210fa221c3f9088510f61fc843c89730fec25c517987ca45e28b0c3e522c144ae2ee912aa2a318548a8512d8d8a44b2876c5ab21d943261f490c8a33700e420150b78b6642da85ec03b21790c4e1f4831286330fa418c42df84c20b7a171c26105c50b8613082e086e30f9c1b8437587ce0dd21bbc3e706ed0f161f283c4877f0f941df43bd87ca0ef214bc25f052d0a4e12f82928533097c14c42e584c20b92148c25f05210dbe1f3836e86e70f9c1b9432b84c60caa173c26105cd45661309158a1cb0f9c8725199807222628cbc123232b015c14a4825922220928c9cf150ece3c3a42ac91110a9230e46d88c290df2444437519180ae08da8c7c66b0d39463640f8906880f16e4203518b8c8619142cf518984c61d4c3a6832aa30f03cc077801ca30b3a9c7e181dd1c5d460e0db81e8a30307340738236a2ff16bc3044835911220d28bec1e905f6079a8bdc1bd0e9612b429151798ea60efa8bbc033080945d62e98608a2e7199c332859ea2e30f9c0bf836e921f2444487516f870a0e1c1bf8a189a37346c8b781e103c6343a8b7cd4103ba349268dcd371a36077c6d440d18b7e03428b5c7b50f761e4a5adc6c522dd2bf657e916a95772d6c55d83c9154945be0a284c696b70f4c1e58b5a87830f941e0516d844608ac0d84afd87060df457e516b949e0dec51451698bb6175c3e3431d84b60c728b3c2470361459617d8dfaa2c704ec26351618ea60f02885c7d922151ffe46c87fea2bf174420e50c184be174c149485fa182217a8aec0d706110f0e1f283c2a2b70f943a983c2a2b3189c05382e4862f0fa418b51579c3238941788e32a2ab0c4c8a9c6730cde167a16cc259011a0b628a8c259012a0b628a7c12d0056134c86d914da1aa054a40fc8d9103d22c62d68255116222b44798917108e240c13683890dad208643d882081a300f4068514ba29613542688dd2a29737342698dd8a293164c2ca875ea28f16342c7875ea153177485451458946450e0768482a28315bc44f88a5125223f440688c1020e084427e513f8cb6035c183513d8f9a1d1c31785430ee61a1c89dc91d123e23da89cc0eb024144de3e783f0a20b16a40129104a26b16a43b4863ea26716ac3098259011a43b416b913190ae210288dd11f0fae1f1a39cc25122351cb639687390f8d219604a82d6824b245c432411f824a089c08f512f81da0472896c145099544ae1b090a8a25316d401b80d0a24f02742255125838a07042254183830600740df8236a24724a442f51219d020a7c74b482d923e20b288fc74f223b1d342cf511b81d6048a13acf0b1eda0a7c6c640d184ba09d2066c0cd0016034214ac25f0529446604e844ca153097c85451178c46113422480190eaa167a88ac219020d430e07b90c2a227027422751118eaa12fc29a510f8c36192a886c74b037a0e9a885c6650f8d44261f2875d0f8d083601d84028417082c111820ca1e31624878863ea20f169c1364919838e00723fec84312321ff2882c25505ee09ba881c1d30ad5440610080cea1ff1f643c950fd91d6211287dc8bb1252208a87cc2ad04d543de3b384630c7d43d6010846101fe02f2879c58b083943c6474891711b943be3b384d50db143b612a802905f209ba875c3b3046d23ae48588eaa1d31da436c50e791d218ea3f7c7ef120a1b62872c71503120dca871c6790951224e4498917108143860058402a1bf1a4c34687c6a1bb134c0968154a1b716b413750d987f61aac09684b8a1af055486ac847103b23cc40e50d39126245c40040c183be118c06050d182ea1bf4867c19b219b1c9c489c82911b6244a865c6690d41432633583168e6f05cc37f835f0e4e1a9643689291219021e3a88534810b021c00480848c83180c31ec72b0e6e1f1a2c0c6410b0218f234fc69f0f6e1a92863c61108ae18fa09bc627014e113209ac137026a08da862c865122e240a861c67509050c561f483148f3b19d4243479b8f361ecc3ce485382fe0e340d847f78fee214a860c92911e9222e48b88928fcb1f9444550bf82fe08da42bc91710ad239e3f788b08fd31fa447350bd89de100285dc5bf080542e631f8893122e23a2427c919109d22662d9840286230fa418847f38fe6226285bc4ef080942d62df85b31c15213648b884c90cf219c42cc90b10b1204e47e88128ca3092406282048307060c0c3801c8c9b19442c6864ca16706140c0801ca16303b4074801d098214d42998623089905f60be817b003942be0e28534a15b035c08450ab8d4216bc35150a980be0a5a853c2190e920ea43b988751252246a852c07700f60072851ce1905f23e62850cdfb1e260bcc779509f85f238d284ec2250456082284dc1c1038a113a135c25504d542663dc87b303860f0284bc05700b608da84ac039080d424e8499095004200946f05095a12634b40148d0ea127008c013802b1a21424617d82f11c31423e17882f71de5) (ReplayFast.packedGroup 6 0x1a72920c6c324814bc63a48772a5df00ac13352ed8b7a466a975c7e104a2129c2bf52e98dfa1c82973c65b093a1a22972c7e31032054a971c61d0c8d49160719244a5c31ed43e0869ca5bf1bf496ec17509f91ff63fe826ca5b7073c3ae8534a5b3039c074801ca39347241fa52d7836e4b563a483a6a5a71c4c1bb52d18e0605e41af52cf909620ea966c62f14394b2e1548f10a59336147dc82ad1e054b1e39387ab0d014b1604d80cea58721d491652c1870205cc37f835ea57f38c417c8f10a57b388c17c8f02a57717c439b52b98bd62cda95bc1890a154ad637e8722828705cc0ba8b4c827f050c09f8236a56718cc3178b90a56300cc04152af947a18bc51c52ada55a18cc53d52ad8c6a18c452e4bb182e605d45d852ab8016004404152a98012004406752a78f9e1d1c2a19222a54b0f940e18236a547157c2bf52a183860f0a94fc06f24ad4a761418318a53719d407b8484a5330bac64252979e0a38941758f8aa4fb05e493e51f387920b448f941f983f204d294ac3a9252721dc43f51f18e9647c289fc245227e1f54306d12310fa0fd2305c60b0b16183288ac23d102a20cc88a5291883e121a063c02d018d45ee8bd81e4a51f010c14052818cea4a02946c31104620dda945c06f03354a2631282e4a50f12a42bf52858e8e1dca92ac89f1176495423651d385a2474a941d187062d4a0607b8316a4ff070c103527d8e060d7293dd0c322b2469a90ed21d114549e640588a8a4ef1ecc3db92758a6e08b42414835906a07aa939c0430b8e442a938c28306260c443e0823106e9469e07b91a6a4df1efc3cc522b849648aa936c7cf24120fd2921c3e5248549ae1168122a4d300cc2005267904a22041fa526580ba141c2ec841ea4c707142af820883cf05340f3526187e607ac92fc8331109478e3ed91e2a4bb06fc0e090a4a4b703140c15259837e070400e525782e6066a92ac7ab09f9228646488a0a4a717bc038919ea42b485408452518f6a1eec3cc524f901223c2926c7cf07aa487a925c89f08d5492638687c6a48f10d4922c66308d5490e3ab83c124831afc3e3523f8cc60c1a91ec7e9108548ee356883ca4731d6c1e152378ea215743cc52358fc621041375233836e0f2c0f5523187ae1f3c1f9522f8f7a0f0a916c1b70e920ea2915c7e10afd48a630e82e0a44f16f420252258f9e488e1f987732443241443f521f848a02cc8fd521d917e13f290dc06f02111a2e06982190d15486601c8400a3ef1f548fb521786220c5c33782e4a42b20944085213843247ea908d1231019483e11881b0a41b1d2c21a8524a4170fc4904d1b30335481e071846ca40b1d7429c520388164806381817909f947fe0bf8372a3fb036423684250d1147ee1f991c9020d47e632d91f7a39a24968db8686906b20d449251f584a203b409151f3837a1d2c1d448319062041a8f8c1bd0a4947be0bf8374a3db014c14a5115a22a07aa8f5c7150f8d47a62dc83fea3cf47241f951e582ea066a8f1c24b0ad215fa8f0c0710211477e2ee841ea3bb06e42a391db8e8e14928ecc87b1245475e2d582f921da475687e863ea3a71d243b990a71236448c18351d1839e1d7429b51cf829a07a2345c3a9059e0c52342c68b0f461a128e6c23f23971f541f951c9902a22128e3c0eb062947160ef8ea8a387204c08451c18b6218228dfc8fb0d1146f604e80cea3771964205846ca373116c0f551b7910e24028dac38307d946ce4148884885f102c21751b183721d1c8d7c4ad0a4546b687b8108a357227c40651a98cd60c528d3c67506294696286841ea347198c18451a18b660ffa8cfc10921ee1a228bdc10b1063204c41851658e8e148a8aac2a71e21453e4828772a267013c0288236a2171fc441c46058b5e1812883c1070d0e43de40b8900a1df19a424250db8cd21a6a858c0d9021142b669684d31ac52bf668b8d9505e635d2499c0af1c6524c63358312925f2484412819a925b039c858492b87d24552060c027018124a62d490ee924f16b4874491f8b5243da39bc3810e6d24762b6917a922f1d3c885491185ee4592485d16f15f923f612a914e91b70be489948658c2a219246cc02b21b5232e12a910684cf095413342d784b20b5a222c3f90889222612290ac8503095c140427f84ae09fa220c3f9088109b612a826c84d30954134426f84aa09ba18fc25b063d12de1fd84b688270fdc20944b387f612ca25dc3fb097512d61fd84b48a4b15b4292446b8ae211aa405c8891015221e444888690e7222443948639112218a415c8891055205e44488168443236c110483391b620ca453c8db114d21ee46d88ca902b236c40a482991b620a2003c87b000d212e43d884a901321ec404486b90f621aa3f8c8d90fe1235646c88d4900f236440348b391b222ca3fac8fd0fe923ee47e88fa914b23f445248b9922222e245fc911117d223e488888e920b247c48e48c9923e232244ec91f113921de48f887690bb247c42e48dd925223723fcc9290ff1231e49488c6917724a445d489f9252227a43ac92910e921b6494886c91e723cc48248d391e6234a468c90b11a1225648588949007242c401483d922e20f2072c91701c91f8e48b87e2915b245c45647b1925e1ec2472c9330f61238e49587b091c324c43d848df925a1ec246ec9270f6116264708588907f)) (q (ReplayFast.packedGroup 6 0x212440f815300d2314c5b05017865a0b32802c5a10b1600249b690b5211a3d9473e8ddd21da311c096801f001243b4424881f02a605540c981dd03be405c819908926ee13d425b86b3065a40129bbc41f209e15cc2119076a16b04b42c685a10b16007c0058009216a3d8c6ed8e7b26fa1aac096801f0016002425b84b909ea147c20f844f209a4194022808f26f542d6355812d0b1a16842c59377216a349c9be84b7097213d428f841f089e394c72f85211cea108c2b98e66a6fb22d4410884b02a601cc136537b84aa1aac09683fb0fc6001c40c8903116a4dc60a986d7096e06349b8537989ea14729bbd3731abe1aac0969377096e22b448189291eba15cc2bb8f4f08c203fc21189dd1e7244bc20e5377a6e61aac09683fb09ea107c79c804508463d3c9bb897b081a4de425c851f089e3d14047861122154de645a88ad1042240c0a986d726df06349b7537788c615cc7ae5375916a20840a953738d5604b412a82f911fa23640c68841108e22b447984b70dae4dc627a936f8e3214729b6cedf1dc23a446a18df10d5643b442388f30db24db43b384f51db6107c75c857308463b3a9b6c2f90d5643b44208849108e22b440388f3096e1b64002876721ea3b6c9b5c5731d9d45368a690eca6d31bc43ca52b78e2a4ada9b3c58d0b1611bc20e93658022113285cc08f0c22116c85c8440a6c71f4c1f893550e454d864868726a6bf16b4356826d063a0494420535d847e49829adc1330d6612e29acc61b0c9d4d5e3e9872307ea4d56443891490d70c7c435883aa6a31f4c1fa4b5d87ae2d72048c2570122011c003534f8a4212e250cc19314314d262b98cb4a68f213413f532d802e0034065530f8022032a91ec02d268d454600680170191441e00b80cea1d30b041f381af0e7a0e72871c4d30d5643a2686c62f220d342638f86d69a070be41354cfd8c26247a673c5210885338e87e863a98ab014c62a4cdf8d72131a66dc5b109da101266bc12d21ba1b642a384b899a31db48634ccd8b320b9a664c5af0d2a192a653c0ad0fc5327e1f283e707d20b849a482de9937164c3234c95914a2302643c1330fc531f62c58c6d8b26192a09cc1390655315601781a700fd30fe489819698770dec5dd4c378c364462619c5930c9d30be91e85f2985300240654c258c4e029c1734c239096232a60fc0251195305e229863a9827326c9a78c130b4216fc2d985bd0b720fa41f3858b05260a6c14c805307ca163400882e70b1e004c1958c170012100460f8425190e339c6718c9f09d24d4401282ed19b6113c3b390c719a1307e64a8d0d1a12329c66684df09de0bb467e932d18f9306e97e8928982f30fc61d8c25186e306c60f8c230c260fdc2e2825505da1ab441e884104d1304e64d83e707d2304c2e982990012100a609cc9b18520f9c1f4820d2336100c1ff8009003e00cc01e84cd09be13a41488c37182e304c60d8c2f18660a6c465812d03be435a625ca5f06fa2ed2621c593089930a663680631896326c9a783e50f8a08d41f383e9041a466c20183ff0012002c006801f007a137c274935105220a6414d85930b2a174c173844f0656310c2438c29199208a4117820519b6335c62a8521158533262058425179633f42908d0298db31b4663c51907fd31b61ff80631896326c9a78233046a08a43e184df0a1629648cd806f0236277a62acc5518da077c66d4c4b99360ffc6258402994304b435584b699170e9c8a84c718ae2038c110498f86fe263a62cc12b261d312e266934f07ca0f9c1f480090016003400f803b006600f401c829105320a6c2c985950ba60b9c1958c4b18b2337c64f8c6d190e331c2d382eb025609ac424881f02aa077c2748cda98b3316463e8425182d318623380fb21c531661f283e706560fa417384cd18b2306c60f8c2305d604ac1338849103e05540ef84e9186531661f283e706560fa41739351089e30a422c842509d2340a629c84110921f8c40f80ad02a9312e6308c55084a304a623c8b3109130a66388cd1194230a46458cc907ee0964175808d008a04ac9a992ee988731846218c5518a631646098c4718960fdc12d812b008a025446593538fe221229a8c7bf045e137c2748534a69f0f9c1f4934d8bba017c14c534b8056064c98753498b26004414c50c78b5609bc87e90c6a68f01fc9a2c01101914d0e01d84f308014d064208849108a222c40388eb088202f424a863aa67f497c0f4533d89fe107a99dc08f1092201c05f533989fe4cde02a841ea66b025430a8442a667023c05f53318b7a0ffa997c4e9243142562de90948da7211c47986d289e313c41ff509589e24252996c6ad005609bc420812502560c7442388f309a623f436c86d70f961cda995c3e507ce4ca60a286c506554c9e2d992faa64b16cc84a50b7807642da991c8eb0c714c86133931f900602f28cec5b323394c7647a8688a63700f42df8404a6330df45a8531787ca0fa4914531582a6463436b5313811a02fa401c80310894c4604d82dea61f054c86a88caa61b16f48bb530b8056054c86a826ca2c713fc8b1530989fe4c1e2e8841ea60b1acc09984b6a60716f42769176a60313341ff52ff84de1b5c97ec8f3108d4bee0198402a5f31ab436b50ef8cb61a1a252c4a521dd4bde3ea91fb848a47ea97ac26104be0c4a979c7dd0c02) (ReplayFast.packedGroup 6 0xd7c2698ffb0aee134c2688da48aef0024005801f06be134c7fd82ad0b420be41358849100e15da3f9c61108b6179c2588c610c7515de26984d10aee10942138fe926ce15cc82545778aee15cc7fb45778aee12c421390548aef03fc7f444b1811e116c05e435f8b1a0d7c76f8ee11d22350c6f884cf05f243b476d88411092201c2588ec5089e147c6f884cf1db622b4355858b26d643d400284bb084613d420f8eb88963023c87a936a86bf0d7c69841a3835a068c11b435f8b1a16846f1835f0fe612c4764844d084a3af423784271da512c62c685a10b1615dc74484271d164d9c25845778aee25ec2138ebe92f7133c69a4577889e113415682f904d62104212851f115a133c3558577097613d420f8eb70ae6109c75a4577855a0be413584251092201c267800521ea15dc75b85731d6915de15682f904d6212440390f5083e11bc23e8c751d9a14b42838577046d1fce763844d084a3aec23784271da10d7e1af8ee3099e3b7421387f290731f6c3ca47f38ae63b422f1c2ad183d0d7e1af8e8089631094743435f88b6184404782ad05f209ac4208849108a222c40388eb0bce110c87a80bd017e18ec31f84670a3e14fc07d81d30cf21d84254856b1d990246308867f182d01a62c685a10b16007c005800907f64014034809106be37cc6f08df504aa1aac2588841111622b42f18de90c2220f42e28de7083a107c23384f5096612dc29080051bde110422985731bd5178e227851f0966109427a841f1bcd12c615688ca86bf16342c584b11dc63a4c1af84251d750d7e15686ab083a107c23384f51196178c4208ec7115a0d7c22745e3811e0ab4465884111161fcc22a84590bc63b423f9c4271da210fc29085e38ae63b72258c58d0b42162c1fd842709623a5474586ab084a3a1c20e841f26ce119c744861108b6179c4bd87f3107217942898bd88963109c68e8ed309623b24226846f084a3af2258c2ad05f209ac42288eb1092201c420888b04aa0fec047861108b6314c2f184b10885347615682f904d62114475884104aa0fec3558d1d1d42178e308845b107a178c31d4d358ae63b0a68ec6ab055a0be4135884911aa21044568427089e147c25984f5083e109475a85731d6e1d9c23185508bcf023c308908c86bf147c25940918b1a16846a28d2d1a8e343c17c86ab21da21044248847115a201c47986d90dae249c3b087670e3e34dc6a08d35065a34cc9ad851f089e15ac69d81d3011e116c05f40698b1a16842c5801f0016002409680690d5602441af8d611a22179c45689031ac21aac4948d5d0ae615d46ac84610cfe2f5c210869b1aaa19a420e45e787f612dc25c84f50a3e107c2278d551aae1714047861108b625ec207910a86bf1aac09683fb04aa0d7c69485e7096e12e427a851f083e113c68e8d1f0b8a184429085891a4a23cc40e86d921ba18b63b091028bcf095445a88e7115a212c48188cb11b21b6436b85e70c5a16221afc6ab06be22d4456884b1206214646585f10dad0d7e9b986ab025a12dc25c84f50a3e107c2278db71b82023c207937a81231aac096858d0b42162c71d8f1d251e1aac096858d0b42162c2138091103e22cc86e81df084a3c9a048c907012220644568f368123241c35586d70e361c7c38c80910db224a49b68427025a0fec86e815303b206340c7885111ce0d7c78c85731e2d0d7e434825b063a0d7c18f4851a6f212da1afc4270be20e7c3e5885106be171c021827f0b120bfc30982e71dfa15cc77c435f86be3c6e436887d07e10246355812d07f6326478d937d063a0c7c9bb89070db21b5c3e587490e363cdc45a882121ba054c0ee81d903aa077c0c787731242248c4378221214e024438f835ea6ef1aac09688b3096e13d420f9376a6fb21a409288b312063cda9b6d0e303ba241c40f90dc9e67184c17982d89e4f12dc27a841f1e653c762c585a126da1aac096937d1206241c456881f096e43740a984f503ba064c20f84251e3a0cb4793537d8b1616849b686ab0dae1c7c79b88b5104243740ee81df084e4df41968f210ae63c7a9becf2b0ae63cba79bc6ab025a12dc27a841f1e6e4dde2128f3a9e6f24a421384251e673ccc2b98f36a6db1aac096928f855a09b44208849108e22b440f88f326e142d61b082969c97171c9474e3b9c760ab46fd4e3b8d5604b421284271c7612dc25c84f50a3e107c2278e4d0ae6392c2908e509c7722d4456884b1206232c36c8e0d1c0a1d9c2b98e0880d304b42d0858b003e00240348e0f1a560ab485a8e3b0d6609b442088ad096e13d420f84251cad42d60968e0f055a4d2c721826d1092207c0aa832d1c92078479ece790ae6109c735484f89461072034c5a100d23d9c79e8dde8fcf213c3f34f3d855a04b400f826d1092207c0aa81df1b4b422c2b9842720f101a6096858d0b42007c00580691ac60be4876884110922114456881f11d605540e981df1bb236946cd935b0a3e113c2b58dc30ec2184422d863e9b4b04b46b190ed1092207c0aa81dd1b5e0cb46d282ab1ac60be41668ae498a7023c22d87e300ce02f2034c4270b42162c00f800918a63d4c034845b1e924d9c2128f3c80d3109c7a9812d07f625ec2128f3d083a11bc2338f49011e1844220889b1042001c034815298a704b400f83fb04aa0be41568c5304d5423622d844098a7))) (q (q (ReplayFast.packedGroup 6 0x88213dc131003e013425a85ad1a3a1334055863b000e1aac0348039006600ec005830104f6207c86e87f505ca0eb42748d1a84f716b442489070db21d84327881b1a6e36b2098c01f009a12d42d68d1d099a02ac00386ab00d200cc005827b05f20bac098830185f216b435581df06be0554327881f0ec2241c36c4131899a04c43fa82e5073e0c7c09289030db21d8432784e91bad09ee00f85ad099a18ec12a86ab0066236447e88411092211c4268125115a207c47984b9096e437436c86d70ada05d40ec81d503be1d1c3e586fd02620c7c18e838121a2066c411886d10ea22ec3fc88dd25a248b427e83010b920a840bbc04b04fd04c62748d98815700cc01d8d30809b00ec019812d1a61001e25a8d1d006600f401d801f0c1e0134003812d1a5a34ec055884111161bec2748d40815716b405540079a3a12d402686ab099a00cc01e803b003e00240038d2d1a7609542d6808f0262210405541318b26183c1fd88ad107a1f8c25b84f5082234e2055d0ed04de3514175861d1a5d001e68e84b5009a1334019803d003e0e8c25a8d1d000e096c30786ab099a007c1fd85ad0c7602ac8768e3b229a210442381d9024a22b441e88f3063e0c7425c84b70db21b5c3a58179070215b43b2819b0e024b0c41140ab896a16b468e800704b6183c35584cd003e0fec09888d911fa21044248847024a22b441e881f11e60c7425b90dd0db21b5c1c080ab03b21f2c2e290d0826300cc1758d95006618746ba4007899a00cc01e801f0262198435385ad0c7605dc425800711b236b4175861d1af505de35385ad007a00cc09886610c1e1aac26683fb116a20ec25b840d015700242c984f5083e01342668033003e36c47638176800f007c35385ad099a18ec01e80330262198430786ab07f6208442590dd02a6236413681d903be0bac055800702e209ec2c488f311ce1b6436b84b90e8e1f2c1c4892f0ee509ee14d859300d200cc004827b107e2164433861d10b6375a433cd77216a359242dcd351b2921666cf8d791a6a368a41fc6ab099a00cc00f8009116212dc27a8411083e05da353c03d0066013430786ab1aae1a9c4578895106e1bee047845919cd1a9e2668033007a12e429088368cc3095412c8d610c3a352a098c04d099a00cc01e801f026209541d141318b52183c35583fb0cc204c441e4661803e01342668033007a210413e83a39aae0b66763883684fb0be446c4131803e01342c986ab099a00cc00483fb115a12dc27a841f02621f8c2088db11bea05de2748db48263023c2068db0809b183c35584cd006600f401d801f00120fec30d862707460c6c0988d2d1ac2352c09685a905e60964046936d0d4e0b6416b8177009a20f20bbc03d006623a441f404d87f622b43f184b9096e05dc06f827d0822443443b804c82630e8c18d801f007600cc26686270c36183c35583fb04aa16b442c881b025a04c44208847183235146978857107a23cc17c892711b60b6436c86d70cc21d243e586fb11c621dc1d343a3806600ec1d18859026604b46994859899a16b4004801f00661aac30d86271036211c47986d70db21f2c42288eb04aa183c1fd8841107a22b42c984b9096e15b427a8747083e216417c891f0e021fd62748d7c8e031c0412a808d11b61f8c330817701be09f420887f50f6121666bf8db7011a10443f1481ba1da09bc358c2eb1afd0e8e004801f007600f401984cd0c4e186c30786ab183a34b46b08d4b1a9e04b42d482f304b2023435883a30d4e0b5c40d88eb107f247c41bc4e91ab9206e09686ab07f622bc40d883f0fd612dc86e817701be09f420881d9106d1a9e2c9860f07f6216c42c88b30fe220fc25b84f508221a9a358c31f10ce3cca353c41f1aa912d6019801f0076351c096803d1ac6347426684b51bbe3af471d44b5806636e46e1803d1ac6095401d8d47025a310468e84cd00d2007c007800b07f612ac30d844f0a3e3b2442b88ad09724d6c25a85870b061a9c6cd863b0b3e36bc6a18eb51b02023416c82d70fc6037c6b981771bba305c424881f02aa07640ea822110f21ac2764cd1d006600ec6a3812d003e20642668ebd02a936e6019803b1a8e3474266801f1b723b1e047812d03be116429081551032222c45684431d7f161c25c46b18d621acc1d34ebd83be36e62748dd89ae7174c2e88d73009636e275dc08f0c224d0275ac2f905d6377c6c0861d1a6d18ee17a863a9d0f20744024de79bce055241bc7f5106d38ee86b90ec9beb134c355812d03be148486e8de78972370645688189a73107c69c4869916621a26d2c2f504dd350e30e8d3525b60b9269bc3ad05c934d63c88c529a3b01a41ff4c7583ba4372630c7510a61314e30e864e983f18743254c178b4e09ba31dc1dd21ae09ba2bbc61b089912ee171859305290d7e12a84d30d5604b40ef90dd1032207445688470972236428f852105d637046bf80918c4e113a034c039006600f401d801f00160024255858b0b4216342de85b907fa16cc034835f09a63fec2bb8ddf229642b469582f921da211447580910b0e12ec2b98dca8977118433f863a812343b442288eb108222b417c812d0ae6372c0488dc3089e147c25d84f5083e25ee2108db88aef0024005801f06be134c7fd857709a6134479e45778012002c00f835f09a63c54004800b003e) (ReplayFast.packedGroup 6 0x3be29f0c14d1b454f7e29b85310392131a78dc2431e354f7620586fd09f94f6e0b98196a4c71f4493153d98aba14da9ebc21b08d91cde2f58736a7ab44dc9109284a7a74ddc11b47fd8ffa01d29e8c13503154f3e37f83810e4d4f360a08236a79703b404c809d1b5a4e2c2404dbf9bb636fc22d8d26a79313a485e84df1db604b483d53c789d2411a9e2c19b12261c8a9e1c18906e94f0626f8400a68f212c13547378fa21cda83ad347108140f6009807e9b93372483a842520794c8e991884482ef172c0bb53bf914e11b29dec51724d1110e464887e83df224c22141ed83da083c0f75369805609aa0cec7bd0f6e4da20ccc19d042206629ddc21703d14ee620e80f306214ede2518120a76b071c85253b3875a0d429d8c37f15f54ebe3e9920aa75b094495153ab944e0df457d53a987b6033a9d3ca7508162992905c24324154e962748400a74715f489953a1813a032a9cfc055273b00cc03f539b84a204829cccbd70c622f6a9cbc1cf07894e5602f8294a713016c9c453938072033a9c8c6310c662c42866c6ff219a440a9b5c0ef26d54dfe3e9824326fd4e3e121936ca71b1ef43db92d6977b05d40b98bbca6ef08b49bb8310a7170174283841ea68b00249a2538986ce0a5a9c3c09903e6033a9c2c00908014836005920ca707102c217938189fa22ec446537f9e364b029bec37f145d4dee3db87c10dd617fc39f53798ae61e4a9b9d37315c54dde1d980a3242d4dce2058ae6a6db0fc43fcc7f911014dae04d8310a69f102c27e534b8be22baa951d2a3268308c408d52d78aca1e4a965c13f09954b0e1418374a54716342c587c523fa046c6d680eb0ced4a7e128811aa51f1bfc393527995de18bc57052638d021c9c930c90f11f1491e0758310a4671cf4305523195d617ac576522d861a19da911c0eb0492048a909c09b01954836008807ea3fb088c116811aa3f3092410151df95d62c3431a8b34a37f0f5459a431f8d5a04ac18f51bb82aa001405f51b58492046a8d8c12b1aa945de57783d714fd458e4868722a29b0c34170492d845a24b26ccc49d1b3122c626988b09a1316946844d2d89a234b231dc0290c7531660158c58a2970abc9a55131a57e3fe2881c241253d43e63ea91f89a0700a468150f5805609b26a7c4d11a9d09f612a827c98eb009c63a50d781c6491a868c1bd241942ee24891baa16b15048d850ad848246d216bc2f305ad3aee0c28ebaa14f0f4c8e64c17804a305a725c2a71c9501260bf8048a11b0f4496b500589c6458a79ec24b25453cde11f92309e67092c93148d984aa2362252c0ed09493c9e111822d02413c7601c91bc9acb134c6b242d7811a184c16b4f198a4e113a78bd21705bd3bf62e685cf0f8d3be637f835c9dc7157c9154ee18136025c18a4ed18f821ef436391729b673b4421384211b653b4682184231b9d3b2602e841a9d8f08ac11282049d7f175420e4ebd80b208da75dc28906e93ad69648e3b855e4b2a6fac24901d208da6dcc12b1a8d36c6609829f184136b607682369b47090c0cb4d9b91a222ba6ccc65901b222144418815114e23ec8fe81089b0319b42cf4d7f8afe088c11385370f7a120a6bec6310f9a1a1a6bdc09b05c935e63db87bd0f2535de12884a7024135ce3a9832107ba0f04115836e81bb036406e8801017920c611f80af01b220c49194d65805622c26aac6ad0639353e096934e9a8f00ac86b826c9a874ad469cc8bb12191bee2908ebf0df5219612a88d92262219269ac3e1019934ce26986d690f321e427e4d2f835e23a601988e89a5b07843b588b09a374bf4136463791d618da67ec5990b1e193a673c09b05c5322e17a88da9883222c2f34c338b8e010c153827e982f169c87c492f8c3a0b92491d27908d523a615c88e380a6020a203c03b080d236e2d3802904dd22ce15588ca91631aac3f990dc8fdb239c3f647eb8fd622542f34879917e1fea43bc6ad0db121b630884570a4210f2433c58b1865216e2dc919a90b30034262483f8b7220de27483fe9043137c8bb481b85e633f2070c03d2175037606e80e10fc51fe648787268feb24143b747f3a31a1b623f8c169040d1c061b98375064a1a9e145859e8cc3038c91f45c9a336046a2c4c4b507e914963ea83ee896b46fc4414411a4421dc2206c41b083200242c584028747186c224439f8a9e126c058823d0f9a0f5c909926086bf1bf40ba87d3070e0fd44408825117e243c0cd830189fa109439342d98eba073c1e1427b8f9e1d1c911413184be097416240ab80be477a026c3dd22c101261c88374800f347425a8007009200f4019803b1a5a04b435584cd003e002c0558d57089e147c25c88b510420132055c03d006600ec69684cd003e0b62026d0dd03be20da024c007096a1aac68e84cd003e09542d6804d015618ec098831b04f6012417588d9108221244238857115a207c47984b921ba1b6436b81d503be1f2c3a387731246246c43d88751916149213dc5ad0d561334019801f001643b471d82f91082212442281df111622b440388eb0972147c22784e91b7a116c3f98ebb1b8d012600f804d096a16b468e84cd015618ec12a86ab07f609ec46c88fd1082212442388ad103e23cc25c84b721ba1b6436b856d02ea07640ea81df0f961d1c37e87731242248c45f887b09fa149404787f10092)) (q (ReplayFast.packedGroup 6 0xa846ea5155827e131a7bacdfb1d02077c7874e179c160a7c70b4df78096442a689cd130542349a153ce0b054e37da791cf5d054e3bb2777cf551d1e134c7b04eeb943a0e1c5874ee79e8a0a9c7754da19de20a9c7b14d6f8552359a6b4c35506c20d4a6afcd8b10ca34c26a8c5ad1ff935267738d691abe35241528d509ad335a4155829d1add35a66b48da09dcf3b9c15782a305523bba773cf751dce0a9c7914f75855a0a7c7ba4d69854235a209dc4e302753ba68aa8d931dd235328aad4d122aa3b92a68c2ad053e3dc2883cd93055635327bbc00d220d3ba615682a11acd35ae35586d89aa73ba46d58d53054235aa774cf771e620a9c7744f77853e0ab47bb54cf9b2a35341768d74a99b1ba430454cb81da128c1288122809b073c02652d78bda1c92947d28f0f7a1edc97692d724314a3ea56868f0c8a4a3aa64c5cd0b5e181a371cb0107962a320cec7bd0f6e1e540ce86e322e54ec69d88b32a98f19b4889947ca98b15942bf4fa58be217bc5f24d159a2a0bb46884d2985d63e92358cd290d6235828eac30d28c51b1617c91d4828b1b140a25321811a0bac99048039006099aa5fcf0b05f238aa847d08f297d530e7888f9705da3fe27c6cf0705da3e32a60c51707fd423e8478f9905d23c4a7c5cf8b05e63f1a848c2ef21223e62a5fcf8b1f8e0bb478244b58faa12d48e64acd959a125c2488abc959b2b142458acca97b0974138801ca6fb4c649be8a3a87870f741e154bb9c8e0be47984b5587960f4c5aa47258fa61c941fa54b9895a41b2a5bc7c5282304fc2624ab9a8222a8c1e48ab8969b1bf45a654b5801e006406754b38bd61a22a58c5ad03be3592a57c7d507e952b630b94a4a9570dfc1c38a48a95338c438f8e34a6bf04ac9af54a78faa1a1aa52c5b90c95528e2d7864a832b090c0ca482f917e20ba0f3c23b03cd52863ea8682a93f1edc3e0949d8dd21cfaa4dc7d50d0650c68db91caa8230f4c1e58b588e030e2ca1887008d4f0e2ca18818927865044353543ba2f250ec8b05499848608fc509547b86560d4a173c7c50c420b9ca3d809f046d4d562b087928e4b4d54392428180960a0221dc43b26a5473e2a691cea92f15943cb5495859a0d9c1635191a6aa4ad283cd0790ae6422a02dc7c500b6464414c4145828a1322a49c55d0f2552460b0916690f31c0c205817910f1523e46e87630e41523637f837f26d9275e016807e931f275c1c3898e93af266c1be89d6a917159c9155489801e00640645487864a1b1aa42c13d27994ed60e593b4a76f094407693b6a90705bc1ba548186e60ae41bb547b814651eaa3fc263028242920b6c7d307e104ee09d816ca8fb03b42404a3f86fe28fa9b6c7d326d901860748060a71f1f4c9c7405b80b651baa3dc62105cd51e62ea8418a68308949a054738b1651caa3bc0150022002414490b300c150e61129438a8eb16bca1754738b1a19daa38c6ef1af151be3e287bd0f6e5122a36c61f089951ae04c8097046d4f4e3e2830d061e4f4aa34c7c528a2434487540f98012002c07c546780b210729ebc6fd08164f5c27e41f5813207d2a32c4ab09f5518e31082e2a8c3028c11b5449a2d20a620bec17d28920072a2fc1ab046d51760f880cea4d7088c935545b864201341158372977f05d40b98bbea8b300d40679457802e05b2a2ac56925d50c061c38300a8a70e1ca2054518c420b82a27c3d3029a152c0cb5217802203cc90b4c3f987e1c9aa26c05103154a36130825f04c64a32a25c40b240e228c447842aa51f466c08f46a58d4a4a3a9bcc7bd0f6e1a3c9bc544982b206c2a23c25f04ba0b0a3a5c38d0e9544de11f83d7226e4d54a1154458b2a166433b430182ea1bf412187d307ae44dc9058881117e243c18041978476065c1f8544396da2d8421a8b76a883053412183d70a9a44dc0cbc881110a20944198196a87f1584888543d86e60dc40c28294a877072c17154398462048aa1bc5eb0e4d192630b8648a86b070c1ed8321078150ce379938ca863097c1318370a77718846734197a776065a48dc91b0ee150be2e68602a85b17ac392542b8c2e192a6c0c6711b0150a60c6851ca84f145451c50fb848243ea9dfd3bf11090ca619483c0a84b2a8c1eb8b8ea8471f2c3678722a843124c90e541fa2a61f04a09541d826a05b2a0dd36116c5244e4898da2a6c34d849f3541387160a0ca0954198bd64faaa0bc03502d9505614183930595504e1928370a6330e1c98c41f583ea033aa08c32506e547fe1c691fea81f145c5bc540d805a020aa05c50d07fd1d2e19291fe837b1d2c0de8522a6c31bf445d9360a813124c06c921ca69717ac9a5472984c2097c92347258e521e8439254078dfa1c9aa02c51924d1500e3678770a1af03e411b50d1813e0b8a450d0d11142435aa00c0e3243b05e490e43a58e920e9290ec40b0e0648729ffca33091628c28f6c12d1a8d465e8f69196a7fb15cc6ec41ed829a07b29bdc39726f543ee03790faa7f7124c24c8b5ea7f3005c00980f8a7ef0c8487253f583120dda9f9c17909f54dae9b59216a7e3018c163521da43a11b29f7c7a1269d43ee0ba93e721f6066a9f6c38b06a94fae1bf928e918305cc205870309fa230446288a5105642ec109819aa7d30a0c1c582c4a7cf05d49ee53e5864201329f1c321009a08ac1bb4ef982e6) (ReplayFast.packedGroup 6 0x15bc2b6857117de11f48898d7699731eb410a821d0f4a433a62fc47d046d311e77e859e9873002ca2b4c2780d2502a611c039013a03222a9d56d03be225c4698552919f178c6494851988e12ca30ac4df23d102562b8856d012a1854222449f8cd245121fec069084e100c8cd92fb07fe3054003933c80d333142c585b30b7e16e40348d0b193210842138ce5187a4ce40198055266e340493484cd09de14442598c81010622d4015829b184501a61fe85b30b1e127c67f80692afa4e94682449f89be1004934800d1872131c21184ff19c110f621e88cf2ae50ff633f8427084216fc2d0858b19722144ac08c2707fa4cf424f84df19b1127e2668055266e137c62f82f908c200a49d2849f2afe234cab9533d89be30c2613c40124d20024613933d1861560660e8c8926723242abfc4ff19f521462df85a100d21004428957e997316fc2d08039243255fc65c8851a74a214265cd21909be32e2428c4cd0d5612cc45a88ad1096240cabe885109de31ea428c02b10a155fe9d284df19263244abec45d1b3555ee02a8082aaf34014680546788fa519aabbc84b21d955b62b8856d2ad9355609583591aa955ce2b69572896715b42b786ab096537066e090dc9b3715b42b786ab099e55dc6cd84b2aaef15b43b384cf0aa155d604e801caae71d9c2a8443d8ae215b4308843caae31334934556f855643d2ab6c08f087d22ae2668400893f15c442388ab04d6127c14d80fb010155ae0ef8552aad310fc467c88b119d436e3f090da880f13bc203431d8d660c7231cc7690b5218e2ab3d451184a120aa93c3e70e161f1a2eec7d52a4d0246053809080bf017c2ee556587c21e6aab1c7090e7d55863f086690afe089c242555f801e0064065555da12e0a62aadc85b2ab342f410245dd8bba107235bc6b70625555e2c9858d0c114bfe2d692feaaab3fd47ec845b1c5d1af636086bd0f8d4a261da9288aaa716e42015551826e03bc18a554f89ca47a235bc0ef05c91ad635b86b50f8d553615d9174aa9747a41ff85b3231d464612287d323220fd2aa4c2452a8f0f541f951e1848a124c8f05545848a0f241f949d993fe0f344ec51a381c6468aa1bc6fd286d550ea5987ab0e4d55062d78602a5cf1c1c382859ea1ef12743ea888921ee4b9aa9fc3f504362204412928aaa7b09141be9267220554ee29d857eaa731f748c587050dba1cfaa9bc40909f9472612291c8a33f091406c87d50cb212548cf553587320e5430550d38962434c2f351c9a3920422a99c4a10cd254c63f086a2a517090494551b3a36652baa97c4890d4554b63eb8792aa571c843d58688aa530f6c95055278cb6035c92954f18b661012798cf3129e20aac1528ee4aa4b196449255238bb21f1aa90cefd0c05542ea85860aaa3f02ac18b867528f1547697a801d230e014c18b551b848a5362a8cc58b0809016602c841aaa2f09141f95515848a1f546cc83f290bf196c184885f2965544e83390890a42420aa88c65b0d0e217c18454b38fa252ca9ebc6590fa217ac34488f911fe22fc9eb550fa392041aa86c17f0361053e015826d21aa053a9ebc8a727ad542e16185d30c05479e8f3810aa9d71654a334c9b8b16326a798cfb929d63c0a178c2f11e61542659085eb163d1fe63fc83f4aa0f00ec20055058c461122a81c65909221a22a80c7bd0f661a72a7fc7bd0f661a82a7ec5fb0bea447aa7dc8a710c153e62fb85fd223d24963ea892507dd055e30087dd0d4505460ab800102a14d4e2e8860684cf4d4c1335233857648ca540c3cd150153de0ef81e31d3947168e28e30a9eb16e432354f39e223c2c2108f06a9c717bc34254cd9c620bac7cb4d658b5a3592871c5a921c548b6310922ca95b1a3ca5654c58fb653121e1c75307854f663a893d8a8eb1a34a3a54138e1e504a77cc3811df1481e3319206a29b18848a64d038b56340a3a5c70f0e954f0e38a93c2a72b17749ca40dd81160372491c571124521ae12d886aa4a7127492954338f7a1edc2e694c9299a1e5257bcaf706f60e145da503ba9c640eca199268a99b1bc4a6654f19ee20a7478854ef9f4a2c22a76c4751d7d532634694c8a9d70a847b450a387060e145374eeb9dd60e1485154e984a215fa851c38314bd4286006801301053bd68508ef521460bac7194e1b80664e926fcc2b110aa22026d0cdf91b412d565aa8a989a533d8c6948e7a9bf30bec17882f71bf136866d08dff05da386a6d0c2f91b4152ee33f94baa9cf028c1db814103a153960078015010546de12191b6a9c740eca70c5b925f5537e0cd91b307d953765ca83cb15554a8e1e98abea51f077c0aa800501753db67858fe505423db281dd28f2546129c08f4db39b6641ac81d84251b892be61bf8af89f030944251912e9e4703ac08d4d6d9ada3c8c156829f1f010a4e2eb8292a36f46dca5754db89ca4c6aa68d4d1295d4eb61909178a45b175c91652a3a75a50cc128928f25460ffa0cbc14d032d2bde587837f15ed3e1e50a838715d93bd685082ed2145368617982fb1de9352e6ca82ad1e25345668a82f305f2352a6b8cd711f0e3d8c14f8dda9ae336846b082a11ae136861568da0a36f46dca5054d9a9a2472aa6bd47328555356039819aa75b4a3c9d6942aa9a717c42f78c0086bf090c1af54d1a36e529a6eaca9d07962d5a6b6cd6d1aba)))) (q (q (q (ReplayFast.packedGroup 6 0x346e2e58d1aa0eb41d48c255ed84c609843ae83c48217077408545898faa1622af5c49b091a264aaeec5af0c8d36666cc94aea93b1c0caee52bb8fba180439f4d6f8fae527268ad2bb1add1ac668a86b0abd32224908915cabcf1ef43cb55e58e160dd2232c62908c91c8e37f837f0e45578e2b98e62abc31eec3cb52d7870a4b5a98ac1b90a8a0f4c98a49fdabba23244fe55df8bda4db253ac7d114e9065e3e98387032d577625693f2abb719a434e55d9884a13f2aebcf891e060bb47dd55d59f123c0c1758e22aba703acaca55d184ee468a081c80d020549fe1ed927e94eb17ac53a55cf86420d3a8c1c3d1230557363e791c8ab97102c90355c98faa1a22acdc0292b354cfe99f9516ab8f08fc0dc81e8a5274a4c846535d815e4d72ae2c70b06e148d612a8029011e48d2967c2550b561844967826eab8740ec8e3558386420dc41b787bb2b050a062e58280ab8302cc08251d38de61e6a1e7c3cf23a5385e1b48296854f0a9c1568e16ab7f0cf477a50b584560894103479d81ee1e7248dc7d70d3e4de434e45f58b1616542fa91f4918f1d1c85a87cb0d9e231c48d55bda3d241f2360c6c1098556ee90c950704094ece9d98354ab730e3c9fb477d8f0e1df43e355b78b6e56b2adac6bd099156ce1908376ab631dfc43355af8bb21c2499b46178c2e18643e350d7a8d6435aad2c66b2b4956b68a9859f0c3a0c52373d28128da1b9a16ec2dd0cde471a373c13706251b7636e86e70b3d56ae9408136813f187404f55a981da039c22655a789ea12daad2c7d90d453b8677080ce8253075c0948154ab471ed43e086a2813f24bc170809f062d568607583169a3b3474200559f8c3a35ea89dd13b0d0542461e3909122ad24464888f1305ea38ca4d6d59f135a01cc4c6559f80e201bc50a53f58e2a4fd2acec345067243929b3c6230a56113a2fdc5fb25cd310e9b3846f080600240058c430839566e35592fea217023488555998b6620daacbc527099156561418316a3cf09141e980af23cd564e1e591ccaacf0b7c0789566a4af0df492b5095840e425410155918b2a163c304558fa4820caaac6c573040934363e68d0cab17163c3235589892247da98ac0b726b929f6355812d2629284e53e854f14250ebe1d7832a9b4b16b46d253cb84a202748a287c50ce24f2a6f3c633294d042e096863b0b06379a082c1050426042aac3c7d11102220c48788fb2a8556160b9880aab0708ac1e055818f9e06e42a3935ca52b0f2c8e681b725290ca63ab8328aaff0b7ca30c09f28c14aee14e829f1b0935be6b78f6884f309e495d557d828a4adaabac9450039499e0cc831d8486499a099c133063953de30d844ea8af17e42ff859ea7a34f4411b540b8b361644327495d84c23bd44ae4a79870629e2a00c6330c6a300a959d2b3171a18d460753cd8b36164432353c58b16107a980c5930b1a180a972c3e90fc219ac3e352db87ce06049e692778e160dca910c32306dd244e3e981751226501a902d259040547d68b9869c8fcf1284915427f8fce09fa8e0c2570086064c97240bf804e077405f4ce38b56338c68150e186fa28e2867c7312381433633194008c7f184c31f5075a9ee378c0f08e2484b3096404687e29d0f1a543264df79d0e054a68dc2571bed32e62c690e0987f16b468d8d6a984f04b426986ab0971301e83a826a97f71dbc3d4868294e70714125855f040d27f629f891c93f31e843cf84ad09f6148c464c8c9117927c61f486730f8d27668b986a2932f0cdc87248358ba210620e6c55d010d07260e681c889d700b4aba421d906a1dc2034c4eb043a01a43ef87db09da16f437a47ad8ee248840b644eb80d24cc43728068843b087403484eb184d0876034821d0a1a4cc210ec4890afe093ca748c3f00d21b243d6856d042a08743d2856f132e27e45398bfb0a2e01bc4ec8c06932f12242bf824f044653a461f80690d921eb410a821d0f4a15bc4cb849917a62964037851717c227661c393c4932f01a436487ad042a08743d2856f13e2265c28b84e113fa021c96d838713b232e26bfc57f049e1472670c5d1266d32e69e28427271d30fe2668c27a66201a2604c5b10de907260e4801c94eb0e0486649a9a5f6047a24fc22d0a710ff60e7920480d3309c1fe8069135233842b6856f17ba15bc2b6857117de125c24c8c05093e27e24d4cc270ada15bc4d48bdd092e126460292eb13f126a61fe8489135249dc6bf49a9984e515a3aac7550eb2167a4a0c66909050ff6034940b07f911f62d684cf0ed635aa1fec48907fa55f423e9301197201a466287ad0ada08542b78497093229d42bf94e90446093c12590cf13f627e44a08997222226a428b9561088e167c4fe85d1070e341461f81e126d929d63d6856d042a15bc3ef87e10fb630246028bfd1816111c28c864714ea0e1c9b687692afd32e62b78bd30a2e14645f08a59070e32e4031806f23ea277a980c069260155fe3b58d06aafb11f4a2bc5710ade2f242b78571092e12645f892eb13d130fe3d68215043a1e9461f4d7781da1212252c03b080911f661385710ada15bc23e8d7717ba2fbc24b8499180a12944fc50cf893227c223ecc270ada15bc23e8d7717b911f623e8d7780d233862ad83fe88fb309c2b8856d0ade12245f7847b0aea125c24c8c0513f211f430d86a088fb) (ReplayFast.packedGroup 6 0x21228ddc77f1df943f681d911a9f3f1ed43e086a09f1b009c40f880723751fde3fb82809e7704f40c54a3f947e291277bcf8d1fa53a0e7878f9505da3fd272ad00f03be38f270ec5ad21e9380695e8fba91df23544774df7a1fa20126fac2f9289507be30881ee926f24dc1f1486b90d637d472a82eb1f3d37d617682f91c3926a66fc83f492331d5429b490d825a077c01386fb1032055243cc08f289512c60138df7096121ce6fe8f2103be3a0a435ce011e760bcc77b465f8396246232ecdf525510e861d0869f23324c9c08f43a190b616e44d4412f8dfa1f4c90e887924060dfc0bc865f0cba231445d8873110e24341ae816d256a1c9c356812f074217a4435520f844e483a85fc3e7217d48260ac816312d14766248925526391d66036824107064824651449f888e1d6424f8486a2cb4a148ec9164a45f0b6c0e5922f0629531e2dc95ac90f315c443c54b58a9a500aa46c6cf0a9a1dd2a44c22d224a426c3368484a8d3009c0ef90dca8bb137c93446e58dca56daa2acf151ff60ab46cb5107889a112c31185349c7738ec88354038f96500a10ec1b70e920872965c6bd25954c7e98f88daa89743b4014931ea86f16542c786068b97172c41e50c58d5a0d648d890c51a110ca6194859ea84313a468e5419802e0b92a05c00905291bee44588ad0df54fce01282a9187d4fc601492fe90ef16b443b53eb85ee09a4423884511e623ac36c858722694fa62f585ef151d30ee1c28c3aa7ab16642c7864aa61f002498750f388020ffc00490f282070904081523f81b248fa9e9c2ab055236fa9e6c243127e52340b982770bc24fc42eb53cb8aba53a24cbc341132d4a0e9f48283282609c41398c8f22a64a0a9d7c70327e51bae24695248dbf1bac36f859e94fb064c53e53ad89be46829c7c2d101ae218444283070f4655129bfc24529194d560b98da4a64310cc0b989229d7b221445395ca80bb017475e52f581624452975c0af23f54a3e92c8204a51b029c31382e2a43f036412280b3243e10d4925c1070f46492c40652878cb218cca6c523781ea0072910c0c523f146561e28237061646528f0c7cf0c6a0f549ea51cf87b6573a8d6c12d0971461e01a809928b945e67b9869ca2071f3431792849ee71f043db873e84cf0954133410381b205d4037925502053ad6120806f235a52ca2eac5d52a4520262f592e8900b1d9c2c040c181821d9c402880911e623c436c8587123d36c601586ad25fd098e131825f071e57126d2c24329bd366611787c680331f3c00c477787aa1dda68ac65b2b91344e1eb958092bb128c9e5425d84ba2572686c7d1286d33e63a893548bbb09142ee4cf781b2478267ac0631d6925569e9895499e736c46424ce98cd656521d7c141075d33560148da4999f169cab74ccb89da4cc2651c245295d323e0c0922098ef1284ab04c5d87ba4eb2616c09b251101a60348c7693fb01a4616498780d233da4c2c06919e9260e0348cca92ff01a4651497980d2323a4bbc06918b925d60348cf892e301a4674496d80d233ca4b5c06919a925a617f8015230d259e013928e92cb198ca25496380524c824afd4c71aed256e11d91ce92ab1884a344953870e4e3a4a8c7d32831175e1c393ae80b7175c02d494d8702440a49fc37d26fd24ee3e993ea854734547728f030546353249bc169040924d62288e2885d338641748dfa923b093c2bf48cd8fb648da394c069199d1b9e2c8800f0805167628c856a8b371f3caa442d584860e0c2c442a7848a1f546cc42538a822472025c2a71a26344200cc3cd2a2d0056025825f04c21ca497a928112620c441298015003209742b493cd2abe257200cc2270f6e4a1a00ac04b04be0064373804b0e524bd412f928104c224c418882270f6e4a1c025872925ea097c940826112620c4406987c1251a094c16a822d0f7a14ec00a45978e0627f200ac26304c20f1400d80150032003c4bc894f12ee24fc4c289750ae206dc11e859712fe144c28a898714ea55d22cbc26304c20f144bb897d0b3a006c27a8179098e202c29c88cd123a260a16ac653002a09742c8825f001e145c28c850d285e01fc77482c712aa254c49b942112a1094e130825f00960c4497a822701a61edc329893125021ca412e825329124a1c16a8565279a3bd44af89491276258c058823d0936343216ac00f0b221012129c7b709521644007857f0ace1012025c263002a09742c8859b04a6097c2cb8261126a256c4a6896725d625b4325863322f252d40fe82012816074c4b88ff51e263e647b98fab1d56150c2a4802b025625ac4b481552bda20644b288ad05aa4d6c3f18fef009612f420f8fd2a2f3256c975859b0b22192c8bc540b929a0f84a5a52eba5d6003caa952eb92b645e44a694b52abe0804975517984ba098477a494da2f2256c12e826128162534847540b84ba098494b494d8b22166c4a6864aa2f3256c1e483d512ca45e44b8494dabe62534a0594552abd57ce0e994b4833301b40cc55f18ea21e5aaf6c1cf2bd945e6131826107ba45e2a40c7d3239151fe07683e703121c54a408dad28fe0264090479f8496159c10247778f9e0fba3bac7770f3e1dd292ac40b24a957be27f80aaab7b19642c44d39a80e34e496f44118f9e10441f751858cd21f7439e86a2a00356f4736845b20ad1ace83786b32001)) (q (ReplayFast.packedGroup 6 0x167a8b4c27722d14cfe11e933ea383008c8e0427f84ae09fa91ac3f924694d761e9935c918f1504463410b8056042a671c2f919c5540e2f79502833b1b9c0ce52f39d023a641758de29f0f3a0475582f91bc521a6a928f86875f0d441d7835482674d6c4348132a59359743044d6f80220a52582cb21070e28823d6c7cb0f59246629c84e512312be657c8b20853b304c14e8c8486f70e0c1bd8a4a95031f7439f43bd877a0f5c1e58b04877b2a045484327864e0ef243cc45b10f1245e09f95b48beb18040988d6f02621f64b0792e10bea4bcc48b86dc9707046408882368e231c443e34b5196a22d0c5b98b6925922e0a1bbd65706ed5a960f08d468897029422546b98d720d4ab51c0c3018a00720c3c18724b55a8655283d717212d761e58b5c9de753f43988ef2ad3f1ef43cc4b85953e0f5c5c2416782b6059c00e569d8fa61f3c5c8569982ea5a62b4dc5b90c9e100c3a8800b29ed5a660cd925510450fbe3e983eead2f058c0ac801caa7313bc2768d68a63f00a498f45dfac4a177aa92c385070628ea6e4d2591b9135bea9c87071add4b4e33286672a4945a6609916889773b2496943c586c212ec1e256958baa5912969d39525a61062768c4df1da15a4e5b9835f16dd4b3e1fc92cead23050c6d24f7d855a0a7c7be568d94622d8c0ba968cad1f1ecc3de869aad1b369451855adab5a45fa08ec25102395a2e3738209041600bc92c5689839214cab43cf2f1b520ab4817490d89a224321ddc3c907a62ad20a0c3bb02820caab42cdff1e56117c7975683985e232ab40d67d1fe557b689995ecacff0f8c8ffc32123fd4b2624590cc9c7738ec964567d9b2210947e7557b806655ea26ec5370a721374263567982ea175a7cece351e2a0bac7cd42f1835e3cc2176c2f105ee0bc41768f9c8ffb00943fe504d87c60c841e24eff88a6397a70fc2ed05f2387a178c2f11dfd3b9e7738d569bb7238cb3c4dc98cbe0f8a6dbcdc91bb641342138db69bb710842118dda94fb008c53e567b87c60cb49cb5679a55642ccb185129a252533ab3bc62505c1346e1fb8d1aaceb38fc17c8f20ac831f742fa92e10d3a1cfc33286dea52f16f4201518b9c160bcc77f515780220a42283c05d0a0e08da848d64105c51bb637693309973313c66082f919090dae1b583e72c9e0ecc8c5436b87ce0b84abf862506d505960b2950685bf0b8465c82de9f1742447c591569de71f643ca42ef9c620bbc7cb42e9a52e0ba417a82ef1de559ce98e8e80ace31b0c1a65299a62e4a62b1cc6430c8a447cb1c491192223c1471282f91f8d59be3bf86190c9d129e384818a8743129c1d0566d8fb219144ec5299993a4a6462755b184ee304c14c95b1289159ae7c48fbb05e6388ab34c0e1059935462d58d50989752ac6255667844e15fa4f8c5af0c9d24c62e785d313e230b449846f58a321bd2b32c06f1375598e2d9917485874c9c16156618a324682b2ad65507c5597e05182e4acbb45d496951bb8b5e555c30491bb0c9d596e3e8872682fb058c0be56598b5e550464d87890efe54829d4c09b27524c42186c30d05851d5e3ab875b28ad595e19192d8a1d743acabf470d8fb21c343e35655865a0f1292dc0c324b5593e312964ea72f1d749cb56538fb21a72996c1fb26595946a3580ce827b071c11b813d078958560089614a31708dc1b5c36b0f8d30a60f9946b1852435a386c5d5083e1c348c5564f876a0b82b26c6bd098d45e63ee9178ac9708a411a811aac930024aa956478532162c8cd4c5fa4ca317ab22c05d083d590e1248204ac831634201563da2d255723c5c4df263515ae274856a8f031e043c54c9f993e089cb1e563f822e043c11b563da1a2164caae563b8b4e053a904c2272412214ab1cd6250f8d46561909194ac6f0e3c36f873eac6b015c14b563380de26e2b18c375065a0ddab17c70b071e35bab16c7d72a4d54c63359530a49345a414b4711a4921c442cf562b8a3a15f42848236ac37164cb0d478b8f161f1ab14c7db0f25589e536837d177110762ea841cac4b1c4c387859eac47072429b4a4d8dfe2932b10c2e50b320caa996d32d0196062ca35561f8c461f1ab0ed30306a14b1601c92c4ac37166438b5619813e0c4ab0bc61d0b3d585600b818aac2703ac94f56118efe1e243e3473b8e5e1cec3e35523a266548c03f560f8f721f1434e47f38fe60552b06c7db0f2d447688e864e84e31f8434e41a584e2554a0cfc19f034a08dab05c15b25b158268fe91f8ac0f0ca43dd8d6eac0b1d4c19452f39ee64bcab01c5bb25c5385e2ed8e16ac03185c2cf43298dd21f5c3ca42738dce09cc19455ff8946017aafed55705c957ee1168227040d57e63dd87b30e7d2b461ea83d315a157de1e983d5152157d635a924106a557ce4f289dd0d9e279aaf6c18b046d573e30e95c98b72193aadbc07b2aa556b6973911aab2b1e0c35a4f51884e3d42ac0c2992aba070c9545575804634b2283c507083555be2c58298aac30e2c9a6555fa41a517e0d0945eaa93186432055458b5e31b66368602aa4b1b7c7b955238342537ea3580caa97f496411b544b8ece1db47e44a37946e38342d18e0a946f169c2d58e7a945f28bc5168a33219a28da84fcf15213e3ff298ecf091e1e3c344868dfaa57b3fd47ee8e33121a3fba95ad4bf1fcd4a160ef921d9f1a) (ReplayFast.packedGroup 6 0x469c02f892b29d60c42b79c283058d5bc614c839305295bbe13b8c12addb3c2c7f282ad1b195bae0508576a4c317ac34292612cb50a4e9ca82910526015c24352378cb6238233bc6770f8d03c60789236add34bf42c156e7890a03c4a7b55e78f6e579a010c021187d5b96a42958eabc31ed4af04af18cb619645784f798cb6249233bd1690ced0a7e6dd829f1ef110461e684108c0b3bf430256e3a23e1e5a360c7510d815b860ee8e74adbf561ca0652b9a5722cd2b6ed6dd0a9a152c58856dd9522152454156db97b60f345e156d9892e1a12b6bc2430cb65342b6ac1c50a6505060a09168ada702c408247118f761f043e18710871b0e340284e859e5e3a140ef8dfe8d73051435c84c8a83334441578e0a877f0c848ff87bb077d30ee31283b92832563a57ccc3b15f11b6e471801100261b6ab68c097090d5b3e31a86d8ad9b447c3ca5243849e54320cec7d9033a1a8291cd243247118de31b8844ad9718448eb56c9a1a243aa1fed397251a0ff2b63c71f0b4a29f2b62c41f2c8a00440e853658832106c2c99364ac3f51e42ec8513121520d641a841f002203d4a7b84829337266cb0f4bbb86fa2eeaa7cc9af00de287256ed4f921fd165e56e8aef15be2b94574859715cd4cb606680cb00224cb2b61ca0b2d830df454a56bf86fa2d1a3afc3b90ebd5af67e48fc70ece3f0ab5dc61f222559c6b388138ad733aac74c82f31bc547064e5838713190d3e1a79485297907c61fd812d238105760ae81f100ba0072260c4c1215d5ade52a920714811bbe37086ef0b3d5ad62b291d2960b428c58244c38d7a130a4cdc383070a266a09cc34d02720d52b59c009083d37de2d58df704d54c8e991826aad6317bc5c65279a4f22baab57cd17000e363ab56ca5d157f264424a8a54934f2afc05b80b3134d2afe55f80af13b91d7e312875e8bb3017c2ec4e418ba2121a68cce411a313bee77d8e0705e63d62720ce41055a37f2b49c25910815a367858d8d05523eca764d62506e917669e184191d9217641ba56578cea03dc18c561f93160e1c4dd5239a472167aa1ed43d218157966ca8d4d05f2345a9ffd3ff14b9505ea42832a8db7074402e46d5826a505a2c1c6db0b061b52a0dc88311f64aaaa06c243295d4ffe3188a608feb1ea43fa44f18b7a13c2955c6310d0947c69c891dea187360423f4f6d97922f3c1af8a5491c7238c20f460d8fa618343304a5394a647c45354db189aa36c2041c63301052b465688b7d07ae2a72471d1490ba91f2604890c2810702dc17e405180a2020ca068055010a045465a8cb108424c9c65e40518106021408a811300a207d63ef932f0afd0146042808302265034899805100aa043408a802d11c64aac1d0860b03ea033c9c392a5038a3c5c4af885b2432038484788690a1a15fc3e4941b27fe3db47e553ffa7fe122cb49541b9f4a28c45af941b16d114e60e48538ab7b07ec0f98236aa5354a4195559787b642541a9557b87423cc432655038c3e112278ccf190b32565aa72c2430b113e967d28b0d0bd62c3a9ded1c51fe54d9e30f844e875b3bd41d68910a57b1f5c39f461f8c3e587a7b4d46d1ed1030626a80c08a4f149c2624f6d9eda4dca850d5e5075d020e04294e10066020c97d92692556163426690bd274a137c8509555257a4c7e23184571c514af695e8eaa86d70dac9464455a63e4d9c22a8e32a6cf11842298e28a63f38ac7ea845b1fcd115622a8fdca56338ac7ea84591fc5445e3d49224a1434edc2264f898fae1e5a026c32100993da688b87c69e6340ec3be4ddba6ce1f1a041d3bd010533361db8ccd0655301e518838315c1258e8d391590f39020e04194e12a06021407d957b00664ac4471803f1dd6182c7dd8e231f723ebc7b485a30b8a03847818e01263e3cc40148c0712c60bfc9464a7994f23e245134a79870a29e2303c5930b1a181a1b5d29b026d020e1b5838f06f25384a818063010a034404189110a264edc5188b67168e2d7c4608b6281070214a7290a100664b64471808301a255ec99392ab06d60de4a708063078e376c289968caa3b3a8c26a8fe8a56b1ef481d96549bb7014477a8cb922623c5c1d98b83256a53cc2108e2705f23f4a1b5d0a1010a0dac373837929c2540c01980d125b224449cd84890946595c5188b6716be090cade46c7890a1f043de86c71b010daea8e832d067a5384019808529ca428496c8d2f078e0de4031839d1bb64fd43da87c12d1a09441b58ef49a371ab4095808d0c26346aa8ec39d0066428495586e72a3a1f046ed54a394360f34515531f9c463ee47818fb1011e4c7a9f4c5af0c0e164ca514ad7a7d22b5c2f88a8cad57360424256a9a2a60c5ab53ce311e220bd47e24f89870e2cca4b1ce231e063e243058f3112c55a6e7da8e231f623edc4868e9aab171664ac545ed8bda2792b2ed03b2c21595e5b38ae10bda2da2a81c3a10109531e37394c6a5d70f4c9754a7d89a629f290fc48f243d4a1e2469286a5070e2c94151e18a864782081c493020548163739204a7af186cb4d4c9f8616327a881c54322051c8e3e9872290131f444044913870e244a9e5c7d52a0548be24893d68d4f1c54353492b8dce24aa14ec29d1959127e336849e81df03bc91746c38fb64f2a0a0c6c30281583e29384e50b1a113c00b858f0991549632286430dce))) (q (q (ReplayFast.packedGroup 6 0x2a645b0854116c9062e0c5835f153e06e45bf418b87de090c1af8885167e31c45b7405b81c20b1caff805b022e043c070818b06a652141c582c70072466c12f858f1f7e0cac14280ef0039062e1c5805b022e03841638fad072e0e2c02d80e1058e0a6c17f8285050e15e41968039270e128c01c84030b1a4464b1f858f24321334adf811702fa15cc2bd850d09be062c38b81271eee1f1cacb914d21b24526a6194cf084a3bda86ccc9f16c53efe2c5858f2b020caa7d6d19b0072162c9c3955c993f3a7cb408c9f1e0e3eb40118d470a8e30fc8d44fad993e09a442088ad1e0e4d6c86c8fac9e0f3f342128fec993f3c442128f068e6f36542128fd28af31ef461691c680b70384163837923fa016c1c5839704a2128c08d8f23212e55740738593089a094416384a31e4624448fe91f904ee12240be83a10ae61e6ca69850d09be2d445178579170a50942f587370fa24d845a445798ae63efa02dd613072e0e2c1e391fd01c20b1c13b848902fa0e84a7582510946046caae8c9f0b163bd402d83db07fe14345178b512c960d7ca66405ba3fa0b1c128955d00b6590c2af83e10af24524b1e405b84a2046c8fe82c72aba164cad48c9f1dea176c2c5805b09460f1c849827709120a6c0be83a107c61d843c083ff099a14345178b5109be3a7cb25931d1ff630fc7f6564b8bd624fc5a7557d8aca1e6aab7c50322a9512e3b5944b1ff954667fa87691fed1d7e920875f0f8d1e563db87bd0f291b162d586c51a05533659f8b81299a2a7a2eac5d5083d14be305947315f23ee2238c4710a5d3666243852f814a14bc6cc4b0b961e2c34585922f160d542607191d88833106c20c80092a31534e8d083ff2ade0b1aa39d4d32a1105f6a02817ca88f55f4872417d849a05f275cd31b0599093628c921882fb146c126934102fa42f40d8417d849a046c07680e90a2a047c2bd83a102fa182c075964b0a3206340d480d1083647a4200933107fe00342c5858d28e6593414a90d11dd23bd475c417d849a046c07480e726820e540d8944702f958865d7837f17b14dd69ba90d8a8f30294226543b8cb247da297c52f089d4f7e3a893de876f028ca4283b72c414d2e0798786a4df1ee493752e3a8764b8a918d23126965ac218cc0ab0632595ca3c567b8b7e4bea435cd290d6210944354ad9ad420f541e98ad89b3f404c6cf8425200d59562d18f630b523d922d1c5a70b4a168c7b355bf9aa23c4c2d18f109d7348c49b98eb8aa0b17acac352918b72192ca158c7d2aa6186c0049290a317193463e96e2818316a40604e1f85f6382a694cd292316387c6944f39acaa59eca824d5f83be15625b1cd751a9a357c6cb4b5f96c62da45b3922f16bd333611b948519993ae682790431d7223f479c54cd8cb612d2965d2cb27f2132a7c5d5bf1f15293637e8a4ca7d7533478845df8c8a190c2ef93eaae1f0a0c940570d98fa4f54a1587172c2158d61ea9224a3533f7c7fb85211fe10c4e8d4963506255bee06b80e313895806afa87172c015aae73a8d25055a382256fcae115b62b7c57188a115d119de30b8676ad533f9478582ab1f6559b68b48298ac7313b498d56379fe63c3c7fb8feb1d4e16948f65547adf63f8a5f6c0a12d5512565318a6d092a26524facbed13ea125460053eb87ce58da131c26327d5197632e930ea6ab1da49aa44eba68a13aa666c0a31999525e3ed9496a5071b9cb54487985f221e22b1c6e7250513062b184c0a5331f3caa34cb9a53232e264fc22d193d0c3e310830e871b0e2c1c6561784c2585aa47c7cb291d56b6a6495ac878b0f14148519587ce46528ecc65923b156061f2958092331d5448c56378fb258e29f5c70b2c6d1b9637386e4a6ab16a49f54eb5893a3ad269ad66d0d3d317e1be93548f871f0c62f4389874234d20ccc38903312ade1e48ab6ae1737bc73c84d31cd9458618b9619045a4582961d259041147ae961823125392d561f391ea87770eec5aa57098162271aa1dc61d287648a2b83cc3b0f8d1f263e49656abe31f6c2ae95f0ab5756ac946430f861e4342b12c3912a19566e14193c2a2a7454c18a4f7d9e9a41cc732959b20d13b9e7fb871f1fe51c06b128700853f00cc773829f1efa001ab33cd21000e3712af5c47f09021edcb33547b801a00eca3d49e193ce268c2a389e0957f57ac55f436587ce0d9430b570589061204338841e9f8716e4a604ed39da613542678eca9f7f389474e8fbf1f8624347e04293a1521e74149551daa3a3f8a663c5b9198d5c0e4f4835f13255c0656b854f25713a7e6988ea9084a3a7a6a1c6fd02ea350c27e4e999d32009c0158e049d333a2c0148dea9c333a647c78e191f2624347ca56ff8fb6447ca4b56fd9da641a42698eccadf7364407f8e2eadf33fac75384d31fed3b4e769906f09a241ca160c2c126990b9e1738486a07b003481e49eb892e122c24c89eaa68f00a49a3427f811e09faa8fc0f109094ee60d793b88da71b4c13453b9872e01428a8c5a70c7513ae373915109d54d360d7805092571f6ca7441f783ee4d3225dd3f50975191e980864683ef469c0fb40f3aa3e03cc07b841a83ef24ac02f858b277105760fb815caa431de43c19520adef56ac61256f5a3fa55726edc5751bb5558694095a109511e1e8d380910f391c4679887870e2153aeab093949257) (ReplayFast.packedGroup 6 0x2a4c3348aa30ca61f0428a8a9f296617ac42f88f904ee243c686837923de24ec54a46d3952619d454d469795460e844cf465d80a2047a2efc2f72975048e0be8051024516ee0be805089770f9c48543efa5263cda1e2d4311a290da632495492bb90d962d686d2867b05f41d090e1169d0cbeb748e1c85df1bcc67c40b98052200c05c42b58f9e1dca146c7b72d3d07de21292de810301440be8080834b00a4135414382861a540d293e88287050c609827707ce53842dc80e107fe0b1c177414382861a549f48143034b1a541cb95448287538408d414193aa26449e689e48237332c42d90bd034a046c0fb838b072e0ad40a0832d0536128402f868f0ae61a5c2dc955307fe137cb3780090016133428691690f8e045c2bb871705fe33f43b083dd125e050a0b5c9c113964f344c64143a12659cc70c832f05d63a7c0a18b630b4e327c0968f0682831a3c34b86e706a657d42dc955307fe05ac006850d051a0504b0041f7834a046c85e86e703ed0bbe28b8519073907de34786970b72554c0048e170f8e59bc0fb411b834a42f4177838b072e0ad408d864d0b720ffc286970c823715ec2b9857d06a61b9c3268c7d0952462caf387972bc2163461d811a85df06942bd94a52aa6185c0048e16834b0bbc0d282c685df0bbc3478697217a12841b2833d065a3ba484985730b72554c1ff8fad2cde002c26685170a1a146426f87c70aee0e74389870f06ae585c70c967306ce4bcc1758e3526be38821b3c9ad26e636221b2c2ef217a1b9c0fbc4a10b7203841ff8fad0a2e14640fb839c85df0bbc37385730af60b1c19e85bb23150bbe66394ad0ae642f41778365067a0cb41c793f521263ba428e8145099a529426f864d0c3a186cb398e190ec20bac197ce35187e38b2177c573217a082c83a8365071e051456b8fc52d4e0bbc2dd832f25c64584b0143658af60e74397861729490d0e3c39157089d0b7e0378c5e857737340038d24851b0d4cafa832b2472456c43341f786a61a3c34b8d6906ca177cae4416bac2e176cb83415f9bf6345c1568e30828b26b49188d9282370b1c8d381f70532557402b8d98821f29d45a940e7a3e249e2062c0e70236582408d86e701ce092402d80c5021e030c0a290b32c7e4a9492c816b2afe0e840e28489094644940688d69211e3ba45708adf2462057a0b5c28d26d5051602d817d0739046e073805b049205f41ce811b23fa563208dc0c5021e030cade86e72165039e073805b02fa0e7425183a101a20d4c6b483211dd2046cabe95f11a3a43cc0a28f071b1d046e1de8fc71f8a477c9c8923081cf016c07383dd207609440b582df01d60fbc08d416b894605f41ce903b065a0cf41d091c702d60aec8498f8b2462364c7188f111d523ea47fc8f971fa243b409583f7008a5a4a15dc4a304a205f41ce83a100723c74b28921903120d9c2b28ee916165a040af92310e6e18cc1a140e780b6039a074cf0f1fea3f6443c8e2e81cf0cb419e817d07420944251836904c204dc1ce83e307660ed425d816b0cba4d0408d96c901ce03a42c9858d0b320f1420183ff27ea3ba4006891909962c2c15d88648cbb00e49d444bb81d60b6c9c9811a86d3128c196833d02fa0e8407d839d097605ac32e91fd1f163ce491883688cbb128c12883a100723c74b28818906ce3ba4585865d10cb15ccb40465dae02057a25dd613238e00e49c392b487df00e477043699c623c447ed88791ff10d0e0be83a1144e2ccc15fc35f164d0aeeb80865d08c6115c72f416ba72a12ea0afcff908ae3f6a0a1cffb1fb63aa478888651f2d04d612894c4822f1f1c1b4944880b7016c08b95070dce057c0b592d9253d045e02d81170dce094401a94390246582cb28411780b60d0c1c59199230e043c08b81350dce00d40be82c7212e0074b5193d10a1a30e202dc05b0e7a016c1d0954500b6050c76f811f1f02094479182bf091258241bc838b23425ad448891a10a1a0fba0a1c05b057e3b7c15d838b072e050c81d95a107ba0e84b2c82df1dea047c8d08489078e17840be8f810a1a2d445a68a2e8287016c1cb838b057e0de476f811f0946047c24491fd07424c04aee83c702fa4a7c12880eb21a256a477a8f77234213a43cf850d126e47440a18a2e9dbf466402d4b4d92a64f345a64ed38dee13f2726d3c508053776a0187a728452556b2789550f8d25ee6ee842712f5377682784231bb9062e6e59077084a40fa0a1c1430315243676996fc8e7350049cc465da102419473d890d1dbd0ede2128e4c80b70edc070805b287249ac08f865d023e0b1c1c596468cef36342128fca876f1ce402dc3a100b6128c0708677076e535c32687db18fa09441c583531f7e5bd41634fbf821e0b1cac096e4876f038402d83a10cee03ac12896f30c9a1f6c0be839706a640eca4291c723120edcb8394972c5519de02d83a1094619343c4877f18fa09440708fbf1e460e8416391fd0cee0da4aae4fbf80b60e8432680e1058e3efc3c4838b07c24aa4ad84fbf80b60e8432683dd2076567c8e34fada1e614342064f7796d22e345b992b30dd52e16286814487df05f41d08b51145e0fbc1af8b848d6334a421286b098e34acc5f4863117c92d960be83a1255a05f41d093fe967f2d0c5b48b8d154a4acc87c43ef87de0d7ca828b808af32a8c2a58b78850f)) (q (ReplayFast.packedGroup 6 0x6cc8b882cf0f520c6c19083ab152d04be097852d82ae146450544f782ae146c505412f82ae282c0be899f0e26018c4ea812f154613dc0ab8a0b049e541cb1244f782ae282c54a819f02ae282c0be899f06fe12bea828ca2825f27540ab8a0b00c605f44cf807100ce01ac53f812f154e13dc25785f5154912be257852d152a018c0ab8a0b02fa267c0388a7f049e13dc85e950c8a5b2a7c37e8157141605f44cf87d3048a0dfc0bc83f5110222fc48784fd084a24ea27bc157072a282a257c1570a2a282a097c157141614540ab8a0b025e067e28d8aa4825f2a740ab8a0b153e15bc3e7876102fa267c122894b128e1b3c37e8395033e2a6c06c812f08162a544148a93240e198c45188a9114a450445f890f10c61ec427b8721247e1d143a184af0bca17a4885419f82ae282c54f87e1049e05f44cf842f1292128448e819f152a0dfc8c8419f87ce54340ac816301e2547c0cf8941015614b48b883210db520a61c8828319d2323c904807d12d11c0632186450e01200e13b95a08eaf1d5c13147f38d5a04ac3f94755ac5a1d343a794572c5d136e1c183f482af1d543648157152629d454f817510062a9426d899f105201bc9458827102622da460c175251520a653a8a9f0eaa1b244018aa509b6267c3ef824302ae2a4c0c683792d860e0c53f86e9154e01bc4148885102a22de4e0888890531f3c217952712920fcc00c83c7152e560c3ab875b0516098a401c2430dfa0e1c9ab44db87422a8c3ea824314ea2a7c26d8a7f07062b7c1fa44db8eaa0e845518a75153e2c2c3748aa7153a1b240ab8a93031a10bc1cb88032d861c2c75d83b1153612440ba87d501c6196c121896524aa064c43e88b711ea0fcc26d876d294d0ec63ef952707ce128c8a294e91aee14ac05588e32b060ec4ae2480394ea2a7c1d08aa30faa055c549824307ea22044428825114e479403188032b962d4c54d475594ea20a4a14894d133e0e8455187df14ea2a7c2178b510eaa2a84afc873f2a4e2a54b6088c11536128c6bb95af16a7128c12881f51f012a8641491a08eab2d444a6899f07422a8c3ef8829153a055c5498a75153e0634217894900e629fc1218b532d860f9c38595271d761cfc2f093070bfe17e43aa911b1542130c55384ad0eae2a5c1f183cd2036108c1e24b53929a267c1218b5102ae2a4c1d08aa30cb61f7c53a8a9f02ea503444088bf100616242f084251da61cfa401c3a110052d465a88073072e29fa5a8c24306f225344cf83a1154629d454f91b323c9253653a8a9f02ae2a4c0ba824101ae25341bc8b51154601bc945849d24292d464a68397129a1cf41bc81571526035c12087df14ea2a7c2178a7f00da479441388132a5e04224a6c1571526035c1208a75153e05d40378b511382055c549806f01ae09043ef818d085e0424408888f08621784afc95272d8520a64a6882896a34a2c54c88270932470a5a6c0d70cb63ad2585c157152629d454f8175085e0e845518517154a17ac3e88b0b1536128c6bb8409070e34e2585d3dd09223254ae548298a2e2a923acc4a31aed055e3ac882907d20634217894902ae0de41c396c3154a0a0c38587df282657143e391eb064218941729457241a1cfc19c82c882af29d454f87591052267c0ba842f2516208c41288bb1102328c55180f31616055c94d8aa527ce2a6a585c829133e29d454f8175251620944408ca3154601bc121848909422a6c06c96988eb320a44cf824314ea2a7c0ba8a7f07064a2c3ac8823104e209455188bb1026220467b83f515361e842509537253520a61218a75153e0e84551882914fe0e0ca068adf91022094438c17529a920a61218a75153e05d40c6842f2b420a0c13b8a952d861c0c9688871118620a49a7819b1536018ca654a75929a144c552494d929a275640183a1133e270624c8a98929b253443c899e929b0e8455185eb125f0e1cb6f4879848201bc3e983870da754fc8e4442f8ca610bc55288790da62a8c1d086690cd6267c54d8a9301b224bc505806f048242c4408880d104a22fc891894d27ce457454a8a9f04ee4f0c1bc9480925f1b4c551866b152619a454d83a1133e21e42178aa50ca61f0428a8a9f0dfa102cae59409114622a454a88bf10c6205c27e915d042209dc85880490e2701c453f46d390f210bc552892f133e1b4c5058713245e24de28a8a9e8da724bc4cf8879085e2a9432994b311fe205403782411d6a42c406b86d2925f10bc55285eb10f2194c0be8a0b04860e1c2c4442f885e21e634b8a9b0cd2200e5518787892e2a6234bc49309221a5a217c51b0f0e21e4993842f29962a6a217ca0b0a262a7c0ba87870bc2200c5518653129210bc0398a7f0bfe1f5412185892d864764071941f152510be0ba842f2706223c3d088f90d1121e65058513153e05d44cf806f048221e454d891981b242c492a880c90f3282c4cf806f0f0e17844018aa30cea43dc5494787941621e43378a930cda2a6c07188031546194c3c348799416200c5518653123219cc3388a931536038c3c3c8790a26527c54f8aa702ea49543e688f50f0e1a1a48cc9490dbe282c3db87c10e7e21e61bc88031546194c1cb8a7f0bde5392401c3a10cd219ac4cf8a9b1526146c505806f048242c4406889f2b96144c54f47878c5e2a62389ca9b0cea2a4c06b8a0b0cea) (q (ReplayFast.packedGroup 6 0x18041cb92d29617046401986e725864d0c9024931aa021b9c3ec87930dc247d2189c66b12620c4a56fc0cd1de927062278bed089125ee5c2912c831725ec0c54947ae16251c75684d11ce5251e26784d51bd91a9677786a51d2a13447ad46a5899e135474645b7a64e251a284c6a51df1028e0518c7d01d64f54a6340a38c9a48a41ee85b7014648a43a9960c8147142430e82e301464f94914450982fa187498b82e30a1209444e04509a62e18741718f310a120944a3045b78b6e307a2fdc61d04c216bc0a0868d262e56b42fd85d30ea65864b3b4aa7859e4a52552cd9301fe3f9253ac5b926b119760be865c940300940158d3c88a7184422985e721a6222c24e90e693b31f6c3be857e8d8b12744ee41ef88b6023c68181ef0c22116c17c81a50a8e1b124d5d32729c21a7a4c7c053010124d601980808e03014c15b80808d6b1a549f443b79a420edc73345f588b6414a29bc2bb20f61094820452d89fe39b21d1c6951fc50e260668e24863327944c8835f13bd0b7e070864525f605041d082cd0286038497d82c7059a100c00487d90dce1a8c4ec95a50dc251bc1b08ed08473082c2fa4141907e468434a86930afe08a4111922b0d1a0a6c266850d028208e416f86bd0d6a0c643b0885b01c24c9c010cfeb1c5e3fdc6c880211e1d0c6634a86930afe08a491582230a1a08e467e82df8c0217dc2d786930dce167ca928aa50c2d08e634a86930afe08a42fb85af0d1a1b9c11c86b52dfe33f211cc6950a1a1a4c2bf82290c0217dc2d786e70b3e038430b871709da0b7a0a0c4ed0dce180434a86930afe08a418c87bb028208e467e850d0632050430085f70e2e038416fd0b727d908e653a9496828317dc0a0850d0d2a1a4c2bf82230b5e1a34373861b0b3e44441d141418632143434a86930afe088c91586010bee16bc552850d0632050434a86930afe1eec1118537078e1bdc11282392456247430085e10dce1c041c482df0a5a4df49b68b690a8a2e2216fc93518964db452f82df176924d695880b31269050634a86930afe1eec1118537078e1bdc11282392456247430085f70b5e17841d086e7154a1c04070898f26da05044d5854514012a963dd8cfd18a6413438b43198dce1a4c34a857f04521a343e385af06312a8e1c5839502d52a86105812e863317dc4a440598156595c02c831884b7096c6434a9fa85e39043014a9dad7a512ca8c4a9b830a0dba54cc76d0ed63ff254ad327152a2e0a54bcf0f1c5e0be47fa4a95adde203a549c4ef24d1275e4eb8a7f80a6203a53ac5b709ee54821b4c5af19360da2240c0eb0245080e6bd965f040511fe01c93a0861f11fc1878480945f05f434d4a0b80b60b32195d485282e0cac1b6946a93ab186ca5249c1ac2a51824cfc72f0a3925a63558d328ff31f4c1c287f8929b1b9c77947138e26581a4a5c07304861f542f78df909b520d6b878aa8874720d4b7383a29293186488e45fb8d2616bc37390df1dfa17ec30442a38d36174c151494782fa203a4a0c03919b524de355812d103a23cc6b581530dae1f2c0c98d38922f16b401282a904d922de01181a7855a30fa09dc02f034e04ea030c0cd00c21932448c70b25791efe86a81508f330af402d4745814a557a389c6e70fae17e42ff96cc86570074144832a8203091408046b9834e01422b4c8910ad2332cab24417ad2228ba1f0c5ab2645018685e856900c20f84105434587fe10042c596b2851b295c5eb8bd907562772030c06123c6128c44887db0ad2332c90c80391af245ac3c9850d19f2032c98787bf1c9a5aecb6841bf8ade15b45ee4061a3c6018425441878de61d12030d0bd23c615f42b483e1040e06fc3ed88910f321e6c85a820b0dce0454b51834500c2017c8f18569217a05f42be8207045a2244146926f0f3629cc3ed86f30e26245c0c3406182fa1b9c03086e9082d0d162b490bd0416478c2be8207037e1b9cb51811502fa1f6c44887990f3642d439a834500c2105e37986f10a3a105c88f4345912215a43cd8735217a478c2be8207037e05f41168a7300be0d1437986b9030e1472452c57d005a0454a91489d8f261e1c3a7874d28ad224685e856907c2216c1054863aade08da407c2c500a11ec68d38479022d1e1eafc87928e8b1ba428e471387c21b9c3ed8569074214743748f892bf255942d7918a830f1b9c8f1857d0ad24944937850b030e427236dc5d9256d0696014933b03491b5601480251a2d1a6e14d80511c751a5e989924f0c7d112e893844b0409190eb848b608beb0ba483a812e8bbf08f4057917a8413081419f820889ef1f642d887790c861a34aca8c46894f52ec33f85df1c3d11968cc879e885f128486543ab893a21e20ffc1b9235d067ea9384a682af07fc36a412f82ae282c0cf815714160eac54d8697025e10bc215840b126d10be448881702ae282c0be899f07562a6c06c8697025e091408443ab82ae282c0be899f1532126454c81571416145454f86fd085e04bc1d58aa30fc2055c50584a1123a14ec2328515153e05f44cf824511120424549821b253610249c0842a88cb2044407888f113a10ac21884090bc211fc34d843308c90eae0ab8a0b049e04bc0be899f085e1e1c27b8aa50bd612bc218919f21ee0de41c2837f111a223c54d8a9314fe2a5443a88f901ee42fc141929d2966) (ReplayFast.packedGroup 6 0x4b49b8431f951a0c760578aea85a709048d9928a8587269c321812e854b27dc4f9862f13b90a8603c807d0cbd0a766ca8ff91ffa3fbcb638eaa84b7096c1c3837f1495096e5dd8a6e846b16ac2d38ff88467333c42388f30e3e13543b38582845f1c7c7564229908e23cc4b441f1894a163c80241bb8a1a10020d8c31d1b4504960c981df02a1036e1fc808f0fd502060708c13190a020415081f11979020606d8cc3260604940408cbd0e3242f40d88cad01b6330c609827707ca1f143dc8229045e0f9c163839d068205f4657909516c617ac3714081836232b406d8cc312820d0465c8c4f01b6330c85e8229045e42540404125a17a06c465680db19860f94114822f024a1ccc1a08caf212a2aea092cc13197a171c64285a7217a31a40d88cad01b6330c1998cab0056232c42187e90be62104426812b0b7a09dc11a822926064bb439a8c21058e17246278043186625644dd8259227d036e64290bd18d200ac60985ad01b632f42e382a11196211c47981bb196e4cac65586ad024a1b5c26a8cbb2a9e4cbc6608cb9259e18b4659412581b632f485e8c69036232b409284d5197608cc0d78c21084e4d22119d0bd18d2049426a8cbb0e3206ec65b8c1301b632f40d88cad04ee0f9c1ce82c70ffa15cc65884211969049638c90bd18d2304c64280db197a0a8401588cb108204940dd8cb7265632ac8d8831f0256211c47985ad036232b41f388771a8e4c2c1e8818d279a0e720ddcc13190a036c65e82a1217a31a401588cb1092207c42088ad0d56134c61f91ad21ba1d8428f854703a615ac65d40db990a42f463485ad005606c46568c130bc207c48748e1d18422104423884d115a23cc06d8cab265632dc355812d09a630fc4b484b726161f2c49b85090501036e64290bd18d207c470e884711e6212440f8841115a04944268c13036232b48748c21008617842d6802b182204ac35691b1046632dc2698c3f04b646b498290dd12d24c2c3e581bb126e08ec64a80db02ed08ce60981b1195a43a46108043190a42f463481f11c3a21042d985ad00560f941f484df264a10146278cb9001248d49848cb3196230941fb8259193907c69938cf283630de41528cbd053a0b0c0f881b118d107c615290b7197906c61528cbd264e30841bc8c13046608a40a4819303620b4c3c5931b196e13340f842d387ce0a749be8c1304ee0f9411a83e901123c5c64e82d3147d0a7607082a5197a0ce46618379216e31a438c8c13190a0a742d68e1d1082211c09288f312d232dc9958d5519550ce61528cbd0e620a9465e8339007a336a19cc3790587304c13b90b705860de41198229264e06c425d42a586f2304c13b823307ca08a411785e1054a286465590bd1a660ce419b82c5195e42541de86e909764c0c0d84d33943232ac85e8c69265632dc66185a50e3e25a4484884b199e03846424a19a17a304c1ac831b06f231a450c930319864314266931b06a128666348c13054a17841bc8277046608a41f382cb184206c450c4cdf87422d8a040c12f010231a22e9c07900fa00720adc5d32879006e27f8cde8027006c009815b251d34a60388073132133a61d0817d144d02fe22d80be99470e8430580c48193532c06440bf85f618440479135249e02fa64fcc9f03c2077c7234c9fadc240ba64dc12d26e93256ac28915279d321e11f9350988f07840ee8e788bdb278c2f689ae810307746574037806e46f202ac0550101172e1fb85ca9877280474580231ab1263e4c78c3b25f634c261dc98f053630ec75480e11d02448415491750e7a3a6a4c7c5bf0b663a044c78ea89877263c0708e8088e74464019811508e6308c84d945f274601fa4c7c29b055a0a846988e97104300cc4c747fd9042162c99c47e58b0a118423185f50ffa1f9461d8c4320e241acb0783fe9877411c31690428ffb118423185f51a3a1f963f28c43278d1f9627490708b0b16140708e0a8b0b17d42098e6708ba39d42c28e6f0c5b583c27284050016003478c45858b0a332c73e45858b0a37c401584131cce117473a85ab04ca17d43148b8909a6147c0488d2911b221244238c47103e23cc86e862d1ad516162098e6708ba4d0c73a4413882630ea000c00104dd104e2fa8c431ca609943fe92691a4e01146658d1d08020ffc73e8e6f001600342c6858f2c1e11342638e7508ce13d4209815f1c39104e42088470fca23cc209858512511ff63fe84ed1cfa236462384df1cdd311e42388f30d5624a42748e748ffb099495f45f598721ff42fa4c3ba17a37c23fec5730ff9026e04d910098734cbc3fecc3908ae3fca001d30b00061ff261ccc3b1cbe118c82f8c390ae6414a61dcc3b217a3b1261dcc3b01c23d1261dd21900724bb483393a509be417c82c8767171215146b24c39891217d490c845d09d2417a5c4c5a90d56134c61388b5115a212c48196cf11b11c3e5b2817d07424aba2fac5f508c23bfa2fac5f51ccd136e240919684b70fec12d41ef8b5607ba217c24309b507fe2a081fe827b0f9409e43278e1e521a0fac25103e90a5e3ed8b8885231f8421741c7838e0c9a051c3a10145097e14b859504be162c8a98290869f0d3c1aa429f807a0a7a5f6c3792c3d057601e947a806b00d40ae4bdd8492496a5dac6e725852e263a89492970b1a8c0a086a096c71a8c0a1869c96a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ec9e580730bde2db4251929b081210b2041c48d01064c3469c4083891a005404180eb24324e6a041c0ef040605f41d084890946020c0b381f92c4e04e4319820904860df49438bb68413283ca1d8a6283f30de4141931b0be5059e0be8a5706fa16d45d74083840603bc041926900b5020e2518489074215cc2bd8fb702ce020c5678bd7016e486471140838742149443f950510ba07e43298659238e2b2c5e382cf010507e6292888311f61f546f389250d122f6431493990bc21e1a0b3cb79025e2d845b685450a9e1bac5bb8b7d0c520a5a09ccb4b06fa28d2077c0ef049203ac09c816726d64ddc89c85730492590c10483470be5059e09c824901d605f4141828502ce488c89c88e9056e32140fe8bdd1e760d420b3c0eb02ce48648da4167850609dc09c8249040603ac0be88e924ba0adc08a8167214a07e464e835082cf0924075823702fa0e84b0a816701460c543e08c210c99059e0be81670a26096a0b3ce01169628d449f851316f504e60778249040603ac0be83a10b6a09cc13b828502ce030c0e091b52d1608dc47482b702de0d3409c831b0d7e30dc4888b79169628d43ea837d1e360d6a139c24901d64dac90b91b5161644e2077c0eb038609cc14283db01de3662139c3db01d60c4416d95a10cde19cc3de81c304920f0464e90a500b609cc186420381d60f1c16e95a10f2a19cc3378ad1040603bc0e1827302ce17cc03b805a84072b4412480eb0622568433783c726d6485c10191b526865a2a16ec3c701d605f41d08283050a2adc1248da302ce002c00b82dd018607045da91b511d20adc60881392ce2163c1a7871110710d3e1e3958b12222d5c1e68b7c82cf09240b38d99069e497402d4da3956e0a141e380eb01de070c6ccc24902ce48841a98c9d00392ade1e38ad1156e1d4cae180a310712ade6ea83d3156d1e5607595a10622028c3ca45f381d656842f98310891b2cf46cc848d172e05f4521824307422e9c8e5888311f6220445f8633250e125ca538ba10f56194c07684a3090a144c20492dd174512361ea8bab07a62aac6cc848d078e0f245ca83972c0e1d4c05192a098671f1c3a88c329b332ea41d08ba70bd605f4521892f07422e9c24b8b969ad318ccb6c448da64e17840be8a4304860e845d394cb174219646cc8b97091a16240be8a43002a35a26ccc3a1174e4c9ca658ba10cb205f452182431756124459e86311b030f54a6c4d69870e0df45d48b930bf217fc3858c689ab334c4755912101cd35561d0932700b6182a2dac0eb0506504c1c585632b420c4494193270b6a0c3269cd2192c25330eb7c8cc31d4a133c7564d339c1e077c7b04cf39eaa077c7464cdb940626641af89fa999b06dc1d34a4b9b0a3ee42128fae8a17292c2854cc3adf2134426a8ff088e73ab438f8ea8810302042394ca38102328a660c081283932f6040955e865702041954a0b8102282a1b4c08106d1276604089d882af02040ab474581021d1265dc08128c130a60408c288f3302043cc44f7810213da3d8c0810f61229604088a48237020408d405b8102016a4aac08112a9175604085d4822f020408b40c5810203123afc0810ebd32e604092ca996f02046664cb581024cb2302c0810c0900d604080348e2302043884cb38102376a658c0812dc9130e04084c2995f0204b62434f81020d3a471c08111c532b6040964c995702049b34c9d810252125eec08117b932560409154990b0204ade4c69810243f2627c0811ed1187e040861e986f0204abd4c338102540a612c0812c213086040965c970702045c14c13810243aa608c0812bd9302604096948a0f0204283478181021e025ddc0812c892d76040965895cf02048dd470d81021c3220ec08108392b8e04092489543020484b405d81020172537c08121ad185e040861694970204ada477d81021df20d1c081034528fe040957e94330204ac749f7810250424d3c08128d525660408dac9283020477e4937810249020fcc08103f104fe040813e91eb02048c048a3810244ca396c0810e59218e040911a830702040c14641810219023e3c0810f8d08de040823690a70204431484381021f643a88efc8fd72ffc6018d13159d1fa6ac88c088f8b0c6c364814906a51ee65738aeb15c648bc576473b898e1af604094450d791cce59685eb165d1a1e32c90bb24aa228c47a88bf27de1a1a36fc24124351ade2b98ff48ce31adc94143278a261c2c28b87df04a23aec07684a307625c1496d94e90f7a19b4338937b0a4e1b7c1938d808deb090c92b42d985b223347998b5d025d18f6040863c8c8708ec9ed416d870e05b21d2c2cf074917ce1d08675245a0c3499382c48b93020439d456b8102091ca5f4523893a12444ed4509849e214a25dd47f299511fe48890751541104e237936487cf0f9c2fa8ff929c216e47ed885b02be116441b8ff287cf0f9c7f9862d28423fb21f3cf1107ce3fe4231847f08250f9e04094e1023638ea178c29b07ce014425d82f080ab00cc02a44bbacf60f9a173cc2505cd12c628d86f487ef0204a6f43e985364d321f3c0e11dd10bee17d913486a703841a9430fa5364a3418743e58c36532cad48c37253d0ad62a38747037208fc442887f106621ec48295c703d6476c29182b5025a18c425843d18be21fe21deca5d0a322f5a19cc6ab09a6) (ReplayFast.packedGroup 6 0xcbc1898971130e0d6cacc89848627331442d834d069e0dc4a5680e106f6325c34a831319910dee1bd8e1d05361ad465f437b86f61a5465f437b908e23cc420888b23d213342dc94a50c9a307c3b085830e324c04677809519510cbe4bb8c6301c21a5466491a11d0e1ad46249301099a1d8414d8719065d0dc61b8840718890dc62dc85710ada0384106806918fe31cc632869519921ad404785ad183e183c14d8c67088a0bac9a3889a869b101c6358cc510b60d3c1b891e9099a554c007800b001203842dc92fb295a15b441f837b07920d3464683bd19250f262b68c2b186a0ef622c8552869b15b42f18841115a309c1a6856d108222b4613888b2ada116426f8cfa86f7316c6248c150bc621044458425012a315c626861d183e0b9432787530e190dc62dc897712e20d6c41f898486b715b422c956d112e239c469835b00d21354ab5435b894a139c26684b312d90d3e2dc89d514ea4f5c8f484030012002c00794f70aee1584334870d18ed0d3626f8cea8677137c4b643138c3218f4980430d9096235a018c0310e010b760508744841318cc14e41c3ad1e43fa041c24702fa15a428c851502c2020c16e84890ae615ec18681c10626128490c926901c2332c20083ff234247a4add8ec70416002c2c6822d03860f1c227848701de194c661886b04110c4e0be82dd062614642bd954b09510c4e19d81af02c20b742b98247049a08140e1820b1d8e0c4c186844b02fa146428a857b038215a40a1850906820e546098f8b1986510c4e3859700e2362a19dc16105ba15cc1268247040a1464934916c86270b742b98161048e05f411682312bf60814614816105ba15ccafd8247045a081411889a702fa12a42bd851b114a459c284927f072a19ac0be8b632bfa0c4a0e0c9f7098611e4254866b03810c3616e85730a32091c17342dda80a14648d08519048e0b742af82e7838a56ea16ec0830a2a146416dc285056f216420042859a3a36ca0e0d4b727f213120bdc71f185e22ca041c519048e14540418bbb0b160ffa041c0830aea14542b4855f0386238c00493a48107145412381c102f608b423b808282f714540e084130af6058428c8569048e0a1411b850700ba05ec23a8cad0a6649fc4714285838215ec28a85690386071447185192709070628a8519048e3eb4add840107fe08b40e081c500121634227970481a7146c28c817d031a034c36283bc84b70914a87420996c22ddc5be913d16f1058e396955681df1e7417340eb8dce01f403c856a81a72f645eb84af13b9020e02e841a802b01644e780eb1486020c00a80ef06f2058c1be838317262bcc3858209174e1f5412d85e10bf217fc1428bab28b6218c32986891202034c4439516850b096c2f08209174e01644e78163167a09cea0d859a84b708245d387d501de03ac521837d1726058c02c89cf0482020cb178bab167a0f542cd863104b621fca6c86c90fe9096e04180ef01d6290c1be8b930e160de43ef873e84132cf404180eb148603bc1be8b9307062bcc300962f17561f3c3ee801516a2549c3a083790e164aec3648059139e0f542cd887f120a1dbc31a8b9683f305d4343416380b2058c4e741678ca61212077cb9701d6290c02c89cf010601bc24c851317462304413881301dd058e24c8b9681d7146c041c083175203ac5d58059139e2e8406c87d30ad22aac24992eb167903ae02c89cf01062e8406c849301d62e5a0acc24507a103beae08b3c81a72e54a6e83cd0ad22eaa041c083174e128433487e121560ffa041c059139e12745d487d1002a0eac2578a4306f20e141bf824f15e62e4c0bf851501065244b128aab02c6056407890bf01a60a2454d9477082a0c6c190833b066a32bc5ca83ef2be22eaa069c1b302c600540a48aab00b2273c32f81c929ba2e9499f8545172d020e5d48059139e0eac521849d095e0e14579837f172605fc00a807d00f2020c2b4856b172e2eac06980eba49a2cf2041c059139e127403187d11556479c59e4059810605f402c8a2104860e8458f87d501d60944077887f1106241447d816716460f540fc8209092e2c22104c631255635f4a3987a90fbe54ec3b942038cb256220fcc3a1163e12242518d7d0cb22c4a0b3c17d1442090c1d08b1f0faa15a45848a87262a0f4c58e92870d86128c58940efa532429c5918569150d016607583a1010605f402c8a43174e090c1c18051295e532c4418ba111f64f2a02cc251074205f4077837906f6428c1c1870b0fbe29b40b38203110a220c43d88fb03f219d48a284a30a26549c219929b0afe14ac05580590a76294c6b9875f06e1080e94c90a714e215a4507416782fa0e841c18a6d0bde1f5485187df042608441f5823f141e15a45388b6514ae125ca7188f7120a440c5358f3d0946144c53191d914d103be0be80ef02ce080c121823f03f2283c4808569110e1ddc5384203a95e220c47d93cb0bde35a45e341f9a796298a0b3c3a102fa29b412181f9110220940b3887117f9059e1d0817d14da090c0fc888110aa209403986f503362ee40b785130e2a51cc30582b104ee4f0cad99631071a059a0fcc3ed25320f4c6018569159d059e5e283c91b5504e6121817510e2208c41288bb110213f43d083f481df128c128848081d70e84041817d167a2de45728a350faa10bc4408883111e)) (q (ReplayFast.packedGroup 6 0x1f2c0c99360818f332cacc88990012466499393ad018e457c22582bb1fc6108c7e7444ba33246849d695991996226400580c7028253fc7cf83a10dce2b742fe85f708961f84a458c4f0a6211544f0444ba16e46648d095991996226400580c7028253fc7cf86e715ba03842fe86010bee17843f092e50afe522c3508c4f04461154225946304723bd482683c7093d12963b489cc893f127c9bf849305222dca24fc49305222d22246c9370b3d11e61d08096889705047f380e11e1617f42fb829b0dce19e48cc820d234238ac75184cd19c6340c2c3860f0c22184c420859f1faa3e4445680910a3e12fc8d68fe0818f05041484097805a025a04ac095018d11262b4812e888b45a414a443fa4f6559a21ec70910c510b63bc878309ee181220acf0d1f823fbc7f58fd7004a104e17b90c6880b0b1416680532cd901a6034923687d701a4a4743d180d2237a1e4c0690ff508860348220877b01a4405437b80d223921b8c06911c10d6e03488dc869b1e143bd87c68677028485f4247858a315416640eb848e0814763822d01d645b2189c7d711390c367858fa71d4654746a88db885f70504aa2421f98fa16bcaa089490c79085630d86e70c8a08543349173089251b4a3c943f0016101210ac6450c361b9c61292e7170a2b9c35142018b8a3daa0dfc73f2bf21c2ca94413b83be3a92065c899001212848af40a7a0c6415c6508ec2813727340378a3c8037138400d4099832604b4268930a812f032c04ac097013232f2040c55f038a092c10240699996029c628809500d246641898cc5265e486407084df010206fc09d8cff1a0233ec04d84128277331425988b51096080409d88cf1a0908061898c990bc6342a09dccc500d204ec04d8c97191a10946218c88837f0204034932f217a46641898cc5190231fc63d809b084a31cc6218c6e810301a490c84df265e42f41898cc50ada020460c8c8118f231ec08a84b30ece026c457820118e50206034921901c24cbc0df81150102486426f80e1265e0c4c662856d1922326464984b30ece026c4578c8d0403234461181d30aa9020603481152432137c9978313198a0804680808119f50806015856d077a326c0e9818d24790206034921909be466c2c68cc5013604ec0408cea827715b409d41bf862633142b6933d187a307461a813b9712366a04dc457087901a6053897700d20256266921880d304ec0538977062625d46628039037e25b425988af115a2254481921909e601a48718729013608044bf80951e3a25c20dfc13b014e25dc01c84e5080104ee4c2831312ea33140538977007204ec03484010ada466c2df8979037e2e2419d41bf9b360cea09dc4ef1a3a087c4b640a7837e33141898975042a25b41868985014e01a4273813b12f216fc25240a789aa0d344b8876708c6357c46988ed103625fc053862711aa241c0ef80270b5224a43f9858713060bec69b87288277118c17c813b00d213540f8c1df243a09f209dc21512da139c09d81f112d504ee10a896d0ece42dc09d8987084a27f2186c1bf198a0c4c4ba830d12f208544b6862d085a25c2186c1bf198a0c4c4ba821529b625b210ac2152842261210ac4631b3506fe0df843f07920dec66280e1042a087c1868c6518f60fac1b8430d998a0dec1e4843f01c206fc10a821f061a0d6c26f841486b70f241bd8313198a15bc3b3846306e2235c469884b11da09f440d844519050c366468ced18e60dc4186827c843f139ca8342158a7618b427291a107fe49a42008cef0b1e30ac00684c7084a13fc1ad41bf887e0f241bd8cc5037e33ac25988b5115e212c468837119da4d0c0708c7304fa32320dfc3c906f6331462181bf043e143410a421fa34249a468e8cff07a230c210ac313052e0f241bd8cc50ae215bc10a8bc917e618d45b7421581c2310c054856f093e1284251844b042a277c4ff862f13f508563d78215043e1e942b7847917c62f4c5ef87670ab6494c67d8c9310a2340a23cc0b115aa18bc569444b8abe426c1259558837f15c42b6856f089606fc5f784a1180a18cc5bf444b812211d4652844b103623bc1b844758a1a3472225c57319f51116048829717b612f45f1443f879233141bd845b0ae2179c44b88d32ae6239c259857319f610b43c58c92885b15c420dc5e72aee226a1e4c3c9099a0dec98d8573082b15c464990ed1082222c2f38ced188646849348cdd1a0a109461a441399d6310c1e8c42519b10f262668cc509aa0dec66287670b5215c41e8931b217a31bc6328c43079104ee231856d0276074c2ab83eb861a43b21e8d0bd234249a463f842518310f2663982f921710dee1898cc506f613341e48d0709aa42f464043c9862620dc8d093a51c3634742c78d0b001a30f468084c709fe1094672437b86260f246728c4319e20dec0478313198a15c42b68459069a10fc6408897007613bc47384050966163cabc43c986260f246858cc507d6341c85e8c81004e077c1de8d0109be49a41e843eb9c360f462128c3c869b023c2b8856d06990f2618990b70b66320441b80271a0e077c1e4434d88b255a41a643c9862642dc6408cc5275a34041decdc109650dee2b98d0686e3118cab9435b99a618b466e434f85f2305a1a6c56d08b255aa197c6950b5e332463e942b0c321902189c34f10b633142dc834d06e2) (ReplayFast.packedGroup 6 0x268a03cc2df0385012603c8a0d0a32012403c8a0d00fa1002024c1670fa601241d28ac10dfa01e4506817d134609141fa8881121e1c9c45f8179084a4804182417982ce01e450682a1000601243e9817d134609141fa8881117e05e4182cab10722060628c84b882f30e94560817924024ebc0c084090956146414242a18092059c3e98079141a05f44d1824507ea220448783a515823434562407982ce0e941af8ac080930de41d28167129e1f4c1bf8387070a2ac45068a8302fa05fc4d1824f085e2b144148aa9009247fc19087bb22e209dc14480ab00f2448c43e9517078e0efc1e08cbb05425a5c9214079864205f44d180d723460c1455e82cf18ee4e5c62e859c809305f44d1842f158a20a455480d7048a059c3e98ab507760fcc43e912310ea012413b830505a204ba024c7e1049e05fc1d2894f00920dbc64787bb0f820c6c8868ac30a3232b425c807d00f214e40e4833b003912e6a839242885f05f44d183a51582059c9178abd106a12742f5824501ae217c1e28277078e560c1dd43a582ce1f4c1d28ab10e2a062428a8a0d04860e1c1fa888110fa209442a8875085e0e843f089a300de21e49458493042e2af433487c70e8212e454185f1056209dc9fa95b306362ad41dd83a6897310bc3f083a11346059c28a8a0d10f2124c55e866909122e12217c1670a2a28341c387d304860fd41d28ab1158a17ac1d595871346122456682510976059c56285eb141a0e1c1d28ab10e2a062438c8a830c1601cc4a582772c6256cc02883bb1b55108e305807309710e961d2851514190e960b38381074a2b1437f85eb2cb62454443940c874b059c3e983a12a7a268a1c9d2112161059e56381670a2e46841d089a30a362834120806f0a262b040ba82832a662af2193d4fd0c790a0e249891883030e844d184890942246455e4167958e2b140b387d50a3628342178881104a0e0c121887109c9059e563851b141a2b1412187d515060e940c08379072650345588881110605cc41288bf11f6144c56082632402480c0cd840908462af434484a301da059a0c0c4e509ce0c6c562851b141a1f7c4a784f5030217841318ab10e16571439f827705062aa40c38327157a2b348d194fb2b95098e0ba824306fa1c0ca068881104a22fcaec819a8303139c18d851b141a2b14121818115620df4a0684f71102162443786530cb64b444018aa88303146c506817509ea09443ea87df129e49dcae2823103020a0c14580ab1552542455e84a3090a51f428b857f0cda149c13185ff0e621b1a273cac50faa146c506894f09e6139c1be8ab10b6a1c2c2898aa9158205d428385e10bf217fc63483272a122af2283c51b141a2b14273837d1562144c56085b5155213cc4a7962f064e2af4566896500c659a2273cac50a362834121940d110222144418825114e23ec2738ab10a262b040ba819b00c613dc28385e1282a2d4c55495cb1579141e2c48d150ca6574c55444f78a3628345628243281a220441281750336018c5a98acc89cf146c50684e7281913ce28d8a0d06f20e4ca068ab109cf2204437927d09c90e965638a83158a268c28d8a0d00de127412187d52a7a2ac41c984e715920e94554865b111257a44098277110657148e5832107750e961c982832b8a0c6c1908ab507760064a8a887d157a21d41d2965689cf1c2c1c9894f28b658bc1dd85e10bf217fca8a90f710c62af433a8aa889cb144c56044e18c6258d2268c7cd11f224845fd44b980a2364a000c5ad0d5611f42908903121222b442580010971131637684c31f8645e212fc25f05e1130e2d994c0897f1e04189437b910e0dea25ed5270b9259b416444b38a2e4862252cebf22be1a7224fc5ab1c3a1d9c31b43e18ece0f82246c8470b0e1fba225c493178d09ae81290272046019479541b586a20f6c50c4065805601920a0c6fb10024cca06aceab01973fbc0118074818f38346f98e7f2126019473840758a76330c7558ffd00ca3c4a001c003018e1a4434c91a1099a466485b932701c2424c66585fd028217dc14d80cb1d5a3e1c74086790b5a09ac42288eb01aa01d475540d58b5a09ac42388f30dce19e46f9876707c221dc307848d1bc9032e0018141199646842669199216e4c9c0709093275a0a6c33c80cb1e2a38d40ef8d5123da3fc2065c29b01963c346fd81df1e261d9c2d488b08197387442288eb00ca38b47f782f900eb1d9c231858080cb3874424881f108222b461f8c270a8e4372001d1a1099a466485b932701c2424c6659599275a22640a0829b0bc22a5c15d80031fee3a9c7878feb0b5a38741fd812d0d5623f461f8d4725fe2104120819300ca063c3e588ad04ce12dc0da80d5280e243c1e44003a342143428c80c702820a4407093ad2b32332c44c84cd0196466499382bb152e1a6424483a10dce2b7400590b7212617f430085f70536178422580031d5a3a3c76e8eb71bde340c252804508b6212476187ff189e01d437b89531395000e0a0829101c22a5c99390930536000c83c8e7920fe3d84825845b07f604b42d59369008a418c420813704b23e8a001c14101c21b9c56e9327212618047878a9705360e842d680030326127c83e900f094a2a8a24fce1d108e23cc424881f108222b42d6812d0d5630fc25b90dd060225a2225c9e513ce276c4c889df1d4e))) (q (q (ReplayFast.packedGroup 6 0x103c21784bb011e18442628f5b19e61d9c7d684670882225c4698558898b07bc1568d8e897703847038e731bda348c3b38233055a178c71e9355108e39144798877065a38e221dc4e909be030421d846588ca115c2318e5b1886398a232ce6d20d2116c6219056887718a466580e10812103c3f285a309de424c27484cd01820fec25d850d015635b421d845b08ca095468188411092212c40f84c50b8e13746218dc720e63b3486e8043025a329a26ec25507f63b0c6de9063116e1aac315883a898b3dfc6218f7a88770fec8498e651a4a37bc73c8e091c2a310c2f1812d04aa2e24021843b1cb912ee20487e508ae118c23784bb00be380c6218e0480bf017c03244bb9cd6310c730446f9bd6310c6f4405f80960ab402f8d2108de347a232cf4d18863d0a115d39f0a22114a0e1c249251d047602d82c88183070c06084890a1a3eb411580ed023a114e97d858b266d08ae060850d0156103c28c80e1273e0b1c06084e90a324e7c314840f08ca145c0e1845309de13340708ccb0c5256fc25d845d1f4a08aa25dc4892a8e38bc7f984610bd9070e22980c109d213bc31480e1199600e48cd858b2716070c2868fad266e3934a6580f5268a074c6428f0f1fee3a9c54e8d6488cb11947d644b98f6e120a247c50d0a32145c5ef8a5d06be2f92232c7e12bb5070e8cd85a108a6030420784ef099a038466581c304573c447548ffb00ca04b43b386ab1ad60bc448180ab115a569a0e1c45d2336162c01c84530182103c27484ef099a18a4665867f091e12e40e18be70ad2109c6bc84651b2e34c4032829b05e23b8411544b9a336162c0608ccb0ece109c2328d96891f466c2c580c101c2109c2328d4c838712241d081c313ce124c86d8bd088a7030420784df08a6123c7f684271b1d123e8cd858b08cb143499b44538182137c71680e10182137c78680c109be13a47f5802905f2102466580e10182133426f84ef09d2103c21784270cfe11847f88df7100a0a6c47880551096236469f442f9eae1f947378ed720f6420c0f8c2f903e1103e2d985d11132027c004850f260d0306200800907fe162c20f84ff01c2541c93492192126468468e8ccb081e114c21780c088a73fb415696ae885f038468e91a124d2100400483ff0b16107c27f840f0a0a43cc00585a12a0e48648498fed08ce109c69182f908a636ec23d8cb2881f356c2138f568183103c7378ed720f6373c84182f901fe0302207c4270cfe348c6e68dd305f211846fb44059ba235146ef80651bad0ee6afb9176813f18240018602807b16cc01e8c6d28ea46642d980030d2645fc0689175107e42dc4a0823906a60ee404f403da332226401e803b2b3211fa1e0c57308fd0efeb568abf14ca123c4cc43bb8b52160c36b87670d5641a21c8c391092229ec607835f18150e465338bf906be2fca16dc2db050a4e941ff960f0a5200342c784dc868728ac9668a2684d32934527870314ed042606b8109235649120d2c5ab05f2069200bc01726063ef200bce1b0d920d0ca708fbd1d3603849348e0109be3ed400b818d11fa3c0a03fd01500ca3c9200bc033264e0384407805300fe0464028926909be4bec2c8858d0b42162c266834329c23ef442784a304d2005c226969a84d3203c029928f00fe1a6c70090a501123a6c097887304aa00ac1348841115a39541fd8065025a1aac80387e3081e12da1a1c1152cf6466412689d6864b0a6c41082f086170f74b02428f810604ba118c343052508ae954919b0b160a520c2cffd0e3e3fe202bc057072206141bc83a101c20b14166828927390616115837900ae0e44070818484570de402b839125c254043f092e5037f03842024185a9c20b3202bc37907221b9c02b964106f2015c1c8856901a216e43ee90bd2b9233f4376861d08060d4400681be80af01441bc839107421b9c485899b00ae4f0c0c285b910d203441158ec90c3a147485e919b27d64bcc7758ccb09be100c7ce80b31c5a5b1cb57422b86f2242c02b8185278608ac112851d09d2556a0c2c90b06f2015c1c892e12a020dd4a1a82312192014443480d104e254cc5f694512291015e4858391051e03441859501286a21a43f0869d088a45340c2805707750c2e2b4828f2b92554c2c9940a851f03443358391051e0c541168227061654c42b9955a86170e44138428f872219ac138837912160c2c147832521ca14740b486e506a10c9619294c687773bd4642908e874b0e141c38a2a87230e441bc84c48723000c1bc890b0b66000c37390b72aae45d476493c30456119428e433b94b6527452c43058ec219e43268a310c6201241828991019a24ca182ca310c6201241ec8305146218c4024823f07b20cec91287a9293617848fb848904f6296c3e78f3710fe24149788a51039e1dd436487410ec219e432682511fea156c52b86cf14be1f7c1cb851318123dcc6bb820314a90cee3188f37110623ec440890f0a76153452b851714be0cec24485eb25550cee128857f0f6e17ac4a894a11492196cae98a40860b0e8452e80491462287419d823f09c2153452b83050a2e1eac52f8eeb2bbd0cee3d48305943a0e8452e8049047e17bca4d4283863633320bcc175048201bc141416780060b7cb299471126101e6001807880fb000c34f40498542059c0248a83074a2b0437e83a102b2) (ReplayFast.packedGroup 6 0x100ca70806719965aba002c0bb217a019c00080e11996029c0218e71210a3d6476c84d5210200146e8805505363874424881f100e02fc934822b01f6259a05fc45f08b241b4621905a800b03847ac82ad000902ee20791a0800b03847ac85ad1ce200a476c84d503be38746a38849000a04ac40f88072006049480880bb20da310c82d845900920cb410540bb81fe117c05d4043814e019c00080e11996347426684ef081e11d405584531ae2424c06380bf1ec63a4c6b08f671de21aac12b804301823d1c6218f50818304b41fd808f0fda353a05fcd1d09de038426680011996029c23a845300ce103c0558d7101aa1012053c067000203846658e771ebe422c83e8d1d0d561334277840f1dba421c09680a709ea12dc45a884b0bc6333c70e8dd707d24052053c12d07f603847af802904aa02ac2298f831ada375c0218e1d108222b412c87e3184e3e84047851f01224182033c4ff09be0d12000c00124d214342294047a63e5552000c0c11996000490c83ff080234742c58009083e13fc0338e2d01c2541c90c8d1d008e43cc233841b01173f5c6218fe080cf332c07080c10002486468e91a121e6119c1ff858b0802002420f84ff00ce002c2c685a12a0e18a40458e071e96310c7a0857308b61a946798f5500921d9c85c8bdb1df60f7c172408b99960384060800124323474879846707fe162c2008009083e13fc282800b2a0e022c731841b20a211ec6598e6308ca24340f890688117332c07080c10002486468e91a121e6119c1ff858b0802002420f84ff00ce541c621857308ca022c17c841b20b236ec7609057069e1354942408b88ca39bc29689470975019e7ad908320de39cc6e9834f18862104620905c808f381c7ad8e8d1e963cb462180bf1e8100060708ccb00023c5407084e900023c3c26f80470002017c8cd858b271616342d084ef018203840338c4328ce44640498c852996308a033c0010182038478580470072466c2c5808b1f5a11dc033408b89be011c000805f2336168427784cd01c23eb4233808b1aae3a24aba8f28812730ec7458d2d1e55017e0708f0c8003011c8cd858b0072103c27484ef09be13340608ccb00be3eb423b800100cf4e1c033408b88ae0dc2033d38b0afa08da000cccb09de019c000835280cf332c27780e106a9000666580c1099a137c27784e9081e011c8cd805f1886168407080670126022c0538e9d05ee11f400089091a76212c88240a7805634b4032829b2256354a045cc4323361684756812d0116419c6e19021055a5a92045c08b1f91024e1fd8379063609542668409014e3ab46ec9063211240c4096802b0c220ab417b930b1a8e09bc0c8818f03ae210442680dd0d5e01041e4886f06ba392c7c2850d01550106020809304cd037645683fb107a12dc2e384f501563e12053c3fb04aa1aac0538e9d1b52407cb43902f025a178c30888b71082211c41e87650ec622b447985c10b8612dc1e888bf26164b7c4b440a785ee249c484884b220a23646a040678c521334033907f1b9a40a43b4841480cf019c756905d205a022e01582f719a1019e3b380671b7634fc6d3802b0825019e3b3802500ce4164209902a80cf178c42288eb055a00943b3826d108e23cc36c85830b0e019c758901d08ae17ac24f406785ee17ac31c405f81c2017c765906f1b8a41a483587670bc60ab41198849108e2114804881f11e623ac49483bb10ee161c37c86a90e3a3ffc196826b05ee078431c81510cf60deca06405f9402466c2c685a10152102402f80671d5a41dc6e5812d055a452c806826d1a8e21040f088ad204e0cb43598d4f235a415428f911280cf102407080a92336168402f8a010ece019c69e81a71d9d019eb76806480bf28048388dc720e63b34156826d116e1aac0968d471082211c3b4930b047622b44798c27096e25a40dc92df105e07aa023c40f09d213bc26f84cd018218a40708ccb0812424c21d842f07f6017c03390711e9a371c8398e651d9a168c1a782ad04aa0be445b86ab025a21046a388fd1efa1d943b188ad03aa07640c7871b096e13f427a88c5117e02ac1de83d11efe03f4045804701ba0c0c072406780ce399c7028d211cd637ac156806480cf3fa4785876729623a8a02fc42f087603842779093081e13a426f84cd0182332c6218fad08ce029c02f846f1d5a04b40ef80492daa3f7c047852102821bec4c082f91002036c6b18067017511be266876706e23c24a588ea080bf038402f8e0306e2383a02fc0e11c6a0dc472f805f08dd0dc63b3852110da225c4698550814f0fec84986290812029c51b8d251cea37bc73c96ab1c1239742f188b7025a1aac12a86111082212c3b28763261620ec456818f0b82170c25b84fd11860dc2053c3fb0c52029cb2a8f5d1d1e35747b08f43025a1aac308808f0bce225c47384b709ea02ac776844184ae49ca053c0a71bb2418c84485e711260d3a053d0ed0d560be420488411092222c456881f0bce029c82f8dbd1d8622dc47e91ad21ba4fc48ee88c925bd10be27484ef09be03040708ccb085e39b476a907f20d23d5413e8c431f5a210482b8467188110be2048ccb01c2133426f84ef09d2103c217843b018212ec22081f118863d046dd8ec105f24a141a741f19d963d2c0f8906e8883332c26684df09de10ec20480e109d2)) (q (ReplayFast.packedGroup 6 0xffc201800b065e032428b919901c2027c2e78d552a9a0a5c3ed87c72afa4a2477a85930ea619c419685650a324bec305839d135a31dc96493f52d5e089465c40cb9d563a847408de30b5642e2064c32f018f16cc9c683fe818b03842d992fb2a15030606084ed2341030671a91a1053642dc26f84e91bc638b4717806501c237ea05fd34d1c4e4c9c71880e11bf600ccaa98e3305360ae470893031c6a386c71780bf1c421ab40608a931bc5030660d8e1c817f38cc3b38dfb0662378c70e8841108e2134479828106ae135405f85eb0b0502fe6fd8e1d108e23cc0158e3309aa24a403285871c5a0f841d69328817711842c240a780f249a48d080011996100414283ff23d2062c006858f1b6e131c264869f0a260a5c05380bb0d9e02fc24c8497140502feaf9849d17c902ee152849d09322f5a053c09d2be612745f3409d8932125c502407989da13a404583a1014e143428c8517245602ec03c809d0932122cb8189ec813b0c642498bcf1792027458340bb81760c642498f6c8177126424589ed13d2264c4f783011349029e04584e9000231da04ec6fd02b1024e22282f0811f38fc71e8e4300ca37f2045c4e90002143428c8517011e022ca7481350f6e35dc56680a7091e0e442488a55179e0c045e4408b8002022c27495eb0a2e146428680e100be0c3c4ea8ef50126123c24e89c28127126424b8cda811727ac045408f89d213bc02f80010ad21e7ca4495eb0c9a3c9c22a808b8a46123a02fc05f011e045493480010072386c26f919b0b1a1644049808b28fa4a5c549967b0b760a6c03b9689013a04d428684b307422b340be80a9014e123c1c884911a262f2a053c49709162fc45fa8a6506022fda04ecfe3099a025e7f08fe91e160194751408b89d6444c2dd8115011601dc0e4409380be11e402f919b0b2259ec5498039252e023c2dd8113021a030c8528c9d06a2017c697808f021a044c8cd85910b76497470d8a93040e000408a926909be022c4af858d2226030c8528c9d007201dc0c1829b03a61334b3d94e1252e466425994e90f6e0f6c18b9311061a58dc0498b5f1dee1084a61409388ba11447ee408f812e017e42d8093011e15a402f919901c238ec166800101ce1cdc7fc4093811e020c02f91990002015c525408f819a001642d808f00be46640708e3b00724a5c50584b329960e8485e919b24324cbc2c684cd09be44640028e3b141605f41d08a791dd60a7431792b91871001607380052021023e01c929710b61f6c02f919901c238ec50584b3299605f41d090bd24324cbc26f850d2afa1e4c616808f14f23bac1048868811f0e84aeb87b8811714d429987bd013a35dc883405f80724a5c02f805b02fa12cc0459439073a09440918039265e466ca74858b0b221ed426d83768117017c01c9297233242f4aa980c480ff030c8598c8480bf00e49d280cd00fe48648cc805f01c20b1c0fd81f31542020c0fe86e70072137c2868cb5292a5bcc1b08c85028e03c4537407f819a092c02f86e700724a5c8cc80e1217a466c16390b52bf6163c952832b06a5017e01c90bd265e017c06690b504960fda02fd2190a2e1464286919b0b16137c42d932f217a038401c929723320004066856900be484c9c482f100fe1f9c8a4836680ff0bc40a28d5901ce533c0658e8280cf17d4843405f83f60fda020d045210210946e840059d5e01fc80c40018002466c2c592190a1a3eb420f800509464c3a002cfad0002466c2c592190a1a107c07a801108a64e2c2c6932f007242f40648c85049629cc2bf91130971000605d8067000200142748e1b1a3a47a48408dd10ae6109c8364005800a16e420180090082017c3c4877f0baa10742828c250cd250aa02fc0050b72100c00491e910ce4692021c61d18a60b7c3254041808600142dc84030016038485e94e1212647a426680bb00ce0004665804100be022c04785ad08fa1dac6968909187e212c66a8d0f055a37c2047cead188e04b40aa881d108e023c049810b1916147ca7b9512812734ac1568e7c811f4bbc46582f51cf9022e66580e1217a02ec00294e100860004033804100be47a42668e9d025a022c72490331b5e077c2d382ad1a8d022e26680bb01c2019414d8d532a7242a202fc20b0116017c6ff8e8500921164b428c431e51022e7568d331c1e012422f84591ea6310c7a4405fa126017c7488de10b4a078c024845f08b2024c6218e8880bf34b40f085a50092382c22f84591e9e310c7a2404184160fec2dc84030016038484991e9099a0aec0208e091e5e3a3c7b08f5d18ea077409686ab0b4a206402488ad184e12dc28f84f529ee02ac7a18eed011e10e42204041a12610240208e9d2d0e40c4817812d1c3a30fc35585ad1082211c98588ad11e6309c25b89690e8e4b7c38e914f117901060208ead211239e409691508083424c20485ad00be04b4020863b103a39d442385e280bf082c8498def1db60bd4156812f07ae30fa020c6ab07f604b486e8c750252054c64f81db2d56063c2f188b710820f6445692ff184e12dc28f92df29ee231472e80410779010e0338feb0086019c716404380ce010c22f84590115010e05d80671fda010c03390bd00be04ec024405f80be00148f484cd217a019c0e98ea50ad2178cae788491f260bac7c6405f80ce017a021c0050b72) (q (ReplayFast.packedGroup 6 0x429c43e88751102243c1e987db03c207c40f9892b0a26297c4a88a490e2a1f1c3c087410ea60d4c1418a5083e728c40448a5d0ad20124853888311f612242518a550cb252cc2898a5e83e340ec518808914ba15a402490a7110623ec44288a7110222fc52c81f10912128c52a93cb2406102c50e8a490b6a5ada0f8ca591462022452e85690092429c442887b110222fc3ed8a570d86147452d833b03fe29243a0952683c315a40248a3101122974853888311f62204487823f0dd2297c37886c90faa17ac40492d70e422544a168a59143a1eac5248379132e1a9ca59868327ee5674acd80c5094e4c4417641db8a1a2962080c49d095d022608080892a662952044c1db14be1f4c3f0810107422644122846701b2010c03c837926a2221443e88a72246124c070948104b6018c0548a31231e0224b5b82cf0d61076e1d081e10942295424481db00820e5c4c880d9143a032467b91c9101a1e8c44f846d0816078e2898a5883c304040ebc1d70d3d076e1bc80408203130c0018eeb03c20e844c8824514be4d4444288151102215450e85e10192076c1598a4101ae04041d08991048a297c0018eeb26a2287406b887d224617843fc87ab060e0bac51841e1874226441228a5f26a2221440a8881121e21540018a1d0bc21f840648cf70562295413b866909423b8c02487f912761bdc37e8a490f8e442452c93f50ea2294418d83ef14c1076e44288151102215450e83a11322032467b82b114aa09dc25087c8836b0f4c05782fc823709dcac18a5081132644520923f14a901e603c80970042005a03cc48900f2468403ac075002e029c04b4075802e001400b8029812e01e49344017a17a03840208001002e00a403a82cd1496490c57b4075802e5014014cccb00020384020818b059a046c0648a4b1b261c7c6cb40178002038402083a102fa1a6c00b82cd1f4a28745258e9f0326364a00bc0e102fa1a6c07d8043199656fc02f825d006649a470d801700a2044408c84df00ee4a3c0248f75005252a423981df1dcd00a61a88c9d003a02240148e2d1c6a04946f14029805237d47f780751fe9046e1668e3b161d045e01091a100f2025a020cccb0002145c2899269234257e4020857305b5010628b8513080200341ff858f098e468466587df0e7e1c2cafc8f731a3a49a402f80e1217a0004021811b0082045c29b8355075e06d429a828682373cd47ab84251ab5045e17c80cb9c9e39bc2128d228087075ca70802101c216e41ff84031996010c26f805f2d5e0e8428c80c902360642021c1d7199616e41ff80e1106e101c02f802129c2010c8fe8a0b2c86012428b8fa501963fca021c40703ae16e441b805f03b6100c1ff84df29c2332cb57800901c20084254857b0a32143406482cd058e010c8d381e129ea192430c811683c312a42dc840300121dfc3d8929083bb03840c841dba0ea082c1504005800a047a0ebc0970b7201e41ff41d58ad2015c32641c987e6472c06041a78c421894396419180060b32087c9cd147a2e3c0878b90831f091c35c418b94fe4e720c1c111023216dc64e94e7152a0db4608416b8cd6199c3348d6f28d905662918bcd0926278a0aac5690091054e07095d482a342f400b41478bd6019a0a2c50d165505069dc838d0e2d04ee244807880a71464042939d00a659ec162412980be386c07094e1217a11fa092c2291c39027e2d8809e82270b3400187310b62542a04bc001012e4eb408940979fca025c33b4123adda09d4091968c8227044c09284ed1fd1049608980971b1a04a40708f0b122e3ecc2778ea3024a3872094c0e11e1616b404b8d8d004a211c4798849103e21044568fe10d56044c26684ef09d23a8c66b8fe2824b0a6cb76827502471cf4b314113812e36348d08fe5084a00047e54097806622ac01993c102260fa45498ea3035e014415e8f0b26063fa470e884711e6212440f8841115a0b047f285a700563f8404b833909d23f8a089d32726063fa4b3d8f0b0b5a2a4c7518fb300663f94667871f108e23cc4b493c11fc1043613b810b858a59ec16540ff816202cc09740fd8b5e027a07ac56523d103c6346832681cb1be43a186cb0f960d6c8b140dd97fe06e49ae40d5848a036492591fa81973e9430591c4819334a4a7c40c58b26163404f4021a33216cc10692fb080603841ff800b065e00841d080030d221a646658837275a031423f96af25123bd428c89ac818b18f44a0809e804316cc1ff8517004103063e987cf181d008606285b3233208341ff840300161cf4064832f0042027c2c9860b0b9a5534ab08ccb1aaa12a406a80cb078e1334070848905c63bd4a9a838b018205ac0978b3f016221e451840d5813e164c040879f089e08b454f40cb8e7a332c01e40c9865e03842d9820d23320324278834108fd032639e803d0b661cf404f86991282100c196800307421744aa6832f003e002c07092fb041a46649448ef52cc226b46a68d951a62345c6cb8d671b12360c6ba8d511a3500862d98403001e002401085d129da4c1c21e809e8043332c2d983ff0a2e027c2ca80c90b660ffc201800b065e145c04f85cf1aaa0a5c3ed87c7001a55f42b28593089e15a43b080e123324a2477a812f01aa000c25484670a1a132c14d832f0b660ffc26680e125f608348cc80c10196077c01040d58b66) (ReplayFast.packedGroup 6 0x3a6c61f8e5484cf332c14b41c984b6095c12d851904ce262c24c850d0a32145c01a87d30392287c06c92eb1429072625081c884cf143428b803504ce0d7c4da42678932097e28b88790069096e58e89b70a32289403785170a1a00d4592825b2cf109761d585170069096e1e98ae884b323341a08296826b04d4543853d1516095e66591e9052d04d628c8a090a2e00d412b83a1026a14341c38a8d15ae128c54487d126c22a1212bc035133a126428c8879141108de2868a88845b110c8ee422b8536097a083c8c3102a13ec10d8211020d08a606289f0844b01045ec4215824e40f40c6930a841f083c02e42139996016a107cb6713862ce45a68b68814f122405341a588b60692032c4cf00c9004e0068012841b095c2e5420b8706252a060c7d5018105b6121816c8413099477a420780a20d9a01cc0390a6d080e56c8b3e83ff1b9c8c5419f833e1f1a0fec2f30d2d07ee01982ba83e70bec57341f180424f220f4c7d70f0d078630f847083b70c841b741d596ba53241b4872b18490736a548e2283931f646bf87510cd249d40e484470dce1b8437788431a6907263ec8793042a1e5a06acc7116d1030e2c28e7a8167134c64d403581aa02cc59987d5006a15a4547823f01860fcc4428833161e076c0e48b210a76157497a8b2f1376571c0be814d145107260618035039a076c8f493310f35030e01a8569151e0f4c5764035966e00d41ea8aec806b02cc0e480831452090c59b80d5166600d40ea81e2806b02cc0e480831452090c59987d507e6220c47d887f120a2cdc0e680d512ae2c3c3178549220653643428b21165e194c32c81b51e6629cc58b89bb018600d43ac41cd8166035459983c7039a2c840f08b370392020c5148243161e18bc2a481e3a22e53620f0c3c701aa02cc5998569151e47344428833161e152c97a89bb02fa28a40f680b715d907361e381cd161e076e0598b330ad22a3c8e68885102a146451480d503c2076c09a41e193765994b6941db81662ccc2b48a8f239a221445388330a32526406a84a30a1a2c5c59486592176102c101821908d2115c8dc41cd878e03540598b330faa2cdc0e480831452090c1f9888311f60734587862f29b21a1432c81b5162e128c4dd41cd878e02cc0e4856704962cdc2bf850d0f662ca45878083145205d40598b330faa090c1f9887f120a220445f80d50c5e440ca6c8b2f0f56519485740d58166078459940b381aa2a3c2b48b37010628a458783a113760914576863501660f5494c92a7110a2cbc40a8ee30912599408240d595da2c3c0ed8b210a960e840e68b371376126406a8b170942025a06ac0af07a6487c06a8831165e10cc581855d23a1076e1d081d3019a26ec057851914520214b328d16839b0e844dd8b0f048a4a6444280af07a6153c24c911483932cdc5478b33039a05f451481c903b6078624b8b0e83b73cdc44188fb0d0a07563178b0e839b2ccc4dd839f161d07265478b37039226ec59983d704a23e9424b862f21f22bd40e684a3090107365998fa507ae090c58b928715d90726599839f1f4906d62f580f70ad24ae407d808500de046c576863103aa365208dc49d00de573410d82d281ef289c2f58a28811358cc51340699e6e0f5c92f895a80bb03dc530808914ba28c4318805d14ae1f3418283d500d2297c36785eb09a2243c39087a70f5644ec3b74069849603dc5308a3107aa022452e863100ba295c3e687df00d212242bf8f3d0a76144c52d8a59095a09ec107916480d328c402e8069132206d408d8a54836b1f7c12580f714c2022452e8a310c62193452b80ed0946144c79e8a5914b627dca5c411b81ee29841ea808914ba18c432c8d7d29b223fc10988a72176078a034c24b01ee298451883d501122974318805d14ae0914a8d87a909c214ec29f82e714b501760348991048a017407b8a61011229740e481b50a2e297c7758c4b0bd6073452083c501ae217c1e383cd02350736b8784a9012d07261bc81b58a2e01a44c8808914ba01742578a5e80d3022452e80690946295428b8a5f245e076a034c09700bb03dc530808914ba2514244849d0922264452a825101da145c0da80490ace1434a748a590f661edc8a18485081202ac02e809100d20f1c1e692a114a101760e290af0982256402e84e32d463b1a034ca5f0dfa022452e80f714c21f3452d87c90e8e2904034865b11860d6c27e887d042207220dac4890112297424e89910a2e297c2488a5501da133407b8a611e6e0f5c44082b5117e243c52d855b29d21ed43db850d090a254452c84090156292437e8d0d09fa0de4a4140f7811229740da80f70912127409a899081ef28c40448a5d0ad20124853888311f6220448783d3047e06d428b850d14be29642f58d0d245e52cca558685078a3bac52a87a90ca618a452096b507ba03dc94e8aa714a106d652b81e11462022452e856900920f4c0e6853b0a82296c14b8629040629540da84a3125506d60448a5d146201241e9820314aa429c44188fb10fe21743ea8991093a06d487782cf234e29020e6ca31011229742b48049214e22141e981cd132212740579114839b15a402481e1011209440f481b30372296c14b86c327b207349ea84a32dd6214a0f4ca31011229742b48049214e221441983d3047e07a40a4903b1462022452e85690092))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c81d875480d32d9c0b481990a9604d451c814d009a2e0479b8069110221f40db88b910ea2d6426c8133020106665bc8517028b05145c64169828a2e340978b670ad22e3c0b48549281d05a60a28b8d281e04d409781690ad22e3c3738145171a0de451c838315d60df45a7819716b20f343a487cf04860fcc43f89050ee21b2438584cd0fbe468439f419787b6560c1909435051642643ad875682d304d451c8243028a2e340978b67009a2e040ba8449171e1f3c0b483f51102145c45c8b790a9206c40a4819716b20f6c5398b87095a135a0cbc749082105a636481351472090c0a28b8d025e01345c081750f9e0fd44408885117e21ec28b816916f214ec2af81b1170e052426981bd293a2d645a7838f239d05a609a8a3904860fd444088bf104a05145c6812f009a2e040ba824b0a2e1f7c5bc857f0362134c46084f91392102c2518b70828b01345c0813506be28e209ac13502fa272424c8b66826b0a3c09a8b8f02fa27240e98145019a03542b98e2a828b14640e98b670af205f406689c901aa2de428d8b8d0d9e332c73c4135809a14640e9817d139203540668b670af21f6c09a8b7917022e1c2568145056e578a0a2c24f02fa24740e08e6c826b146412b404da84e1434121804d0ad22e3c5bc8135079a2d642898b8d070e1b3c39293570dfe2d3c9fb838b246104d609a804d0ad22e3c3e7824307e621fc4828881121e144c5c683871bb904d6026856902d22e3a026c12f009a2e3c09a8b4f06fa1434a208b78826b05145c6850f028a2e340268b8f025e3cdc43f890510fa21d4442883316f256e409a4145809a2e3c0979453028901362898145171a04bc0a6804d169e0e040e288251102321a026c7db171a06d4097823b03321f4c55c819707e615044408b87104a01320cbcab9032d06663a993e527c631743e381cb23a901360c48b8d025e05343ed81b50ea201343e38b590ca640ec4e4819915d60e2cacd8375168209dc8ae8861106607242a58b66839304bc0db80d503cd07161c08642836b04bc38a8709169e2e340b98381190e220441293e1028905a62a48b66828b14345bc4135825e2e3c2a687cf284a08fc5ac83e30e92460c84687c50ee104ce18d8321211a2d62080c4ab095a0ff45c340f581ea1e5a06ac0ff015e2d9a042d2b301a901fe39c8b7d0c5e2d8202bc0850ad2021429d805700fe071412595ba81ef126443c407f80ae01fc591853d166101fe2a485431639015e07b854300fe021429d80570202145c01a87cb0496020c0b4927f026604d4580850d079a2c9c0449678826b145c01a87cb020205a4125927f026605144db850d136a17ac09a41458a2e00d43e5810102d2092c93f825d0267020c4c58a250686528c50d8a27048a02041fa8749093602a443e94d11ef24bdc43a86530d16285a080c5170106266c53c849b010629e44cd8035036a020c1c382731429015e042808301ee01fc02b853b010a1f9c2868517006a1f2c0418101131626c44da824327ce102c4628d43110e1dac1f84101810a522c244853b0fce020c0808a1f01b2493450a4101a916122412f40f780fe021429d89bd0106145c5158035074a03dc59a850d0fce2cac87d8b1881ef145c01a8083075628aa03fc3a100fe03dc08081330a9251ca099c3a12571040603f853b010a09240808b230a7a0b9c59840f78a76021412483a101ee00d43ef857f0a2612242518101166a2cac58c87d508161964214888d111e227c47c846908ae1a02080c085049214ec3ef857f09461224289807f02fa0e842a48059163e288458d8b130c5e04ca07bc07f02fa0e8438c80f70a92016458f8a21160a196c31791b681ef05f41d08b35039228aa03fc17d0742145c01a807f166a28ac95c81c880ff021428b80350a7605f41d0854300fe03dc080850d038a05140b68881117e17ac59381f72cf101fe28b803502fa0e8403f8b2d144a072624b892e80ff145c01a824902fa0e8428681c5028a07244a18a2306861bf40fc916f02d208145398651125a01fa0fccce9092e49820e4c7cb02da0e1c09a888111062c9c48788fb092e18bc963414584920f1c3f841358dfa090c1c3891326da05241e38a72810b021409a817d074208dc1dc81c915222cd45158aef047e429c0a288810a2e22fc01a92df0dfa0e94b3c842526d9072609a817d046e153c0fc4135846e088c11b80850a9e051428b8035137a0ee409a81c8846f0214b6e8a870a9e2c8a111c51903f3282428b823706be00d20e4c519145504d603796788267038c0fc40858fb614ec04294e909460e8409a85450a96072428685170f7200d4305825b0266088a12dc3a1057e33a2111c6330bd63fe20e4cb1f15ca2c4c11f83d3250d04ce1d0853b0b760f948f4885b080e137c28b91c518c21cca080c5eb1659021629d81350a96151412d81c9010a26cc58f80b10932088c01a94730756288428a8b1b02021bf457c837f009a2bfc0db83cb2b2612d4442887d0f52041c43a8133074d088e58f87d50a36288403791e715c9021629d81350a9615140e4825b0a3202144c580b10a32289c4c587db0a2e00d4305810106f21bcc177885b0399021609a853b0a96151412d8085298a088c26f8086810b14640428517006a0e1c133814304d6332caf8426b8ec21e3406684ef01c2137c7de909310e6) (ReplayFast.packedGroup 6 0x588200cc51b00ba00b44ee806f03322f5c3ea849d003201248f38b60803300b44ee806f03322f5c24e87d5028a25f42b48bdb015254f45d7870b032e2f0cb6d80190e925454442887d178e205443a86df1112086400a83a90cea0b3c8f540a98ad22f6c01689dd03322f5c1bc811a805b05f402e824303322f5c3ea802d06f20fd4440890f028a0e5c1c58bd912a22eba016c02d16c201fe95183d50ad22f6a016c02d043205f402e824303322f5c8e5887d10ea2214419819d09222f1c244805905fe09440a2897d16c201fc2b486c3125640ec0248bd50a7645148f981eb251a2f0c05483c3276a44ba03fc17d00ba090c0cc8bd72396220c47d80590cb601fca5085eb044900b64be8145033a12240cc8bd709222f1c02c865b02fa017412191cb10fa448c18382cf16c20b445e180ed04a20484a65802d12ba429406783db038d06760cc8bd700b2196c0be805d16c206742b48049254612d42f085eb17b2144c5e982632c5e2eba0cecb6102fa0174121819917ae016432d8bdb00fe36020ccc1990a362f640a283a113ba000c0d681a7074201240a287d313ba000c5b092eb01b206720d6c08303330e844ee8145000606640d3c493033b54cc5e341998742277402e887917b20514001953303590516584814500e201cc4ee817d00b905160a28b090332014402e819d13ba0e84a65805917ae2f1c32d85ef09220b520cec3831b0a06745eb81a7035b2f1c0bc851317a5069e2509184833b0e0c2ee820b054e005413b9281178d066628d814596122f640cc83a113ba067404b807109422f1c06c8145290106760cc83a113ba112c0cc804305210666a778b090332108c02e4199828a034a0b6c16d00e601c44ca416d936601bc51040f9998e1a7c12787e1010603841d08cc704e24b84a80918f0cca06a42b980011996017c28a851926f211fc1ff84011a3a163c004800b001a03e464a844d034614c40e883b32cfe3bd41158fcd072a4dca062c73d03e603120a7c1ab1976174a08fc5af2856087a044c127029d0186034819902da1d84030811f237e01440448d86833301a41e3816d0ec2047c4dc8061144e09040cc8b1f0b362214419819d151a0f6c0da419d8a9a02bc0f6416d823e26e40308a270482066458f8b350ad22a340a6819d078e0f74580831f036e0794416887f02da0fb40d68034833b2cd40ce86e90ad22a340308a2703322c7c08f89b92be22cb42a081b90a262c9c0ba89f9037906760308a27023e066458f8b350ad22a3453c80350fa60534044926680c301840418a8c80c3067458081b70a3600d40cc8b1f023e26e43e981c1038a146c01a87d303a606743718b01023e26e411e8199163e018459a854d063a0872030c51b006a069c9d8874b06f2067428a81d30332047c2ae93df0c16018437881c9221e23320e4c78d069201a48ac8ade80c3047c4dc829700c20c7c0e641c58a3600d40d381d303322c7c08f89b90d921b3c38f8b350fb607143a882970c0a018418f8e30838b146c01a8199163e1f4c0ce8b01036e047c4dc81c1965a15040ded35d15d5069e28d80350fa6074c0ce86e31602145459386fd03322c7c08f89b9047a0fc489b9363110a2cd4364887b034e094c59641a78fb6047c4dc855d052e24740a18061063e388a0cec19d166a1454593851b006a1bf40cc8b1f049e44dc1eb83792762231c0bf91ff03b62cb43dd85db039e46520cec1d3023e26e41ee8069063e0f4c1c44199834e066408f8519011206720ccc5670aca06620cec51900a236420ccca8d023e26e411e864d01ce06f47fa411f83322c7c08f819c837b15942ad8b0d166a2cb41eb81691a26116c95341b596021d2459a8b0d00ae039c9124199837a2bec08f81b50ad22cd40be8a7919d2090c0e08b01286a1d7459681991619070608f8035036a15a459a86cf19d205f453c82430e920f340d387ac837b047c01a81b50ad22cd43678ce902fa29e412186ff26ad06d6674811f006a1f4c0be8a79151a2c34a278aea83630f3496a411f8a2e49a408f4199a3c22baa08fc5130a2e06640d881f5023d06c65938ce902fa128c2b98b15161a102c02b81b1275617646da8193217a3ada0d8c419200d06b61bc80fb031a0f7437493ab00d20c7c44880510112181c0ea8d171af644a20cec0350a1a096a0ccc1990a262c9a0ccc37919d205d40cc88c5033a48041c78afa834f015c586419d82fa01442058b53162906666748243110e20ac1fa87cf166a145c2b48b1f27c22a320b4c22d1e6d0516584838517b104f633c8495070e27d207ec08300b903160708169018a03f40a280030042025c160813d074226b46c38d95019a345c2308b6b19961da46cb416981fa1cf411440fd80421cf409e80e10742067434680fd0efa17ec06690b704710516010873d035a05140ce868d01fa27620a2c73d000614643f4803c827b0084acc922a818b423c48880c5004253fc6738f9f25c9031684781a7018904e69da813d182103f62e780fc826b0e1c5f241338cb65362080cb9900ba0d7c5ce40d5a8320aac1548d2680d30664266926902d2074c02689c901aa033409a8a3900de345a026c04d170204d451c8169033201a4575838302725104204840b171e2dc481d875880d306640a28169026a28e40a6839700d20cf485e8e9a80d3051437385b500d2)) (q (ReplayFast.packedGroup 6 0xfe413f4007907e003ca70805f00b6033c00f802101c247a4aa984df03f6009402c80071b9e356c1558d9c804b0084043401f801e538402f85b923d2100c26f9666801f03848f4801f001e538420380430002017c02d84cd09be13a4aa9800b004a3c8467a806c804b424c02d8045004a3d8401c8f64808b016c7488e8f00730abc0364025804a3d5c2128f34804b064cb638c9b1eba147c29094f71e89007e00784070086017c02d91a1275a566444c80e10042133409d800b003e3d4c7a58f1f1c0a3a2c7a6819308b2326c79f851f29ed003ea70805b04ca003c01291a1004204ecb46402580b6003c1328cf4801f18548f4826529c2010c02d802500ae0b34021802500ae2264001800f023d0096274813b004a016c022806b00724224010907280d741ec0109068808b404c010900a80731aac2d684e902761334012840727e6245c3b0884711e61b5c38c803920e23b6c0f88193261500e6274813b0b720e8c3234025804a538420380430002017c02d85e1055a169c045861523d21334274806b2aa600e402286ab011e245c97e8d08811f099474d808f015a47b2045c2ad0bc20994a7080878086016c036c2cd00ad01ae212904a808b00e402284251d6d011612a8e1d10820fec09696c70fc60114803405981aa346201ec70b218100de37387d9000600dc07881f3085a00f201bc0210dce1f6435086650cce031c36e809e805f00dc02c8061005e146c0368a6c80b3021c5e2806b14da00dc3ef8059159e00bc4f9806900de022c60187cf0236479a045c6e90ea60f7407a8328810f0164567806907a601ac5368037005e27cc057823d036e144c5fe817500de040c5f58da52c4e5c3c00a80d704424e3a035c51b006f00dc02c8acf00d6153c00c406b806e00bc4f980690b36221402c8acf07b202bc08d9114806f30040348c0300d61f4c02c8acf07a600dc02c8acf005e27cc29d855d01b9016602c808314d90166017806d00c227cc0378569180601640438bfd011601a42cd8179110a2fac40a970f11120052045c02f13e615a460187cf2a7a2ee2043c513005e01644f98879180101ae01789f3180229b407b801880b300bc08d89f2806f00bc4f98083159e02a428d8c010a2a2ff437e87db049e15fc2448083159e00dc01789f3048a063403492eb23ce545c10c821b00d6220444288bf121e20cc08384fd03ca0064212931501664ba201bc7d30a363002017c037005e0164043839700d2193439c8fba80b305f428e817d14da3004043802f18061f3c121803707ea2204412886f121e01645dc93cf0dea4b0439185e100c609dc364931b0239016602c808707164f0a02cc189005e300c01b82510f9e05f4536824307ea21f4891808700b209dc8d18beb09462564a3f926a810f00bc60187cf02fa29b4121803700b201841fa8073110221f4412890f10ea21c45fe8087180251cc13c819b13521c9c5dc816f042e09dc37b95b327ea2f1418d81b0810f00bc601803700c205f453682430f9e0fd4440882510e2022a01bc379005e016417f817d14da0e0c1c3962700c2300401b87bd26f619240438acf286a01a4a288bc50e720b447cc4087a6f619243298c030f9e006402c82ff03a6021c5e2832100d202c49cb80b70e724eec7194087980600642a7805900d21ce41e740378e163aec0be8a6d048600bc601801900b2144c5fe83b102ea2fac071848b24aa21f494c8b78805f15a4567817d14da090c02c8037005e128c5f580e30ae6021c5fe81752b9643344548bb9018a0ef2043c05901c6198c3ed903b02fa29b4121851318021f4c05a8bff0ea21f1c2808715010e31845dc81b3264102d600c931516f100be01b87db207615a4567817d14da090c00c805912561b0c29d8bff037200bc5f5866301c610d44508923178a05cc0ba875317722d545fe402f8d8624ac3ed8251207605f401740378fb6094481d8569003205f4244848b12561b0c5f5802f9aee450c01793b712ba00dc8898cab0b3214143e19265016a14740c380ab214100be076825102fa055c660802f1f0102d6282899e81632ffc56781b900d20f4c02c817d14da090c4c48c030fd64a640b48547016a221443e827b1066448c179917d0cc2052c06d817101be0882036c0d301622b3c4f9806d070609142b4926d1805034e0588acf003227cc0368383043615a460184992b9902c600c89f301620e0c4f982450242204c44180d307d904864f9806d020a046e24c801881a70f4c5bc40c5836606dc9f28bc4815302c400c408b8a262ff202dc05b011602a416f91e88153016c1d0814300b6022c00195a30fc2185cae4405b8b72332c326805b0fb620fc0ff405b8c9a192ca1587db0f22186c02d892b0afe089c241809713d6056202dc3410116050ca70805a811702a40a180c5012e022c8f440c5818a1f840548cdf014e034a062c7e1018901960328e6281a71a3c04b40cf8b7204ec1ff404b9ada012c22c829e81530e84054885b0cb902a642d80a910b61ad407080a302fa12241bc8629248e0bc403080cf05d20f1c244892509462bc2067ca152dae2b6a054c5bb18fa584cb24829480ff1c7c2128d2a805b1d3c3a694572bf100660a2819917ae1f5401689dd093a091400c828d049e020c0248b610586479c03f90a725d6018c4428219106607940a480d32c4a) (ReplayFast.packedGroup 6 0x1406441038dce4b4a080c005135903ee002920c81e3001449e40ed800a24e200ec6e7003903ae00289ae81d300144e340e3800a273206fc0051319037600289ca81b700144d040d5800a26fa069c00513a5033e00289c4819b00144e840c7800a281a062c005140902e600284a8816f00144e14085800a279a009c0cd000b004c04280048097012c00c40b58c660062059d67b010a063a058c07b04e102560428094815b338405582c4807b00f40ad40a983ae0182051c14d02a9027e2b981d6812701eca808092811f000c03d950102ce4cc487f408b80f6246a044c07b25c1021e7fc8ffb0ece3fca042c0130051014e4d583a10042014c934406583a60222011c9c300e22b8200dcccb00360384702401b9cd6006c13285ad0046398c04290b71bd63a6470e80651082212442388ad103e23cc19c40239cd64eb401140859cd6008e733801b217a37ac70e8841115a008c0328849103e16b442388f30672398c042808b09fe021a045ce1d108e23cc2d68b5b1c6e31649b792f8810f178485e8deb00ca021a042c5e1003642f46f58e1d108222b401180651092207c2d6884711e60ce4731825509aa399431691e91cb239a41fc8611010a021e93483b6810b57bc27f8e1316b6171c91d8e3680cb006c27484df00ca3992011c1491d32008cb3d8d2080fb000c8c7407780f601f2036c1df09aa1efc70e406b8b4e5a0a02cc5ad0249013698d92690599012e02e814d0091011ea1886848083008417840319e120ab46c540259a963fe2009c0130742128c02c8021004a010428980e1006201ec2b9850d08020ffc005858d089a011a020c07b01c20094010805900ee017c25180130ae615ec66580410a2e3dcc39f95f9080234741ff87070e0a1c2c004800b001a16342638299097a113402540418ae60004070803100820094010805900be128c009817d07420134023c2cd008d013609b82cd00d50106251840d0ae6004c02c802101c200c4012806d1b3d00c60108059145d009602c804102fa01741d0804d026a05f4026805d00ee128c244838716d200c401283d307aa01242b48be8806301dc026817d00ba1224251805918960e1c5ce8bcf01c62da43ea8eeb00be09449e186db21ca06249fb803104ee0a244bd832311ea28fca8894bd1b4101360be805d00b201dc02f84a309120e840268153059e021c042940c810f2e6c5e68be504861832042c87d2a0a448c5ce8661179d01360be805d07422da40269505281901ee665800680b3004c10980590fbe01dc02f84a300260e842b985130a2e1cd439e80e1217a0ffc68e84010b161634004800b001a5bc4226873b0096330c00c404b8096015c8004059a17a332c02c407780be09440098f2280d721ac43440598026016c651404780c2015c0a38034808718bc0f1403184a20de41e38013091205f462585d91e46009428690e527ee511c19a808104ae0f8a012c17d00ba0e841c3810117c22f945e782430faa3af41f9401b81c20a6c091932707d25aa200bc1270035004e088803126064c9c00b85bb072e3dcc18a95f9002658bc3eb81be80274c0c00b93270b760e5cafc8131006201dc03d8111023205f40948dc900260f8c82685130271004e2dd807b264e005c1cb813100ee04a46e48b83260657e47b98115023205f42b987df0026067a00bc01700624c0c2dd829b022a0444244932702fa0e8407d80250c9a3e647fc8e33011a010c3cc88e91f163c4c18880690172074c2f5820280870e84012864d002e00c498185bb022a1224993817d1f76011c0c28069172228ec98c927104862d0c0998a990d6d0096018811500860094023c0e11de9011602d8f8a8087005c99383a100d200947fc85eb0ad204bc1d080690062570c24489611686011455d90f8802f00c498185bb00f60454244806302fa18a402195c3002e0de41c68f8b09461004abe850d078e105a00bc043207618a49818115264e01643ed857322d630cc00b8629008d016608a93b6808b00c42dd93b50785010e3148031022a12241d08085008a59ec77a8069008624ba022c17d0e1e0172021c5eb010900c602190bd0061010e08c81110b7601ec25181370af615cc130807702fa0e8409f90a51976140ca2680430996504c35e404384c24744b1187bd0c4a574c17040318ae6045413085bb00ee01ec0e184a3026e044408c817d2d121004286967b00623274a73818318220d8c5c14031a60615cc2dd807b094604dc200840304c201dcb4480310086451c1da8352808716ec03d857b2606145c28684032cf6162c2c7961d06f20e2c1a98141078e1f1c329817d008601145d8805c808b05f410882610b7601ec03b8573022a070c25181370062028c2448063074203ec07480c107e22204447842b086201142f58bbd274d01165df8a12808709842dd807b00ee05f42b981150386128c09b80310146018c1d080fb0086011407480c12416284a022cda500b9010e031817d0086175c02e404384c216ec03d807702fa15cc08a81c3094604dc01880a309124c9c03180fb01d2175c13480430bd617d4931404382fa0e84508854f14f500e67a18f5f08b63822018c57301464c0c3cd80312c9e58a2018d30301461e6c1ee903b0b76044408c932702fa0e84ab0856311d200c43ed8cb1217a0d42012d5b70b75007e0b080ea801f))) (q (q (ReplayFast.packedGroup 6 0x17c03d80250062057a002c11703ae332c00d90bd0002000c070805f00f62b84002802502be51544c785731a9a364c065967c80371f840eb8159011201ec00d800301c2017caf28ef50f8e058433481510ae603e40498a9700ae0322018c12908b600c200dc079002200e402f807b003500e605b80210022017c03d80390ae6019a01cc0e100fa02dc008805f000601ec157805700d615cc01c406b800601f4157805700f6000405b806b084a15cc824406b816e00840008ccb00a6038402f90bd212601f4157807b0b46000c02b806b0022116c21290391d6640dc38f8a7d274a13a441b8035206a00342c787dd2ac6131a035c053016e017c03585c50ae63942035c05f0cf2054c035807f1cad01f605b80210112017c008805300f602dc010808f27a6038402f807b00fa3582047c01100f6017c029800300ae02dc0108dbf19962a0401a871f27f900460ad809f0136033c05080a50042068c04780030162033c008800b0fc201ec252809303760462067c7e10136000ca3680ce81631f8404d80030cd602c4067c44d0c46187c0b18088816319acaa8409f811e041c04b409b822e000c04d80b70fc2014c08b809f000635242b990bd19960d4406a80b1006a144c28b8103150257e4a93870508022d6c1d780ce81ab145428c916d08022d6c06740b18e32014c047800310d202c2067c00b220d02de08b81d6816304046c2409b82d602c2047c00301a2023c04d800106d5023e02f807b011e3bd404fc00301a1026e02f807b1de9023e250813680a7000c9a680528007017c001407d9a22116c6ab400380fa000a03bc5c70401006e7dd8e2308b63ec2001c01b000601dca99848900f603840ae80f51dea0de407c8115013e023c0718b7516d6026c51e82410dbe0424409843511062e2c0ab83ec811f01dc2b9808e813f000ca99801b00ee038403d815d1dea045407a80f90162194c244809f01aa033c06f80b701da03c41bc829b04861f3c1cb83f501ba2204442887d0bca17a40728825114e448c903846b0612109421b86f50fee20ea06ac761000654cc00d807701c201ec0ae8ef5022a03d407c83790162194c244809f048a035406c81252b9a0fd421293be81b30de408a816881ab28cc03781328037000c03b9533091201ec00d80e102ba03d477a837901f22cec06a8a2d01b205a603795cc8037000c03b9533091201ec07080f506f203e40ae8ef5167603545168b4501b21b7c2b4801b102604bc5a18883190d0576001953300ee038407a80f90fc202c4044807b28c6054400580fb08020b1c27784e928de15f423f949512a905460048011212104ceae6948116ea006c5b941258f9e5a741cd8a3c820f4fec05b848b019d04160378084813f041400181071b2604942b4808300ba01bc042809f00f6332c04341258006041c02481331fe642f409241338006027a083c003020a075c08385f5188604cc3168d9328423c1a099c00303ae041c2fa8c43020a017c2c284632d01049602f91c4820b000c08281d7057a041c14d80b12a6606bc2b980fb28da3fcc7888fdb03de048e02f8e30820f000c03d8ff8820b014c0ee40f580a6064205ed6752029023604688411092215c445880705ae179c05e866307264572014cd8501ea00a2065c767019503fe993814481eb05446c240cb89aa053a054c2cd1c7602a2057c46300e9019e2fa80c300ce1164832408b9956586c227407d8fc201f201bc5eb0fa200dc48089152a8500de40b882b0dbe086c945401b8986006c2b485130a2e146c68e926900ba095c009800101fe0adc065401b806e090c00d808b00de00b41e38c5f0ae612242b486e9009203fc082881311060fb485691cb06f201845598891065e04b2045c01b0912145c01b806f0ad2090c01683c70116053405788111026209444181952396085c2ef8068815f006c01b80b9005a0f1c0378c5f0912063436f81052da6222410d80af168e2ce46d2870b071e19d40998c068117122401791cd110a205409281048037145c8d08513006e15a401683c72c5e004c045801b01fe01245d880af00d25afc169408b80de126424e8c5f176500de01b86e9011500b60168397020d00b608386e90fae1c4c01680f4820f530408381230b72581a091c58f2c5e1ba402d879b061605749d241078b661ba40b4816f0f3650cc3eb872b0f8e1d44303943726a615cc04b8123020e04820b7c5af298105b62a592f482670d3409941538556054a0a1c1a1028505a603d894c82cf016c12c416180f6463a03ec07b00f9056e03d829082b301eca804157878e0b620aad0a9046104ce612813282a716940bd4099855202620a7c5ab21da12348eb40f381e6258a09fc5190099048609f8120808f0914023414b99960d420a4c22f1d35051e3198084804709bc420888b00461d9c2a38f9b266a3f7a011c26f108a23ac863863f1f1d00160028022828b00140c541438dce053a0a0c6e70ba504f6002813c827f00144f5402d8dce00b209dc005042904e6002820e821f001408740a7800a029a09ac005048d04ce37384be8137001404d4131800a0efa096c6e7062504a600283e6824f00140b64125800a0b0a091c6e7138104860028158823f00149ce411d800a0b7208dc005273d04660028206822b0014b7d409d800a0272088c0052381041e37390c28193) (ReplayFast.packedGroup 6 0x232006d331080200048b58d79001a142a013c00300d601a200cc069000701ec02f80e10032000c48840198a3209340b280e1003201ec7c38ccb213e13540158a96803301ec032400fac720072001c0230032038400795e5003e005c0018573152e0d0484f8767020a0172007c11b00320384993913111d201dc028829b1dea005c05f833f023e03ec17c8f87007e013c77280271e2e0eb4780812b2b563c2400782ff02a1006601980228007011498d807b0ad201542b4801300060d0437483dd0076007c022807b1dea3e1c7008019012e10fc03e80a30061006600183410065000e01d8045003201ec00b805f152e3e1c84f84d5000500ee022807b0ad2516401d8911067e0d2ca78801c808b143400c807b011e1bcc3ed87930e9e474c1ee85690026011417080f3004b009402c4045808a3bd41a3804880cb005c001c0b500050126b3596b9032659ec57e40198aca007c00c805d0ad201240a68569002601ec98d89111f0e0cfc3c7919d0039015684792c51221014e2b480390126015406380530faa01bc24e806d00a6031c24e806f06f20e0c1be8035178201945fc970f175a196c87b95e900ff1784086406580a6031c24e806f048205e48588c0d101a566c9e191232ba22eb202ac0650ad2024c1c3803900fe090c1fa950500a901b612186d280cb15a4036808500aa0eac04940558ad2024c03280f700a901660318096807300e404080870ad2020c02c8a3d0c6603f2043c56900de01940a380e28103021c14d8517013247a400b81d3003e4c6c90c8d4d1a2e16ac36a81a503fa362c6ba80912a0e020204cc087072e020c04ad67b01fd024e041808f803e0172043c083010e15a4028802300f6005c03c80d1004238ea043c38f0046018c2b4805b002e01e43ef85170e5e010404381e10525021e011824b0ae656ea00dc087003500be6988d911a9a032c68b4003800600ba030c00300c10236001813880d3000c03440898006043a03fc003018101f6001813080f3000c0734075800648c2036c0030139019e001923280cb000c0624063800602e202cc00314f501560018be680a7000c607401f803e00e603d801680670084665801c803f007c015c5730047029c04b401f803e008404b846108ba017c717401f80be332c00f8e2f08ba025c22b8e291886389c31480c3003a02fc2128d16803f03842318f0f1fe6332c029801d003e42f4753401f88c6118404b827d1082000c42686292aaa310c7e780b90af615f42128d911a5e0fa40d7811f24d24bec01c82811146143428b858b0b1e0d5c38b81e080370384788805f1c623fec00e805b002e42f4754801f0176118c00d8096803f007c065814f1fe6134c3168fec803f17d4b658fda803b0164a70801700ce0994059800500ca0074756814900be3e1c6f188db108a23ac03c8e1b1d4d007602f800300ea0194033826500b205140d581a101660014019801f1976050c00e882100aa0184027806d2766025cb7b80ef0171007e001807500ce0164a708d51000a018c01490f500ca09940a2851b002e0824034923100da0b140a0809704ee04742b9801f025e008caaa823300a5008e01580231c5e3e547ec81d9011901d60338059000a53846a8957102750196033826500b205140c680b3000a53846a88ea900ea01f489894c3012a01940a1407d80ce099402c81451ff602cc754818d11fa51747f64075800601640028ffb00ce02cc7548e1d1082213413281450356146c0d0818d29c2354400b8063005224d44108055006a013c7b88fd1050205dc1ac835705fe3ea465b94c31f2e23f43098fed041a137c366852e80b3019c1328e3b059a016403a8007002d01d60918ffb00ea025c552846101d501d602f85731c6242f47f98ea900ae032a02cc00300ce099471d82cd00c201b404b805f0ae601d403d8017217a01f438f81cd02923edc02c80ca80fb000c03382651c760b34030806d012e01d42b9805f217a01f47118e2f0466378a03ec00300ce169c1328e3b059a0184036809700be1b54136884511d601d42b9807900025a0203cc2f90ece247c2c3836480eb019c13282cd1c7615cc7fb805700e901b603d806b8cfe005a033c0e1000601ac04b806700f6005c33f8f15015202cc00281451d0253cc03087fd015a3c3428884d3005d01ae070805f0ae637ec787806b1e1a137c8f480af002d01ae001806701c215cc787805f1bf63c0c78a871f0b4a133c035813509de02cca398d4d0a36049a035cf151d0225a48c6946880cf038478840599c46118c7db40539c6a118c7fb40399c22118c7b74031800604f401740258006048200dc5731fe5005e85e80e10022045c7fc8d95002e109c04b40179d5615cc7fa805f1c66077c23f8117002e006c26a83411ff9006e00880251e2608d400b801b1d55005e0708eab002236547dd81931e260aa40188ff9046a10942138fd3012e017c2b98e331fea026403681df1fde3ff400b963a8063000c0088d951f763c4c1548eab199616cc7fe950b0e3201649d68fee80234c9cb3d8f13046a0044028829b1d564c0c0a28e1b00be3ff47fa847f1c6613540ef801b9b720cb47d540119d564c9cb3d8f13000a06bc7dd93031ffa061428d8059006a3fbc26f804c800b4c9c192400380a6004400180e10002045c0eb80050036015c432401b83ae)) (q (ReplayFast.packedGroup 5 0x6435d83330b7a004400084b08033045c00e802304ca016c00c4023822e0cb400e401380be045c1328005059a016c0098019866200561e080228027045c1328005202d00460028265001a38ec15190ce800b42f400981af0046004c002800d000601a415c93b9071a016c008806300024a04044862f0119004ea02932704ca0512006c01500c21f54006849d004a004c00c80610a2e00a431791e9002d00a60018c068033014c00c402580de01b200cc015001a090c0008061004a472c4428029152200645884029801a090c00a80250052000c570402980c2015c24d8042804b00041dc4021893a1b7a00cc06100ae126c97a4015803e03aa009c00d006a0e1c1218061295e029ca82400d80062852003c025001a004c28c8006802700940098a45010600a2003c025001a005401080830032036c0038f368033000c00c8f37025d006636780190faa2204441890f11f617ac24e952a800f220c47d887f120a2204487887d00320f5ca5a948d0f4e1ea400394b28043000401280190faa000c52380d312e625bc0418245155e17ac24e8021239612d40238881110a1eac32a8657121e1c8436886cd02da43c2012c001004a0064069801307562eb2014c001002600640668aad175a0e7c5ce4013804a000400c801301a62e7c12291cb0a3612744428a47102a01bcb698039155d004e1e3802d0025009600c800300f62ce4317801680430f4c5a2401380062d12006c0031459002e03880730006037a004c65b10c223fc8ae807f0d11001e33f867d07d5000601185730002001c665879a80030004003c00723d100060008009072a000402f800b001206a428d80670ad2000c09780752779002e3ed800106821e4c19f80070046000c0048515072a1b040208cc315c900260008341067e0cb4004816706f2000c00380230912002c00387db19861474281800c801701a451a8b7b006e03a2004c00301c21c641cc8397277204046c18d911a62365c6d88d4c800300243ed85150a36001c01192692a0e332c000840104ae018c0c0920f1af2002c0458486801300240038023002649a498d80210592009400f8eea804b1ba40f440138012001c0118569004a004c0109269263600a46a482c90202015c05e40258096541c74d4009806600c4012877b000e1f6c5718009244d00963ed87930e9e0a5c0188155004900c60038023006206240bf836d0a3a02ac374952d03d204b401e875312c6018a018c03106e60cdc3ed8007052e008c01983ff00c610042c5800900160a5465580010f3900ce00391a1009900c6665916a800f1bcc28c80230fb6001c67c85170a1a018c001801f2696) (q (ReplayFast.packedGroup 3 0x24003800300364df2004c009001e0032004c10b04ee002400dc517012a3ae2004c00300d21f54088849d0012035c40a885f004228ea002c0052325001e2b18006803300147884015800a3c3a009c0051e0900460028d4c801b3c0c002c07b0026004400290bd19960d4a002c00500be0cfc1a0800c800b001400b800100f1003600b802b002a0ab400c400b80160032009c01104ca42f40a54005a17a004c13280050022044c1a84013a17a004a00ac00504ca007c6cb802b005d004e02f826500b6004c00a4019822e006a009c397072a0e2c1328117000a0b1c13b83c70006007c02e8b47127e2da2008c05f0026) (ReplayFast.packedGroup 2 0x8b80010006001c070801100320014000800a800f0004001967b00a20064002c51b00e9000608b8001072a04fa000c00700b60e2c07083970002009c08b80188003025c02d801701c2000c00085730112001400a83410eda004a003c117000e0074004963905990026b3d800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31181 : (runProg 6 (evenMask 217) (s31181,get4 s31181 0) p31181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h86 h88 h90 h98 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31181 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7617,(R u1 Z5 1)⟩,⟨Z717,Z4896,Z717,Z717⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z5850,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2691,Z6908,Z2691,Z2691⟩⟩,⟨⟨(R Z190 u100 100),Z3616,Z7840,(R Z190 u100 100)⟩,⟨Z941,Z5061,Z941,Z941⟩,⟨(R Z2025 u111 111),Z6163,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2880,(R (R Z7039 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z374 u24 24),Z3832,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1141,Z5255,Z1141,Z1141⟩,⟨(R u108 Z2218 108),Z6667,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3035 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4601 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5405 u86 86),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6792,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3213,Z7392,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z7711,(R u1 Z36 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4930,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1824 36),(R (R Z5974 u24 24) u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2739 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z974,(R Z5083 u86 86),Z974,Z974⟩,⟨(R u112 Z2064 112),Z6318,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2909 u88 88),(R (R Z7087 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z3876,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1262 90),Z5296,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,Z6724,Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z7234,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4753,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1453,Z5481,Z1453,Z1453⟩,⟨Z2541,Z6826,Z2541,Z2541⟩,⟨(R u63 Z3233 63),Z7484,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7783,(R u1 Z89 1)⟩,⟨(R u15 Z763 15),(R Z4957 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,Z6027,Z1894,Z1894⟩,⟨Z2779,Z6979,Z2779,Z2779⟩⟩,⟨⟨Z273,Z3721,Z273,Z273⟩,⟨Z1016,(R Z5159 u102 102),Z1016,Z1016⟩,⟨Z2116,(R (R Z6394 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z7146,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4026,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1327 90),(R Z5324 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2355,Z6744,Z2355,Z2355⟩,⟨Z3124,Z7266,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4786 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5652,Z1496,Z1496⟩,⟨(R u49 Z2595 49),Z6861,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3257 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3542,Z7813,Z139⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1940,Z6090,Z1940,Z1940⟩,⟨(R u63 Z2824 63),Z7015,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1071 u86 86),(R (R Z5199 u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2165 108),Z6591,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z7171,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z497 90),(R Z4306 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1369,(R (R Z5383 u86 86) u102 102),Z1369,Z1369⟩,⟨Z2380,Z6762,Z2380,Z2380⟩,⟨Z3177,Z7289,Z3177,Z3177⟩⟩,⟨⟨Z690,(R Z4871 u102 102),Z690,Z690⟩,⟨(R u90 Z1545 90),(R Z5805 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7546 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7667,(R u65 Z19 65)⟩,⟨Z721,Z4904,Z721,Z721⟩,⟨Z1765,Z5860,Z1765,Z1765⟩,⟨(R Z2697 u100 100),Z6913,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z194,Z3620,Z7850,Z194⟩,⟨Z951,Z5067,Z951,Z951⟩,⟨Z2030,Z6199,Z2030,Z2030⟩,⟨(R Z2884 u24 24),Z7045,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3849,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5278 u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2225 108),Z6702,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3050 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4661,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5410 u86 86),Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3218,(R (R Z7399 u24 24) u88 88),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7719,(R u1 Z41 1)⟩,⟨(R u79 Z745 79),Z4935,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),Z5998,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨Z2753,(R (R Z6951 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨Z984,(R Z5093 u102 102),Z984,Z984⟩,⟨(R (R Z2079 u100 100) u102 102),Z6339,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2917 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),Z5301,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2328,Z6729,Z2328,Z2328⟩,⟨(R Z3097 u44 44),Z7240,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4762,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1471 u31 31),Z5492,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),Z6835,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,Z7792,(R u1 Z101 1)⟩,⟨(R u79 Z786 79),(R Z4982 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6035,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2801 u86 86),Z6991,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3735,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1020,(R Z5164 u102 102),Z1020,Z1020⟩,⟨(R Z2134 u97 97),Z6418,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2965,Z7151,Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4126 u86 86),Z459,Z459⟩,⟨(R u90 Z1332 90),(R Z5344 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2365,Z6748,Z2365,Z2365⟩,⟨(R u63 Z3128 63),Z7271,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4796 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1502 32),(R Z5790 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2607 49),Z6867,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3264,(R (R Z7521 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3560,Z7819,(R u36 Z150 36)⟩,⟨(R Z886 u26 26),Z5036,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1998,(R (R Z6114 u24 24) u88 88),Z1998,Z1998⟩,⟨(R u127 Z2840 127),Z7020,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1081,(R Z5203 u86 86),Z1081,Z1081⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6603,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u90 Z3004 90),Z7177,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4342,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1376,(R (R Z5388 u86 86) u102 102),Z1376,Z1376⟩,⟨(R u112 Z2390 112),Z6767,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3195,(R (R Z7308 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z694,Z4877,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2661 36),Z6893,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3320,(R (R Z7551 u24 24) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,Z7676,(R u65 Z24 65)⟩,⟨(R u15 Z727 15),Z4918,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1785,(R (R Z5899 u24 24) u88 88),Z1785,Z1785⟩,⟨(R u49 Z2706 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3660,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z964,Z5072,Z964,Z964⟩,⟨(R u36 Z2036 36),Z6211,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2891,Z7050,Z2891,Z2891⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R Z1176 u88 88),(R Z5284 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2272 108),Z6714,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3061 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z576,(R Z4742 u102 102),Z576,Z576⟩,⟨Z1428,(R Z5417 u86 86),Z1428,Z1428⟩,⟨(R u113 Z2529 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3223,(R (R Z7404 u24 24) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,Z7729,(R u65 Z64 65)⟩,⟨(R u79 Z751 79),(R (R Z4943 u86 86) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z6007,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨Z2768,(R (R Z6956 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z262,Z3703,Z262,Z262⟩,⟨(R Z995 u24 24),(R Z5118 u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2102,(R (R Z6366 u24 24) u88 88),Z2102,Z2102⟩,⟨(R u49 Z2929 49),Z7122,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1317 90),Z5306,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2342 u111 111),(R (R Z6734 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 Z3111 108),Z7245,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z612,Z4776,Z612,Z612⟩,⟨Z1480,(R Z5619 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2569 113),Z6848,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7504 u24 24) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z7797,(R u65 Z116 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4993 u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1926,(R (R Z6047 u24 24) u88 88),Z1926,Z1926⟩,⟨(R (R Z2805 u86 86) u102 102),Z7005,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3745,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1025,Z5177,Z1025,Z1025⟩,⟨Z2143,Z6570,Z2143,Z2143⟩,⟨Z2979,Z7156,Z2979,Z2979⟩⟩,⟨⟨(R Z482 u26 26),Z4202,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1338 90),(R Z5350 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2369 u48 48),Z6752,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3153 127),Z7276,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4811,Z669,Z669⟩,⟨Z1510,(R Z5795 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3269 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3578,Z7827,(R u36 Z160 36)⟩,⟨(R u90 Z904 90),Z5041,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨(R u127 Z2849 127),Z7025,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1085,Z5214,Z1085,Z1085⟩,⟨(R u98 Z2179 98),Z6623,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u90 Z3009 90),Z7186,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4366,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1389,(R Z5394 u86 86),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6777,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R (R Z7317 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z702,Z4883,Z702,Z702⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5825,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u36 Z2667 36),Z6898,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3325,(R (R Z7556 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,Z7687,(R u65 Z29 65)⟩,⟨(R u15 Z732 15),Z4924,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5959,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z969,(R (R Z5079 u86 86) u102 102),Z969,Z969⟩,⟨(R u36 Z2043 36),Z6227,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2902,(R (R Z7068 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z397,Z3868,Z397,Z397⟩,⟨Z1181,Z5291,Z1181,Z1181⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6719,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3071,Z7223,Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4748,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1436 90),(R Z5475 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2534 113),Z6814,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,(R (R Z7409 u24 24) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3463,Z7775,(R u98 (R u65 Z68 65) 98)⟩,⟨Z758,(R Z4949 u86 86),Z758,Z758⟩,⟨Z1879,Z6019,Z1879,Z1879⟩,⟨Z2775,Z6965,Z2775,Z2775⟩⟩,⟨⟨Z268,Z3710,Z268,Z268⟩,⟨Z1004,Z5135,Z1004,Z1004⟩,⟨Z2108,(R (R Z6379 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u113 Z2946 113),Z7142,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3985 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1323 90),(R (R Z5318 u86 86) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2347 u111 111),Z6739,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3115,Z7262,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4781,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5635,Z1491,Z1491⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6855,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3252 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,Z7805,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z6070,Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z7009,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1048,Z5192,Z1048,Z1048⟩,⟨(R (R Z2158 u34 34) u44 44),Z6579,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R Z2990 u26 26),Z7161,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4247,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1343,(R Z5360 u86 86),Z1343,Z1343⟩,⟨(R Z2374 u48 48),Z6757,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3164 127),Z7281,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,Z4843,Z682,Z682⟩,⟨Z1520,(R Z5800 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z7832,Z175⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨Z2013,Z6147,Z2013,Z2013⟩,⟨Z2859,Z7033,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3828,Z349,Z349⟩,⟨Z1095,Z5240,Z1095,Z1095⟩,⟨(R Z2211 u44 44),Z6647,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3019 63),Z7195,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R Z5400 u86 86),Z1394,Z1394⟩,⟨(R u112 Z2494 112),Z6781,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3208,Z7371,Z3208,Z3208⟩⟩,⟨⟨Z709,Z4889,Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5837,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,Z6902,Z2682,Z2682⟩,⟨Z3342,(R (R Z7564 u24 24) u88 88),Z3342,Z3342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7621,(R u1 Z9 1)⟩,⟨Z718,Z4901,Z718,Z718⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z5851,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2694 u100 100),Z6909,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3617,Z7841,(R Z191 u100 100)⟩,⟨Z948,(R Z5064 u102 102),Z948,Z948⟩,⟨(R Z2027 u111 111),Z6175,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u24 24),Z7041,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z375,Z3842,Z375,Z375⟩,⟨Z1148,Z5256,Z1148,Z1148⟩,⟨(R u108 Z2219 108),Z6690,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),(R (R Z7203 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4602 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1411 32),(R Z5406 u86 86),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2511 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,Z7393,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z7712,(R u1 Z37 1)⟩,⟨(R u79 Z742 79),Z4931,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1825 36),Z5978,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2743 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z978,(R Z5085 u86 86),Z978,Z978⟩,⟨(R u112 Z2065 112),Z6323,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2910 u88 88),(R (R Z7088 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z3878,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1264 90),Z5297,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨(R Z3094 u44 44),Z7235,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4759 u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1464,Z5488,Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6827,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3234 63),Z7485,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7784,(R u1 Z91 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4959,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1896,Z6030,Z1896,Z1896⟩,⟨Z2781,Z6981,Z2781,Z2781⟩⟩,⟨⟨Z275,Z3722,Z275,Z275⟩,⟨(R Z1017 u88 88),(R Z5160 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2130 u97 97),(R (R Z6398 u24 24) u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2956 113),Z7148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1328 90),(R Z5325 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2356,Z6745,Z2356,Z2356⟩,⟨(R u63 Z3125 63),Z7268,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4790 u86 86) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5673 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2596 49),Z6862,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3259 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z7814,Z141⟩,⟨(R u113 (R u65 Z857 65) 113),Z5029,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z6091,Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z7016,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1072 u86 86),(R Z5200 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2166 108),Z6594,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z2998 90),Z7172,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4310 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1370,(R (R Z5384 u86 86) u102 102),Z1370,Z1370⟩,⟨Z2381,Z6763,Z2381,Z2381⟩,⟨Z3182,Z7290,Z3182,Z3182⟩⟩,⟨⟨Z691,(R Z4873 u102 102),Z691,Z691⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5806 u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u36 Z2653 36),(R (R Z6887 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3317,(R (R Z7548 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7669,(R u65 Z20 65)⟩,⟨Z722,(R Z4905 u86 86),Z722,Z722⟩,⟨(R u36 Z1770 36),Z5861,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2698 u100 100),Z6914,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7851,(R u1 Z195 1)⟩,⟨Z952,Z5068,Z952,Z952⟩,⟨(R u36 Z2031 36),Z6202,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2885 u24 24),Z7046,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3854,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1167,(R Z5279 u102 102),Z1167,Z1167⟩,⟨(R Z2241 u111 111),Z6703,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7208 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,Z4734,Z562,Z562⟩,⟨(R u90 Z1422 90),(R Z5411 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2525 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3219,(R (R Z7400 u24 24) u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7720,(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4936,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),Z5999,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z2761,(R (R Z6952 u24 24) u88 88),Z2761,Z2761⟩⟩,⟨⟨Z255,Z3692,Z255,Z255⟩,⟨Z985,Z5095,Z985,Z985⟩,⟨Z2083,(R (R Z6350 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,Z5302,Z1287,Z1287⟩,⟨Z2329,Z6730,Z2329,Z2329⟩,⟨(R u108 Z3105 108),Z7241,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4766,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1473 u31 31),Z5493,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u49 Z2548 49),Z6836,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3241 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,Z7793,(R u1 Z104 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4984,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6042,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7001,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3739,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1021 u88 88),Z5165,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2135 u97 97),Z6423,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2966,Z7152,Z2966,Z2966⟩⟩,⟨⟨Z460,(R Z4127 u86 86),Z460,Z460⟩,⟨(R u90 Z1333 90),(R Z5345 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2366,Z6749,Z2366,Z2366⟩,⟨(R u63 Z3140 63),Z7272,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4797 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1503 32),(R Z5791 u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2610 49),Z6868,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),(R (R Z7532 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3561,Z7820,(R u36 Z154 36)⟩,⟨Z887,Z5037,Z887,Z887⟩,⟨Z2001,(R (R Z6115 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z7021,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1082,(R Z5205 u86 86),Z1082,Z1082⟩,⟨(R u108 Z2174 108),Z6607,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3006 90),Z7180,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4350,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1377,(R (R Z5389 u86 86) u102 102),Z1377,Z1377⟩,⟨(R Z2399 u102 102),Z6768,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3196,(R (R Z7311 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z695,Z4880,Z695,Z695⟩,⟨(R u32 Z1618 32),Z5820,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u36 Z2664 36),Z6894,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3321,(R (R Z7553 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7682,(R u65 Z25 65)⟩,⟨(R u15 Z728 15),Z4919,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z5954,Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6925,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3661,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z965,(R Z5073 u86 86),Z965,Z965⟩,⟨(R u36 Z2037 36),Z6219,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2896,Z7051,Z2896,Z2896⟩⟩,⟨⟨Z390,Z3863,Z390,Z390⟩,⟨(R Z1177 u88 88),Z5285,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6715,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3062 127),(R (R Z7213 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4743,Z579,Z579⟩,⟨Z1429,Z5436,Z1429,Z1429⟩,⟨(R u113 Z2530 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,(R (R Z7405 u24 24) u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3456,Z7731,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z752 79),(R Z4944 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨Z2769,(R (R Z6957 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z263,Z3704,Z263,Z263⟩,⟨(R Z996 u24 24),Z5124,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2104,(R (R Z6370 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z7137,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),Z5310,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2343 u111 111),Z6735,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3112,Z7258,Z3112,Z3112⟩⟩,⟨⟨Z618,Z4777,Z618,Z618⟩,⟨Z1481,(R Z5622 u102 102),Z1481,Z1481⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6850,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3248 127),(R (R Z7505 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7800,(R u65 Z117 65)⟩,⟨Z811,Z4995,Z811,Z811⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨Z2806,Z7006,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨Z1026,Z5180,Z1026,Z1026⟩,⟨Z2146,Z6571,Z2146,Z2146⟩,⟨(R Z2987 u26 26),Z7157,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4222,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1339 90),(R Z5351 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2370 u48 48),Z6753,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3154 127),Z7277,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4812,Z671,Z671⟩,⟨(R u32 Z1514 32),(R Z5796 u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2624 113),Z6873,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7537 u24 24) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3579,Z7829,(R u36 Z161 36)⟩,⟨(R u90 Z905 90),Z5042,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2007,Z6139,Z2007,Z2007⟩,⟨(R u127 Z2850 127),Z7026,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1086,Z5215,Z1086,Z1086⟩,⟨(R u98 Z2180 98),Z6631,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u90 Z3010 90),(R (R Z7188 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4367,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R Z5395 u86 86),Z1390,Z1390⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6778,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3201,(R (R Z7318 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z705,Z4886,Z705,Z705⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5827,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2669,Z6899,Z2669,Z2669⟩,⟨Z3326,(R (R Z7561 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,Z7699,(R u65 Z31 65)⟩,⟨(R u15 Z735 15),Z4925,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5962,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),Z6935,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z970,(R Z5080 u86 86),Z970,Z970⟩,⟨Z2046,(R (R Z6238 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2906,(R (R Z7083 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6720,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3073,Z7225,Z3073,Z3073⟩⟩,⟨⟨(R Z590 u44 44),Z4749,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1440,(R Z5478 u102 102),Z1440,Z1440⟩,⟨(R u113 Z2536 113),Z6817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3228,(R (R Z7410 u24 24) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3464,Z7776,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u15 Z759 15),(R Z4950 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1880,Z6022,Z1880,Z1880⟩,⟨Z2776,Z6970,Z2776,Z2776⟩⟩,⟨⟨Z269,Z3716,Z269,Z269⟩,⟨Z1005,Z5136,Z1005,Z1005⟩,⟨Z2109,(R (R Z6386 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z7143,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3986 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),(R Z5319 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,Z6740,Z2348,Z2348⟩,⟨(R u108 Z3116 108),Z7263,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4782,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1492,Z5636,Z1492,Z1492⟩,⟨(R u113 Z2574 113),Z6857,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3253 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z7806,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,Z6071,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z7010,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3763,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1063,(R Z5193 u86 86),Z1063,Z1063⟩,⟨(R (R Z2162 u34 34) u44 44),Z6586,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z2991 u26 26),Z7167,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4254 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1362 u31 31),(R Z5361 u86 86),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u112 Z2375 112),Z6758,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3165 127),Z7282,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,(R Z4868 u102 102),Z683,Z683⟩,⟨(R u90 Z1532 90),(R Z5801 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2635 113),Z6881,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7543 u24 24) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨Z179,Z3613,Z7837,Z179⟩,⟨Z927,Z5055,Z927,Z927⟩,⟨Z2015,Z6155,Z2015,Z2015⟩,⟨Z2860,Z7034,Z2860,Z2860⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨Z1096,Z5244,Z1096,Z1096⟩,⟨(R Z2212 u44 44),Z6659,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z7196,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4593 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 Z1399 32),(R Z5401 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6782,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3210,Z7373,Z3210,Z3210⟩⟩,⟨⟨Z711,Z4891,Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5838,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R Z6903 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3345,(R (R Z7565 u24 24) u88 88),Z3345,Z3345⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7631,(R u1 Z12 1)⟩,⟨Z719,Z4902,Z719,Z719⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5854,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2695,Z6910,Z2695,Z2695⟩⟩,⟨⟨(R Z192 u100 100),Z3618,Z7842,(R Z192 u100 100)⟩,⟨Z949,Z5065,Z949,Z949⟩,⟨(R Z2028 u111 111),(R (R Z6178 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2882 u24 24),Z7042,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z3847,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5257,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 Z2223 108),Z6691,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),(R (R Z7204 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4610 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1412 32),(R Z5407 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2515 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,Z7394,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z7714,(R u1 Z38 1)⟩,⟨(R u79 Z743 79),Z4932,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1828 36),Z5994,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2744 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z979,(R Z5086 u86 86),Z979,Z979⟩,⟨Z2066,Z6327,Z2066,Z2066⟩,⟨(R Z2911 u88 88),(R (R Z7089 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z405 u88 88),Z3879,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1265 90),Z5298,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2319,Z6727,Z2319,Z2319⟩,⟨(R Z3095 u44 44),Z7236,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4760,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1469 u31 31),Z5489,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2543 49),Z6828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),Z7486,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7785,(R u1 Z92 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4964,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1897,Z6031,Z1897,Z1897⟩,⟨Z2790,Z6986,Z2790,Z2790⟩⟩,⟨⟨Z284,Z3724,Z284,Z284⟩,⟨(R Z1018 u88 88),(R Z5162 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2131 u97 97),(R (R Z6399 u24 24) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2958 113),Z7149,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4086 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1329 90),(R Z5326 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2357,Z6746,Z2357,Z2357⟩,⟨(R u63 Z3126 63),Z7269,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4791 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z5690,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6863,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3261 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z146,Z3553,Z7815,Z146⟩,⟨Z864,Z5033,Z864,Z864⟩,⟨(R Z1945 u34 34),Z6103,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u127 Z2834 127),Z7018,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z323,Z3774,Z323,Z323⟩,⟨(R Z1074 u86 86),(R Z5201 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u98 Z2167 98),Z6595,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u90 Z3001 90),(R (R Z7174 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4322,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1371,(R (R Z5385 u86 86) u102 102),Z1371,Z1371⟩,⟨(R u112 Z2386 112),Z6764,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3188,Z7291,Z3188,Z3188⟩⟩,⟨⟨Z692,(R Z4874 u102 102),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5814 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2655 36),Z6888,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3318,(R (R Z7549 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z7672,(R u65 Z21 65)⟩,⟨Z723,(R Z4912 u102 102),Z723,Z723⟩,⟨(R u36 Z1773 36),Z5862,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2699 u100 100),Z6915,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3652,Z7852,(R u1 Z200 1)⟩,⟨Z960,Z5070,Z960,Z960⟩,⟨Z2033,Z6203,Z2033,Z2033⟩,⟨Z2886,Z7047,Z2886,Z2886⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1168,(R Z5282 u102 102),Z1168,Z1168⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6706,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3056 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R Z4735 u86 86),Z565,Z565⟩,⟨(R u90 Z1423 90),(R Z5415 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2526 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3221,(R (R Z7402 u24 24) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z7722,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R Z4937 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z6003,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,⟨Z2762,(R (R Z6953 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z256,Z3697,Z256,Z256⟩,⟨Z986,Z5100,Z986,Z986⟩,⟨Z2084,(R (R Z6354 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),Z5304,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2330,Z6731,Z2330,Z2330⟩,⟨Z3106,Z7242,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z610 108),(R Z4768 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1478,Z5508,Z1478,Z1478⟩,⟨(R u49 Z2550 49),Z6837,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3242 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z113,Z3498,Z7794,Z113⟩,⟨(R u79 Z789 79),Z4985,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6043,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7002,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3741,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1022 u88 88),Z5169,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2136,Z6438,Z2136,Z2136⟩,⟨Z2968,Z7154,Z2968,Z2968⟩⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,⟨(R u90 Z1336 90),(R Z5346 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2367,(R (R Z6750 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z7274,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4798 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1504 32),(R Z5793 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2621 113),Z6870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z7821,Z158⟩,⟨(R Z888 u26 26),Z5039,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z7023,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1083,(R Z5206 u86 86),Z1083,Z1083⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6615,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u90 Z3007 90),Z7184,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z507,Z4358,Z507,Z507⟩,⟨Z1381,(R Z5390 u86 86),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6775,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R (R Z7313 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z696,Z4881,Z696,Z696⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5821,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2665,Z6895,Z2665,Z2665⟩,⟨Z3323,(R (R Z7554 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z7683,(R u65 Z26 65)⟩,⟨(R u15 Z730 15),(R Z4921 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1810,Z5955,Z1810,Z1810⟩,⟨(R u49 Z2719 49),Z6928,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3665,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z966,(R Z5075 u86 86),Z966,Z966⟩,⟨Z2040,Z6222,Z2040,Z2040⟩,⟨Z2897,Z7052,Z2897,Z2897⟩⟩,⟨⟨Z392,Z3864,Z392,Z392⟩,⟨(R Z1179 u88 88),Z5289,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6716,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3063 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4744,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1434 90),Z5447,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2531 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3225,(R (R Z7407 u24 24) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z7770,(R u65 Z66 65)⟩,⟨(R u79 Z754 79),(R Z4945 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z6015,Z1873,Z1873⟩,⟨Z2773,(R (R Z6958 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z264,Z3706,Z264,Z264⟩,⟨Z998,(R Z5129 u102 102),Z998,Z998⟩,⟨Z2105,(R (R Z6374 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z7138,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3915,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),Z5311,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2344 u111 111),Z6736,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u108 Z3113 108),Z7259,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z620 15),Z4778,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,(R Z5623 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2571 113),Z6852,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3249 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z7802,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1928,Z6066,Z1928,Z1928⟩,⟨(R u63 Z2808 63),Z7007,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3747,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1031,Z5182,Z1031,Z1031⟩,⟨Z2155,Z6575,Z2155,Z2155⟩,⟨(R Z2988 u26 26),Z7159,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4230,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1340 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2371 u48 48),Z6755,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3162 127),Z7279,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4829 u102 102),Z676,Z676⟩,⟨(R u32 Z1515 32),(R Z5797 u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2632 113),Z6878,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7539 u24 24) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z162,Z3589,Z7830,Z162⟩,⟨(R Z913 u86 86),Z5044,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2009,Z6142,Z2009,Z2009⟩,⟨(R u127 Z2852 127),Z7031,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1093,Z5220,Z1093,Z1093⟩,⟨Z2189,Z6639,Z2189,Z2189⟩,⟨Z3012,Z7191,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z519 15),(R Z4434 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R Z5396 u86 86),Z1392,Z1392⟩,⟨(R u112 (R u108 Z2492 108) 112),(R (R Z6779 u24 24) u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3202,Z7340,Z3202,Z3202⟩⟩,⟨⟨Z706,Z4887,Z706,Z706⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5835,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2678,Z6900,Z2678,Z2678⟩,⟨Z3327,(R (R Z7562 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3417,Z7706,(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z737 15),(R Z4928 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5963,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2733 113),Z6937,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z972,(R Z5081 u86 86),Z972,Z972⟩,⟨(R u36 Z2049 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2907 u88 88),(R (R Z7084 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,⟨(R Z1259 u26 26),Z5293,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6722,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3082,Z7229,Z3082,Z3082⟩⟩,⟨⟨(R Z591 u44 44),Z4751,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1445 u96 96),(R Z5479 u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2538 113),Z6823,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3229,Z7441,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3465,Z7780,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u15 Z760 15),(R Z4951 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,Z6023,Z1892,Z1892⟩,⟨Z2777,Z6976,Z2777,Z2777⟩⟩,⟨⟨Z270,Z3718,Z270,Z270⟩,⟨Z1010,(R Z5157 u102 102),Z1010,Z1010⟩,⟨Z2110,(R (R Z6390 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2952 113),Z7144,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3987 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1325 90),(R Z5320 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2353,Z6741,Z2353,Z2353⟩,⟨(R u108 Z3117 108),Z7264,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4783,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5640,Z1494,Z1494⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6859,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3254 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,Z7807,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1938,Z6075,Z1938,Z1938⟩,⟨(R u63 Z2820 63),Z7012,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1065,(R Z5195 u86 86),Z1065,Z1065⟩,⟨(R u108 Z2163 108),Z6587,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2992,Z7168,Z2992,Z2992⟩⟩,⟨⟨Z492,(R (R Z4278 u86 86) u102 102),Z492,Z492⟩,⟨(R Z1364 u31 31),(R Z5362 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2377 112),Z6760,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3166 127),Z7287,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4869 u102 102),Z688,Z688⟩,⟨(R u90 Z1533 90),(R Z5802 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2636 113),Z6882,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z181,Z3614,Z7838,Z181⟩,⟨Z936,Z5056,Z936,Z936⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨Z2862,Z7035,Z2862,Z2862⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨(R Z1100 u24 24),Z5245,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2214 u44 44),Z6662,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),Z7198,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4594 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1400 32),(R Z5402 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6789,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3211,Z7374,Z3211,Z3211⟩⟩,⟨⟨Z714,Z4892,Z714,Z714⟩,⟨(R u98 Z1758 98),Z5840,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2686,Z6905,Z2686,Z2686⟩,⟨Z3352,(R (R Z7566 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7656,(R u1 Z18 1)⟩,⟨Z720,Z4903,Z720,Z720⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5855,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2696 u100 100),Z6911,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z193 u100 100),Z3619,Z7849,(R Z193 u100 100)⟩,⟨Z950,Z5066,Z950,Z950⟩,⟨(R Z2029 u111 111),Z6198,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2883 u24 24),Z7044,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3848,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5277 u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2224 108),Z6695,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4614 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1413 32),(R Z5409 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2518 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z7395,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,Z7717,(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4934,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1837 36),Z5995,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2745 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z980,(R Z5087 u86 86),Z980,Z980⟩,⟨(R u112 Z2076 112),Z6338,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2912,(R (R Z7091 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R u90 Z1267 90),Z5300,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,Z6728,Z2326,Z2326⟩,⟨(R Z3096 u44 44),Z7239,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4761,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1470 u31 31),Z5491,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),Z6833,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3237 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,Z7791,(R u1 Z100 1)⟩,⟨(R u79 Z785 79),Z4965,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,Z6034,Z1911,Z1911⟩,⟨(R Z2800 u102 102),Z6989,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3733,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1019 u88 88),(R Z5163 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2133 u97 97),Z6414,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2961,Z7150,Z2961,Z2961⟩⟩,⟨⟨Z455,(R Z4125 u86 86),Z455,Z455⟩,⟨(R u90 Z1331 90),(R (R Z5343 u86 86) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2358,Z6747,Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z7270,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4792 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z5789 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6865,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7520 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3557,Z7816,(R u36 Z148 36)⟩,⟨(R Z885 u26 26),Z5035,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z6111,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z7019,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1075,(R Z5202 u86 86),Z1075,Z1075⟩,⟨(R u98 Z2171 98),Z6598,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3002,Z7176,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),(R Z4334 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1375,(R (R Z5387 u86 86) u102 102),Z1375,Z1375⟩,⟨(R u112 Z2387 112),(R (R Z6765 u24 24) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3194,Z7292,Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4875 u102 102),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5815 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6892,Z2656,Z2656⟩,⟨Z3319,(R (R Z7550 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z7674,(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4914,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1774 36),Z5872,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2700,Z6916,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z961,Z5071,Z961,Z961⟩,⟨Z2034,Z6207,Z2034,Z2034⟩,⟨Z2888,Z7049,Z2888,Z2888⟩⟩,⟨⟨Z383,Z3860,Z383,Z383⟩,⟨Z1171,(R Z5283 u102 102),Z1171,Z1171⟩,⟨(R u108 Z2271 108),Z6713,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3057 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4738,Z567,Z567⟩,⟨(R u90 Z1424 90),(R Z5416 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3222,(R (R Z7403 u24 24) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,Z7727,(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R Z4939 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6006,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2767,(R (R Z6955 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨Z261,Z3701,Z261,Z261⟩,⟨Z990,Z5101,Z990,Z990⟩,⟨Z2087,(R (R Z6358 u24 24) u88 88),Z2087,Z2087⟩,⟨(R u49 Z2926 49),Z7116,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3884,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1316 90),Z5305,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2341,Z6733,Z2341,Z2341⟩,⟨(R u108 Z3107 108),Z7244,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4775 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1479,(R Z5618 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2568 113),Z6838,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3244 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,Z7795,(R u65 Z115 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4989,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6046 u24 24) u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7003,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3742,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1023,Z5175,Z1023,Z1023⟩,⟨Z2142,Z6507,Z2142,Z2142⟩,⟨Z2977,Z7155,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),(R Z4154 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1337 90),(R Z5349 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2368,Z6751,Z2368,Z2368⟩,⟨(R u127 Z3152 127),Z7275,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4806,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,(R Z5794 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2622 113),Z6871,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7535 u24 24) u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3575,Z7822,(R u36 Z159 36)⟩,⟨(R Z889 u26 26),Z5040,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2004,Z6135,Z2004,Z2004⟩,⟨(R u127 Z2847 127),Z7024,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1084,(R Z5207 u86 86),Z1084,Z1084⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6619,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨Z3008,Z7185,Z3008,Z3008⟩⟩,⟨⟨Z512,Z4365,Z512,Z512⟩,⟨Z1388,(R Z5391 u86 86),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6776,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R (R Z7316 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z697,Z4882,Z697,Z697⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5823,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u36 Z2666 36),Z6897,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3324,(R (R Z7555 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z7686,(R u65 Z28 65)⟩,⟨(R u15 Z731 15),Z4922,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1811,Z5958,Z1811,Z1811⟩,⟨(R u113 Z2727 113),Z6929,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z967,(R Z5076 u86 86),Z967,Z967⟩,⟨(R u36 Z2042 36),Z6223,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2899,(R (R Z7054 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z394,Z3866,Z394,Z394⟩,⟨(R Z1180 u88 88),Z5290,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R Z6717 u24 24) u88 88),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3068,Z7220,Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),Z4745,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1435 90),(R Z5474 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2533 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,(R (R Z7408 u24 24) u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,Z7772,(R u65 Z67 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4946 u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1874,Z6018,Z1874,Z1874⟩,⟨Z2774,Z6964,Z2774,Z2774⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z999,Z5131,Z999,Z999⟩,⟨Z2107,(R (R Z6378 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z7141,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1321 90),Z5312,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2345 u111 111),Z6737,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 Z3114 108),Z7261,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4779,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z5625,Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6854,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3250 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,Z7804,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5022 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,Z6067,Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z7008,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3749,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1046,Z5190,Z1046,Z1046⟩,⟨(R (R Z2157 u34 34) u44 44),Z6578,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z2989 u26 26),Z7160,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4246,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1341,(R Z5356 u86 86),Z1341,Z1341⟩,⟨(R Z2372 u48 48),Z6756,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3163 127),Z7280,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,Z4836,Z677,Z677⟩,⟨(R u32 Z1516 32),(R Z5799 u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2633 113),Z6879,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z173,Z3591,Z7831,Z173⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z2010,Z6143,Z2010,Z2010⟩,⟨Z2855,Z7032,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3827,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1094,(R Z5238 u102 102),Z1094,Z1094⟩,⟨(R Z2210 u44 44),Z6643,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z7193,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z530 15),(R Z4478 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,(R Z5398 u86 86),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6780,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3203,Z7350,Z3203,Z3203⟩⟩,⟨⟨Z708,Z4888,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5836,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z6901,Z2680,Z2680⟩,⟨Z3328,(R (R Z7563 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3418,Z7708,Z35⟩,⟨(R u15 Z739 15),Z4929,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5970,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),Z6943,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z973,(R Z5082 u86 86),Z973,Z973⟩,⟨(R Z2054 u48 48),Z6314,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2908 u88 88),(R (R Z7086 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z3875,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1260 u26 26),Z5295,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z6723,Z2295,Z2295⟩,⟨Z3086,Z7231,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z595 108),(R Z4752 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R Z5480 u102 102),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6825,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3232 63),Z7459,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z7781,Z88⟩,⟨(R u32 (R u15 Z761 15) 32),Z4953,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨Z2778,Z6978,Z2778,Z2778⟩⟩,⟨⟨Z272,Z3719,Z272,Z272⟩,⟨Z1011,(R Z5158 u102 102),Z1011,Z1011⟩,⟨Z2115,(R (R Z6391 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z7145,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4014 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1326 90),(R Z5321 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2354,Z6742,Z2354,Z2354⟩,⟨Z3119,Z7265,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),(R Z4784 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5641,Z1495,Z1495⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6860,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u127 Z3256 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z7812,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5027 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z6079,Z1939,Z1939⟩,⟨(R u63 Z2823 63),Z7013,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3769,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1070 u86 86),(R Z5196 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6590,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u90 Z2995 90),Z7170,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4302 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1366 u31 31),(R (R Z5382 u86 86) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 Z2378 112),Z6761,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3175,Z7288,Z3175,Z3175⟩⟩,⟨⟨Z689,(R Z4870 u102 102),Z689,Z689⟩,⟨Z1536,(R Z5804 u102 102),Z1536,Z1536⟩,⟨Z2645,Z6883,Z2645,Z2645⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7545 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3615,Z7839,(R Z189 u100 100)⟩,⟨Z940,(R Z5057 u86 86),Z940,Z940⟩,⟨(R Z2024 u111 111),Z6159,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2871,Z7036,Z2871,Z2871⟩⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨(R u108 Z2217 108),Z6663,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3025 63),Z7199,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4598 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 Z1401 32),(R Z5403 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6791,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3212,Z7379,Z3212,Z3212⟩⟩,⟨⟨Z715,Z4893,Z715,Z715⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5844,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2688,Z6906,Z2688,Z2688⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31181 ok31181)
