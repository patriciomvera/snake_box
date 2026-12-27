import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s36594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8657969217) (lf 6051198663690790535176) (lf 90117)) (node (lf 8191210140627507527822) (lf 918841538044854318) (lf 1098968476817063972) (lf 8191210140627507527822)) (node (lf 106115557187741) (lf 864790088797028396) (lf 106115557187741) (lf 106115557187741)) (node (lf 1008927827197264028) (lf 1004400583371014164) (lf 1008927827197264028) (lf 1008927827197264028))) (node (node (lf 11476770955) (lf 3195187) (lf 945830694042075144) (lf 11476770955)) (node (lf 57727112224777) (lf 1080977173353726030) (lf 828755794488393770) (lf 57727112224777)) (node (lf 7047094343) (lf 1008926174976098350) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266164902) (lf 860290894061338662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3318163) (lf 1044912086343778316) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 1008923973939544080) (lf 8560235107285029503032) (lf 8929043885775664726162)) (node (lf 131405532717199) (lf 927853679062138956) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 972882535221231672) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 878301993364799516) (lf 9002902902068126203924) (lf 12550627475)) (node (lf 135801968418983) (lf 105557411594280) (lf 9003056051943247773766) (lf 135801968418983)) (node (lf 65426781003847) (lf 846751503112175624) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 111057050402890) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7969732104954111623176) (lf 1597579)) (node (lf 352291) (lf 837769597188259894) (lf 9002983975657512042532) (lf 352291)) (node (lf 1564859) (lf 123157785034796) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 945860935041040404) (lf 876645) (lf 876645))) (node (node (lf 112709673787531) (lf 3375425) (lf 6272631652368769122316) (lf 112709673787531)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 8117540263416377835562) (lf 129205167055019)) (node (lf 12101532535098593280008) (lf 9150503893848021368884) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7449960491) (lf 1099000915765919782) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981059645553156100) (lf 3277173) (lf 8117540246923703418892) (lf 10182981059645553156100)) (node (lf 64325524332597) (lf 927827290380140572) (lf 7748542341442337062972) (lf 64325524332597)) (node (lf 7583965201) (lf 8043744299713359953998) (lf 7583965201) (lf 7583965201)) (node (lf 13724918087124272316468) (lf 972882535489667132) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85837127663781805736280084) (lf 4496654376) (lf 6567788577942053109796) (lf 85837127663781805736280084)) (node (lf 66524279119913) (lf 837768490630152232) (lf 8560262143176444936274) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 972852292678778888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 118753631862864) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11074084997) (lf 3326229) (lf 801715505831755784) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 123158390063162) (lf 7305739406784581795878) (lf 88255274414894044026257412)) (node (lf 565315) (lf 123159127375916) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1004396186398179364) (lf 1925315) (lf 1925315))) (node (node (lf 5301985295) (lf 3162443) (lf 7969741114352389636108) (lf 5301985295)) (node (lf 11745452199) (lf 819734300642836496) (lf 990889780731052082) (lf 11745452199)) (node (lf 120410416439435) (lf 837769591886659638) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112397) (lf 860288695843356722) (lf 16175112397) (lf 16175112397))) (node (node (lf 14429642887) (lf 3408255) (lf 6789149498030877360148) (lf 14429642887)) (node (lf 134702322573477) (lf 6863008536317934354460) (lf 1098987168514752580) (lf 134702322573477)) (node (lf 120410953375891) (lf 1080987070233444438) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 12818448452) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 15033983016) (lf 7969759141945038684196) (lf 121506572181645)) (node (lf 33539064487979) (lf 102260219002920) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 860280996711710732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007229) (lf 1044950575089516626) (lf 2007229) (lf 2007229)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 9002857859474782650376) (lf 13355901063)) (node (lf 100617059360903) (lf 927853686511222860) (lf 7969885243834116915238) (lf 100617059360903)) (node (lf 56630687948871) (lf 7527082325669036064814) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007269) (lf 122606553006116) (lf 2007269) (lf 2007269))) (node (node (lf 10035389081661512712200) (lf 3277139) (lf 7969822179145682452492) (lf 10035389081661512712200)) (node (lf 131954281660560) (lf 6715425569931664982032) (lf 972878680487919672) (lf 131954281660560)) (node (lf 51132458639373) (lf 1008918479199895610) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 1044932977064927282) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139169) (lf 927831143100301328) (lf 828743699860488212) (lf 14564139169)) (node (lf 9002857884217955877012) (lf 1008918477186629660) (lf 990910671452045380) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 115461539487826) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 134148203995204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 778255) (lf 113260637044780) (lf 828752496758816804) (lf 778255)) (node (lf 9224227824150619963546) (lf 981902372551442472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1098999263142862940) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105537) (lf 666607517010395144) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 963877534318641198) (lf 9002902910864219226148) (lf 1319069)) (node (lf 12685107357) (lf 123157382332460) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1004406080929234964) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3326259) (lf 1098953083654373384) (lf 11476885643)) (node (lf 1400875) (lf 119859854393428) (lf 9002839863767970807850) (lf 1400875)) (node (lf 7047012361) (lf 7527091336166825705524) (lf 7047012361) (lf 7047012361)) (node (lf 7584161833) (lf 1004411579695415334) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161207443) (lf 3309923) (lf 909804095912099852) (lf 14161207443)) (node (lf 33538930286643) (lf 810733698323644444) (lf 9002983986652628320312) (lf 33538930286643)) (node (lf 1071978770998050958) (lf 981896874993287244) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1044936275599810616) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373275) (lf 878307490923020316) (lf 1044916484390387732) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 117653515894824) (lf 1044946171204337738) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 122604673859592) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956054201) (lf 1004421477716131914) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1089541) (lf 3457291) (lf 6789149491433807593480) (lf 1089541)) (node (lf 1400995) (lf 107214598209590) (lf 6567806593440074252326) (lf 1400995)) (node (lf 11806208975238779568160) (lf 963875879145439276) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 990896931314827284) (lf 942187) (lf 942187))) (node (node (lf 112710479126669) (lf 3506497) (lf 738667309266403340) (lf 112710479126669)) (node (lf 1053944578863022218) (lf 1117024662070427760) (lf 7969822200036403380274) (lf 1053944578863022218)) (node (lf 58829040082955) (lf 963869282075836468) (lf 58829040082955) (lf 58829040082955)) (node (lf 2056427) (lf 105014769516586) (lf 2056427) (lf 2056427))) (node (node (lf 12147990677) (lf 3375481) (lf 6567779561946705330196) (lf 12147990677)) (node (lf 33538661720085) (lf 123155771654172) (lf 1044938474622943292) (lf 33538661720085)) (node (lf 47834460741651) (lf 8855419053356566134862) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087123332661300) (lf 1004423675799896124) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 86322065875085) (lf 100066497314856) (lf 7305658340891777351716) (lf 86322065875085)) (node (lf 106115288719541) (lf 123157382332456) (lf 9003056058540317540434) (lf 106115288719541)) (node (lf 8120901719) (lf 1044940126038065160) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 122610311200848) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 738671712145571973) (lf 3490077) (lf 7305739390291907379208) (lf 738671712145571973)) (node (lf 1026919682161262724) (lf 927847087293972544) (lf 8560118003799113007142) (lf 1026919682161262724)) (node (lf 1630403) (lf 131948912214060) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1004403882979688484) (lf 1597603) (lf 1597603))) (node (node (lf 13892722831) (lf 3342667) (lf 6936741460621285212172) (lf 13892722831)) (node (lf 16040452263) (lf 123154966315024) (lf 8117540267814424346674) (lf 16040452263)) (node (lf 8634058123378647646346) (lf 9150449851752004452406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1004406082942500914) (lf 1957999) (lf 1957999))) (node (node (lf 14563860629) (lf 95668450910254) (lf 9002758786880050085908) (lf 14563860629)) (node (lf 134702859493557) (lf 7527109337371195686940) (lf 990902974870536260) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 1117015867520909402) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 115455096930372) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117288054694580748428) (lf 95668450738220) (lf 6789203550022498926628) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 123158187737128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 846753702135431180) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 1098993765584724050) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2751602697) (lf 3162411) (lf 945830694041976840) (lf 2751602697)) (node (lf 1035927981531652258) (lf 981896882039767116) (lf 990883183661285414) (lf 1035927981531652258)) (node (lf 118211393151111) (lf 819750795330633774) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 1004421475165995044) (lf 7047274567) (lf 7047274567))) (node (node (lf 88520417976457) (lf 3359063) (lf 7453331359479384997900) (lf 88520417976457)) (node (lf 32439284424723) (lf 1008905282241593360) (lf 7748524324844804292664) (lf 32439284424723)) (node (lf 121509793849485) (lf 1116994970223018042) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657395039200723048) (lf 860290895269298232) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 972878685320429716) (lf 123156242235408) (lf 9002839851673342902292) (lf 972878685320429716)) (node (lf 31339772796951) (lf 8855364982673246896156) (lf 1098999263142838340) (lf 31339772796951)) (node (lf 64327403610181) (lf 134153237332063) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 122608834707526) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319055) (lf 117658683621420) (lf 9002839860469435924516) (lf 1319055)) (node (lf 35738222026797) (lf 136354475212840) (lf 35738222026797) (lf 35738222026797)) (node (lf 51132995575837) (lf 990896930777956364) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 1099005867393450088) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 17248952545) (lf 9002677715489687502856) (lf 1335429)) (node (lf 1319057) (lf 1080971124630487086) (lf 1044925280483409956) (lf 1319057)) (node (lf 12685058205) (lf 918834384642424876) (lf 12685058205) (lf 12685058205)) (node (lf 1827023) (lf 891817739512496148) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3178809) (lf 9003001974662858768392) (lf 1155085)) (node (lf 58827831877675) (lf 136352529055828) (lf 8560136020396645777450) (lf 58827831877675)) (node (lf 7047159877) (lf 7084387492795500675124) (lf 7047159877) (lf 7047159877)) (node (lf 136905372803301) (lf 945860936248999974) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 8560199054298754662412) (lf 7748434236364146507923)) (node (lf 33538661834789) (lf 1080949679992406044) (lf 909830483788464188) (lf 33538661834789)) (node (lf 62127843434573) (lf 9150548943038434689100) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 105015977476156) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143888187405) (lf 107212853379100) (lf 8560235087493820203028) (lf 18143888187405)) (node (lf 35737953558581) (lf 136347495268392) (lf 972892974139195472) (lf 35737953558581)) (node (lf 135804250415255) (lf 1004413776705437704) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 1044957722653294666) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 8560036922513145774088) (lf 1409392645)) (node (lf 24741763391493) (lf 1116999922186387510) (lf 8117333095634495160358) (lf 24741763391493)) (node (lf 11806492703664705568800) (lf 927853678659469356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1044916484390510612) (lf 1990885) (lf 1990885))) (node (node (lf 918813498284261508) (lf 3227973) (lf 8560027917512914272268) (lf 918813498284261508)) (node (lf 33538124898317) (lf 6715317483540607893520) (lf 7969840214434912895026) (lf 33538124898317)) (node (lf 99740291233316286277107722) (lf 1116991671688134708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 105014769614890) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 3473785) (lf 7305649324896429572116) (lf 5838921751)) (node (lf 103916265447603) (lf 6862972507520915324956) (lf 8560262131081817030716) (lf 103916265447603)) (node (lf 63228026216531) (lf 123159932780628) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114357) (lf 1099000917242314812) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230797) (lf 107215269134376) (lf 8117315080136474017828) (lf 121506572230797)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272279) (lf 1098953083654496264) (lf 15101272279) (lf 15101272279)) (node (lf 2056413) (lf 134153237332048) (lf 2056413) (lf 2056413)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 8560117987306438590472) (lf 4765048839)) (node (lf 25841275035655) (lf 963877535526600768) (lf 8560136018197622521894) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 123159932780588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 90166329376804) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892706439) (lf 3359055) (lf 7969759128750899150860) (lf 13892706439)) (node (lf 12953444497) (lf 837748699420786704) (lf 846777890384609336) (lf 12953444497)) (node (lf 51132727140427) (lf 1116992771199762486) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194347) (lf 1004411580500721714) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805747849) (lf 89619861700624) (lf 6936777493816350752788) (lf 10805747849)) (node (lf 103915996881045) (lf 7527136358968959959068) (lf 118753162035268) (lf 103915996881045)) (node (lf 48933972369477) (lf 105013293342740) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150697582724241866934) (lf 122610042732612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414157133615890572) (lf 98960543219756) (lf 801730898994544676) (lf 8117414157133615890572)) (node (lf 103916399583387) (lf 1080976068271767592) (lf 103916399583387) (lf 103916399583387)) (node (lf 120410684874907) (lf 122604942295052) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 1044953867785855064) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79174032212100) (lf 3457325) (lf 1098953083654275080) (lf 79174032212100)) (node (lf 31338833174565) (lf 1080976073842098252) (lf 9002956955159259398182) (lf 31338833174565)) (node (lf 1035941177349128326) (lf 9150449847353957941294) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 1044957720103157796) (lf 16577798375) (lf 16577798375))) (node (node (lf 720655664502898824) (lf 3359067) (lf 8117414146134136815628) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 918813494458548240) (lf 909828285167910968) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1008919579114192960) (lf 1695823) (lf 1695823)) (node (lf 1657395039200673872) (lf 122607895085112) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1269787) (lf 1116999919636250640) (lf 9002857866071852417044) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 1008923974744850460) (lf 945864778902536262) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 860277697908342792) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 1004421477447696454) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269903) (lf 15033983020) (lf 8560136017098110894116) (lf 1269903)) (node (lf 33539064438813) (lf 837765192095219756) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 1044957718492545036) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 6272523563778688778248) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 6936714436824497684488) (lf 1335431)) (node (lf 15100813457) (lf 107214463991860) (lf 8560235096289913225252) (lf 15100813457)) (node (lf 516155) (lf 1116992771199516716) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 1004413777510744084) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42334217805837) (lf 3473723) (lf 666609716033650700) (lf 42334217805837)) (node (lf 90068884532267570048622626) (lf 1117010368419266646) (lf 1044928579018194986) (lf 90068884532267570048622626)) (node (lf 5973352457) (lf 1008911881727377460) (lf 5973352457) (lf 5973352457)) (node (lf 136355080093924) (lf 990896932522786854) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10182981046450943836164) (lf 3482023) (lf 990868890010124300) (lf 10182981046450943836164)) (node (lf 64324987412517) (lf 819740897712635932) (lf 1098981670956597308) (lf 64324987412517)) (node (lf 62127843434513) (lf 9150666036628746534988) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 105015977574460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51129237020685) (lf 123158389817372) (lf 8560280123490093989908) (lf 51129237020685)) (node (lf 66524816023607) (lf 864786790262095912) (lf 1098997064119550032) (lf 66524816023607)) (node (lf 9076798002144061571270) (lf 945860934235734024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 115461539381328) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 765686708812726280) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 927843788759089210) (lf 6936777503711955402790) (lf 88253503491431971867082756)) (node (lf 12953526433) (lf 123158993141804) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3162439) (lf 6789149493632830849036) (lf 1171471)) (node (lf 1433647) (lf 702640712344371216) (lf 1044932977064706098) (lf 1433647)) (node (lf 113813212455051) (lf 9150566944242804670516) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974507) (lf 990896932791222314) (lf 1974507) (lf 1974507))) (node (node (lf 1761431) (lf 3219847) (lf 8117306064141126238228) (lf 1761431)) (node (lf 103915996995749) (lf 7084360458003596869660) (lf 108857020432452) (lf 103915996995749)) (node (lf 102158438002440724053245970) (lf 1117024657037197396) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 111063492804676) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638221) (lf 13086916648) (lf 6936741473815424745508) (lf 103914654638221)) (node (lf 16711622837) (lf 123157516566568) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1004384090159480844) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 972892974609006674) (lf 2105565) (lf 2105565)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 846751502105542664) (lf 13355786375)) (node (lf 56628540203047) (lf 123158390112320) (lf 972868784883269670) (lf 56628540203047)) (node (lf 5302181895) (lf 1117024657037197356) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 909832139095752740) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 3490127) (lf 801717704855011340) (lf 44531361882121)) (node (lf 12886327440) (lf 1080943082922672144) (lf 891813885987291192) (lf 12886327440)) (node (lf 51132458688525) (lf 7527136375461634375738) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 1004418177570586674) (lf 16040943823) (lf 16040943823))) (node (node (lf 14563844233) (lf 864780748316999696) (lf 7969795161945964691476) (lf 14563844233)) (node (lf 6936804533563976614036) (lf 7600977378459460927516) (lf 972892974139195460) (lf 6936804533563976614036)) (node (lf 64327672045651) (lf 105015709261880) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 127556167467076) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778273) (lf 102259078152236) (lf 9002812838871671652388) (lf 778273)) (node (lf 138001260044443) (lf 119852807913512) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 909832137485139980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 1099000919121363032) (lf 909407) (lf 909407)))) (node (node (node (lf 5033517067) (lf 3457327) (lf 8560181037701221892104) (lf 5033517067)) (node (lf 57728185999399) (lf 981897979403911246) (lf 8560280133385698639910) (lf 57728185999399)) (node (lf 5973270597) (lf 981880382318870574) (lf 5973270597) (lf 5973270597)) (node (lf 16040911015) (lf 860285396503117862) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 3539291) (lf 76971183210508) (lf 3422740499)) (node (lf 100617462112403) (lf 8043708236831480463376) (lf 990893079265935416) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 1008923977160769600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952553) (lf 101161445752888) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537361555) (lf 783715955829489692) (lf 972858889278619668) (lf 10537361555)) (node (lf 101717107859607) (lf 95660598984744) (lf 7969939304621831503942) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 860285394489851912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283625) (lf 1044957722384859206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564823) (lf 819750800632234030) (lf 945846087204765732) (lf 1564823)) (node (lf 33538661785629) (lf 123156979630124) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305037) (lf 1004392886789505044) (lf 15101305037) (lf 15101305037)) (node (lf 1827007) (lf 630578719991365640) (lf 1827007) (lf 1827007)))))) (node (node (node (node (node (lf 155653) (lf 2105593) (lf 6124985639985762959368) (lf 155653)) (node (lf 2214830097) (lf 927848737299611694) (lf 891802891542118436) (lf 2214830097)) (node (lf 12953559227) (lf 918833285130780716) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1004403881905946644) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3227955) (lf 972852292208951304) (lf 13624254603)) (node (lf 57728185999369) (lf 1117005968225271886) (lf 828755795293700138) (lf 57728185999369)) (node (lf 5436399625) (lf 1117015864568119342) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 105014501081126) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3514795) (lf 891789697402585100) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 1008926172962832400) (lf 9002956965054864048184) (lf 8929061900174174208146)) (node (lf 131405532684431) (lf 7896134317226884448332) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 1004421476508172344) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 837759151358033948) (lf 7969903248337021779988) (lf 14698111123)) (node (lf 135801968320663) (lf 112155286667304) (lf 945866977925791818) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1004406080123928584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641107641) (lf 122609103142986) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 3326211) (lf 8560027915313891016712) (lf 1335443)) (node (lf 417827) (lf 927841589735833654) (lf 8560280132286187012132) (lf 417827)) (node (lf 1564855) (lf 1116994970222805036) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 945837291984273428) (lf 942181) (lf 942181))) (node (node (lf 112710479093899) (lf 3408193) (lf 6567779557548658819084) (lf 112710479093899)) (node (lf 837765199679471754) (lf 131956429054064) (lf 8560280135584721895466) (lf 837765199679471754)) (node (lf 1663051) (lf 927840484922605620) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 860285396771553322) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537312403) (lf 3309941) (lf 8560262104693537964044) (lf 10537312403)) (node (lf 31339638464533) (lf 85767544471580) (lf 7969903270327254335548) (lf 31339638464533)) (node (lf 1728595) (lf 1008923978100293710) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272185396) (lf 1004421476776607804) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 85837127663781805736280076) (lf 95668450738216) (lf 6789149506826970382372) (lf 85837127663781805736280076)) (node (lf 66524816023593) (lf 864790088797028392) (lf 9002984000946279481426) (lf 66524816023593)) (node (lf 1777753) (lf 1004421473286946824) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 122610042732624) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 8560090965708674318344) (lf 10000375941)) (node (lf 98967120789636) (lf 1116994973108994106) (lf 828753596270444582) (lf 98967120789636)) (node (lf 581699) (lf 117653516222508) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 860285396368900132) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 3244363) (lf 8560036924712169029644) (lf 9731956875)) (node (lf 11745452175) (lf 864770297587630096) (lf 1044932977064804402) (lf 11745452175)) (node (lf 8634058124478226456770) (lf 7527136373262611120182) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974477) (lf 1004403883919212594) (lf 1974477) (lf 1974477))) (node (node (lf 14429905047) (lf 3441023) (lf 747678906567671828) (lf 14429905047)) (node (lf 134702322573461) (lf 7527091322972686172188) (lf 111056043720772) (lf 134702322573461)) (node (lf 133605092909203) (lf 1117015867252473942) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 6375997508) (lf 16712130775) (lf 16712130775))) (node (node (lf 121508719730837) (lf 131954482479144) (lf 8117333094534983532580) (lf 121508719730837)) (node (lf 67624059232299) (lf 1116994970222805032) (lf 67624059232299) (lf 67624059232299)) (node (lf 104576584825607806998102042) (lf 860285394758287372) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443482301) (lf 1044950569250971730) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 891787497708224520) (lf 13356032135)) (node (lf 127005875364007) (lf 112155823800355) (lf 8560181054193896308774) (lf 127005875364007)) (node (lf 47834057990151) (lf 810743596075876398) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876133) (lf 945860936114782244) (lf 1876133) (lf 1876133))) (node (node (lf 79724190736521) (lf 3293523) (lf 8560117989505461846028) (lf 79724190736521)) (node (lf 16107700368) (lf 7527082309176361648144) (lf 1044936275599589432) (lf 16107700368)) (node (lf 12249052440094493458500) (lf 1008919578711539770) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8855513644349823500462) (lf 1044957721042681906) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139145) (lf 107212048072720) (lf 828743700665794580) (lf 14564139145)) (node (lf 9002857885867424645268) (lf 8855355975473992138780) (lf 1044953867785797700) (lf 9002857885867424645268)) (node (lf 51133264076869) (lf 118760074371160) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 134155384815684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614215221262) (lf 113262784528428) (lf 7969822192339821985828) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 123159664312360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 945832893937762316) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 1099000919389798492) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 17249018097) (lf 7748299118475156291592) (lf 1106053)) (node (lf 10805813393) (lf 123156980588590) (lf 7969903257133114802212) (lf 10805813393)) (node (lf 106115557138589) (lf 1116991671687872556) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843423) (lf 105013293121556) (lf 1843423) (lf 1843423))) (node (node (lf 13624369291) (lf 3359031) (lf 8117513223126915891208) (lf 13624369291)) (node (lf 32438747504683) (lf 15033720916) (lf 846770192997908522) (lf 32438747504683)) (node (lf 5973352517) (lf 819754093865517108) (lf 5973352517) (lf 5973352517)) (node (lf 8121032745) (lf 105014501179430) (lf 8121032745) (lf 8121032745))) (node (node (lf 12013756563) (lf 3342691) (lf 7748542315054057996300) (lf 12013756563)) (node (lf 31339638579237) (lf 837755296490520604) (lf 8560280143281303289912) (lf 31339638579237)) (node (lf 1071978770998018190) (lf 123158993207372) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1044957721445335096) (lf 16443662547) (lf 16443662547))) (node (node (lf 8043618171440365453450) (lf 918823944650850332) (lf 1098959680724140052) (lf 8043618171440365453450)) (node (lf 9076653869361651826838) (lf 119852807585832) (lf 1098989367538090058) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 891817738707189768) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 990902981514461258) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 872488965) (lf 3244301) (lf 6936723444023752441864) (lf 872488965)) (node (lf 1466531) (lf 123157517459510) (lf 6789167522324991524902) (lf 1466531)) (node (lf 11806492703664705601592) (lf 981890277923356716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093893) (lf 3522881) (lf 738667310071709708) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 702640709391581200) (lf 8560118010396182773810) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 981883680853753908) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925323) (lf 93464864260138) (lf 1925323) (lf 1925323))) (node (node (lf 12147925125) (lf 3408249) (lf 6789140490831622602772) (lf 12147925125)) (node (lf 64325524299813) (lf 1080949679992438812) (lf 1098981670956695612) (lf 64325524299813)) (node (lf 63228026200147) (lf 1080987069696573518) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 1044940129527726140) (lf 16712114419) (lf 16712114419))) (node (node (lf 103914386186389) (lf 107214597963816) (lf 747687703466000420) (lf 103914386186389)) (node (lf 12416639157) (lf 1080962874132037672) (lf 8560280160873489334360) (lf 12416639157)) (node (lf 8120901717) (lf 1044909887320743944) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 127556167467088) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3522845) (lf 828737103596027912) (lf 1105927)) (node (lf 1026919682161262724) (lf 927848738507571264) (lf 846767993974652966) (lf 1026919682161262724)) (node (lf 1663171) (lf 136347495596076) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 860290893927120932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3391821) (lf 765688907030675468) (lf 11745222795)) (node (lf 16040452239) (lf 1116971880478474256) (lf 9002983983354093436978) (lf 16040452239)) (node (lf 8634058124478159274122) (lf 1008918478931460150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 105015306387506) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416376969) (lf 734172510832263184) (lf 6936741465019331723284) (lf 12416376969)) (node (lf 101716973625493) (lf 837755298235498524) (lf 1044946171204288580) (lf 101716973625493)) (node (lf 1089990970752647314) (lf 1117024664016584816) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 122609640030276) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615939732) (lf 95662008287276) (lf 6936777502612443775012) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 1080969471201902632) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 1004406080392364044) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1099000918718709842) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9740061023700435124228) (lf 3244331) (lf 972852292208853000) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 123158993854540) (lf 1044926379995037734) (lf 1035923583015338118)) (node (lf 127007486173319) (lf 1008906383766503470) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274535) (lf 990896932388569124) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940489) (lf 3424599) (lf 846753701128798220) (lf 9731940489)) (node (lf 63225878470707) (lf 9150395787665754980368) (lf 7969885253729721565240) (lf 63225878470707)) (node (lf 13758980237) (lf 1008923976758116410) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662138960) (lf 1004406083345154104) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 972878684649324680) (lf 123158389719056) (lf 846758099175309332) (lf 972878684649324680)) (node (lf 30239992635415) (lf 981870486714220572) (lf 1099005860212703300) (lf 30239992635415)) (node (lf 48933972254741) (lf 1004379691844468744) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 945864779774967878) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1564833) (lf 119857706909740) (lf 846766894463025188) (lf 1564833)) (node (lf 35738222026781) (lf 1117024657037197352) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567303803656110156) (lf 990868890211549196) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 2056415) (lf 5460866824533992112136) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 6125057697579801018376) (lf 1597573)) (node (lf 1581217) (lf 1116988376039227438) (lf 1098968476817162276) (lf 1581217)) (node (lf 864795044787683484) (lf 100061195714604) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345474265) (lf 891794096455729172) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957921293) (lf 3277113) (lf 9003056017858387312648) (lf 24740957921293)) (node (lf 32438747488267) (lf 123159664943190) (lf 891806189405896746) (lf 32438747488267)) (node (lf 5973254153) (lf 837768492375031860) (lf 5973254153) (lf 5973254153)) (node (lf 1117024664621465828) (lf 1004418176765280294) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3408241) (lf 9002920912068589207564) (lf 1220629)) (node (lf 33538661834773) (lf 1116978477548240924) (lf 103359462277180) (lf 33538661834773)) (node (lf 44535523155985) (lf 1008926176989364300) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 122608163520572) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537319477269) (lf 963877533110681628) (lf 9002956945263654748180) (lf 33537319477269)) (node (lf 31339772813353) (lf 810743593928343592) (lf 1044950569250865232) (lf 31339772813353)) (node (lf 135804116164807) (lf 105012487913480) (lf 135804116164807) (lf 135804116164807)) (node (lf 9187586568371679461560) (lf 1098989372571549770) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 9002758780282980319240) (lf 2483134469)) (node (lf 55528357437477) (lf 864793393975787578) (lf 8560054953404329705510) (lf 55528357437477)) (node (lf 12953559225) (lf 112155823800364) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1044957719029415956) (lf 1876163) (lf 1876163))) (node (node (lf 918820095555379338) (lf 3260741) (lf 9002749775282748817420) (lf 918820095555379338)) (node (lf 33538124849165) (lf 7084252365015470014480) (lf 8560136024794692288562) (lf 33538124849165)) (node (lf 99740291233317385788735498) (lf 1008923976355463220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 93464864358442) (lf 16846250187) (lf 16846250187))) (node (node (lf 1237139) (lf 3506553) (lf 738671708118220820) (lf 1237139)) (node (lf 101716973740197) (lf 783712102706954268) (lf 9002983988851651575868) (lf 101716973740197)) (node (lf 50033618214931) (lf 1117012562409111636) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 108864469516356) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 112161125400616) (lf 8560036937906308562980) (lf 121508719730843)) (node (lf 16711622839) (lf 918834384642424872) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1099000913752653832) (lf 16711885015) (lf 16711885015)) (node (lf 2056381) (lf 134148203995216) (lf 2056381) (lf 2056381)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9002839845076273135624) (lf 9597689991)) (node (lf 30239321546759) (lf 981890282822516800) (lf 891803990382641190) (lf 30239321546759)) (node (lf 1630279) (lf 1117012562409111596) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 122606552907812) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892968591) (lf 3408207) (lf 8560054939110678544396) (lf 13892968591)) (node (lf 16174817455) (lf 864770297587662864) (lf 7969840217733447778360) (lf 16174817455)) (node (lf 44535388921869) (lf 1008923976489680950) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 1004413779524010034) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458901) (lf 783715955024183312) (lf 801722102096216084) (lf 12416458901)) (node (lf 134702859460773) (lf 864776895999770652) (lf 120952453726276) (lf 134702859460773)) (node (lf 64327403610195) (lf 105014367084580) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 120959097602116) (lf 2039929) (lf 2039929))) (node (node (lf 270363) (lf 100066497314860) (lf 7969795170742057713700) (lf 270363)) (node (lf 138001394393259) (lf 1117004865827602472) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 891817738975625228) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 1044957723592818776) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1138699) (lf 3359023) (lf 891787498379329544) (lf 1138699)) (node (lf 22542605918217) (lf 1117004870861127756) (lf 8117540261217354580006) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 918829987132964910) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1098983323445657636) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 3391835) (lf 8560136003903971360780) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 1008918476381323280) (lf 7969903268128231079992) (lf 92487031319405306755432466)) (node (lf 44535523139655) (lf 123158187900992) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 3959660571) (lf 89620666974236) (lf 909808493555908628) (lf 3959660571)) (node (lf 101717107957927) (lf 1008926173768138780) (lf 972886377069412422) (lf 101717107957927)) (node (lf 64327672045589) (lf 1004392885984198664) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456473) (lf 1004423676470984774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1564827) (lf 136350381572140) (lf 9002857874867945439268) (lf 1564827)) (node (lf 35738221977645) (lf 864786790262095916) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 1098983321835044876) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 6789032397843495747592) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 738665110243147784) (lf 1597575)) (node (lf 15101075617) (lf 981891933230809140) (lf 9002956954059747770404) (lf 15101075617)) (node (lf 516151) (lf 864793387331960876) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 105013293219860) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 7969660049559096819724) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 123159933378650) (lf 8560199070791429079082) (lf 90068884478223274941366282)) (node (lf 7047094281) (lf 9150449850652492824628) (lf 7047094281) (lf 7047094281)) (node (lf 136355549880550) (lf 1044940128051331110) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10182981059645553156114) (lf 3506545) (lf 1044912086343876620) (lf 10182981059645553156114)) (node (lf 64324987412501) (lf 837755296490553372) (lf 891816085681651772) (lf 64324987412501)) (node (lf 7583965261) (lf 963883575726997582) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 103360469008444) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 1080971123422527516) (lf 9003001981259928535060) (lf 51131384569877)) (node (lf 66524279136297) (lf 95663149137960) (lf 1044956066809086032) (lf 66524279136297)) (node (lf 8191327264458147414166) (lf 945830694914506760) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 115455096930384) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 8560054936911655288840) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 107214866645050) (lf 801731998506172454) (lf 88255274414894044227608610)) (node (lf 17248559289) (lf 1080976068271767596) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 860278799299035172) (lf 1892547) (lf 1892547))) (node (node (lf 3154255887) (lf 3375433) (lf 6936723446222775697420) (lf 3154255887)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 1098976173398458418) (lf 25841409253391)) (node (lf 129207314784459) (lf 1080987067951743028) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175161549) (lf 1044940128319766570) (lf 16175161549) (lf 16175161549))) (node (node (lf 12282159251) (lf 3416479) (lf 8560027921910960783380) (lf 12282159251)) (node (lf 103915996995733) (lf 7527082315773431414812) (lf 945864778902454340) (lf 103915996995733)) (node (lf 102158438020455122562727954) (lf 1008926177660452950) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 111057050353732) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506840682637) (lf 117660831105064) (lf 765702101170208804) (lf 121506840682637)) (node (lf 16711688377) (lf 1080963973643681832) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 860277698176778252) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105533) (lf 1004421478253002834) (lf 2105533) (lf 2105533)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 7969840191345168711688) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1080971125838446656) (lf 990883183661187110) (lf 88859811084653856798556166)) (node (lf 6912925767) (lf 6715425586424339398702) (lf 6912925767) (lf 6912925767)) (node (lf 1908965) (lf 1004413778584485924) (lf 1908965) (lf 1908965))) (node (node (lf 10035172900632860393480) (lf 3539279) (lf 828739301813977100) (lf 10035172900632860393480)) (node (lf 16107700398) (lf 1116971880478507024) (lf 909828284765208632) (lf 16107700398)) (node (lf 51132727140421) (lf 864793388674187322) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 972882534818578482) (lf 16040943791) (lf 16040943791))) (node (node (lf 14564139157) (lf 878307490117713936) (lf 8560090972305744085012) (lf 14564139157)) (node (lf 9002857885867424759972) (lf 918820091528314908) (lf 990907372917112900) (lf 9002857885867424759972)) (node (lf 51132995624981) (lf 105015977697340) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 127550328922180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 105564055535660) (lf 6936804524210208047140) (lf 221199)) (node (lf 7010609527555859234970) (lf 15033073704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 105012756348940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 1044956066809110620) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 80396297311661228071944203) (lf 3506479) (lf 9002902895471056437256) (lf 80396297311661228071944203)) (node (lf 57727112241161) (lf 981897981551394894) (lf 9003056034351061729318) (lf 57727112241161)) (node (lf 7047012421) (lf 123156979941422) (lf 7047012421) (lf 7047012421)) (node (lf 16577781959) (lf 1004400584578973734) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422773267) (lf 3195229) (lf 945832893065232396) (lf 3422773267)) (node (lf 133603213615283) (lf 1008919575892967440) (lf 1044936275599687736) (lf 133603213615283)) (node (lf 100949364644899552838074382) (lf 1080987068757049408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974505) (lf 122607895183416) (lf 1974505) (lf 1974505))) (node (node (lf 10537361547) (lf 878297595318222876) (lf 990873288056537108) (lf 10537361547)) (node (lf 135802102669479) (lf 98959536521256) (lf 8560235114981610897478) (lf 135802102669479)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 1098987168514957382) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1826967) (lf 837765199141748782) (lf 972867685371641892) (lf 1826967)) (node (lf 11658630518499585720364) (lf 1116988373152940076) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 123709890863261) (lf 860278798225293332) (lf 123709890863261) (lf 123709890863261)) (node (lf 9445859000902036996286) (lf 7969624018563054534664) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 155655) (lf 2105585) (lf 6936642379230459625480) (lf 155655)) (node (lf 4362346525) (lf 95663149309998) (lf 7969885242734605287460) (lf 4362346525)) (node (lf 103916399665309) (lf 98961684070444) (lf 103916399665309) (lf 103916399665309)) (node (lf 778331) (lf 860290892853379092) (lf 778331) (lf 778331))) (node (node (lf 11476787339) (lf 3277107) (lf 990866690986868744) (lf 11476787339)) (node (lf 10920940896786378440712) (lf 1117005970372755534) (lf 7969822195638356869162) (lf 10920940896786378440712)) (node (lf 7047159879) (lf 6863008549512073887796) (lf 7047159879) (lf 7047159879)) (node (lf 8121098345) (lf 91265841004582) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161191059) (lf 3162467) (lf 7969885229540465754124) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 1080987065535823888) (lf 8117540271112959230008) (lf 8929061901273685835922)) (node (lf 1071978770998051014) (lf 1008919579919499340) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 990896933730746424) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550627467) (lf 878304192388087836) (lf 945837291111841812) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 113254932512808) (lf 972888576092667978) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 105012487815176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185305) (lf 1004418179181199434) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1597587) (lf 3482023) (lf 9002749773083725561864) (lf 1597587)) (node (lf 1351843) (lf 927848737836482614) (lf 9003001990056021557284) (lf 1351843)) (node (lf 1564847) (lf 918839882200645676) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1004418175557320724) (lf 827459) (lf 827459))) (node (node (lf 86321394720901) (lf 3440961) (lf 6789140486433576091660) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 131956429316208) (lf 6936804531906789441586) (lf 1053944579064422562)) (node (lf 50033081294923) (lf 1008919578308886580) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 860290894329774122) (lf 7181262891) (lf 7181262891))) (node (node (lf 12147925139) (lf 3342709) (lf 6125057704176870785044) (lf 12147925139)) (node (lf 64325255864357) (lf 963856087935975452) (lf 972880879511273532) (lf 64325255864357)) (node (lf 50033618231379) (lf 8855401038958056620110) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434528969722038816768052) (lf 990896933999181884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663780156267462668) (lf 98966985670696) (lf 6936723459416915230756) (lf 85837127663780156267462668)) (node (lf 11511308765289750364200) (lf 98961684070440) (lf 8560280157574954451026) (lf 11511308765289750364200)) (node (lf 5973401685) (lf 990866691188293640) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 120959097602128) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 6936804508817045258248) (lf 11074117765)) (node (lf 125356406513826) (lf 918839888039215168) (lf 7969822193439333613606) (lf 125356406513826)) (node (lf 614467) (lf 119852807913516) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1004400584444756004) (lf 1990851) (lf 1990851))) (node (node (lf 9731956871) (lf 3260747) (lf 9002758782482003574796) (lf 9731956871)) (node (lf 16040452267) (lf 918813493921382416) (lf 1098976173398556722) (lf 16040452267)) (node (lf 8043708269824413548682) (lf 864791189650931766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876173) (lf 860290894866645042) (lf 1876173) (lf 1876173))) (node (node (lf 10134659209) (lf 3473791) (lf 7748380189865518874644) (lf 10134659209)) (node (lf 103916265447589) (lf 819740899725983772) (lf 945866977925742660) (lf 103916265447589)) (node (lf 1089990970954113218) (lf 9150666042126304673878) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 14965932100) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719730829) (lf 136350381572136) (lf 8560054952304818077732) (lf 121508719730829)) (node (lf 32439015923739) (lf 918839882200645672) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 860288693293219852) (lf 121510733439179) (lf 121510733439179)) (node (lf 1810621) (lf 1044957723190165586) (lf 1810621) (lf 1810621)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 909801896486141960) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 112163272949836) (lf 7969903258232626429990) (lf 127005338427527)) (node (lf 98531217821735768159698950) (lf 1008905284254859310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 1004418176631062564) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956877) (lf 3342675) (lf 9002839847275296391180) (lf 9731956877)) (node (lf 1466419) (lf 810727103401459728) (lf 1098979471933341752) (lf 1466419)) (node (lf 12249052440094493409292) (lf 981886979388637242) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974385) (lf 1098983324385181746) (lf 1974385) (lf 1974385))) (node (node (lf 828750302433935496) (lf 981874338628845584) (lf 7748461254658811691028) (lf 828750302433935496)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1098997064119550020) (lf 1499191)) (node (lf 64327672078421) (lf 120959097626716) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 1004413780866187334) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319067) (lf 10939433004) (lf 8117396144929766834212) (lf 1319067)) (node (lf 1548349) (lf 123159932780584) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 1004418175020449804) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 1099005865245966440) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 17249018081) (lf 8117233999950018412552) (lf 1138821)) (node (lf 12953329821) (lf 123158389964846) (lf 972867685371740196) (lf 12953329821)) (node (lf 12953559221) (lf 837769590141796396) (lf 12953559221) (lf 12953559221)) (node (lf 1827035) (lf 81370236354580) (lf 1827035) (lf 1827035))) (node (node (lf 13624500363) (lf 3424567) (lf 9002956938666584981512) (lf 13624500363)) (node (lf 58827026571307) (lf 15033983060) (lf 846770193803214890) (lf 58827026571307)) (node (lf 7047094341) (lf 7896026217641687826484) (lf 7047094341) (lf 7047094341)) (node (lf 108807751488355205487820840) (lf 91265841102886) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14161240211) (lf 3211625) (lf 7969903243938975268876) (lf 14161240211)) (node (lf 31339638579221) (lf 918820090991149084) (lf 9003056044246666379320) (lf 31339638579221)) (node (lf 8781650092016033906830) (lf 8043744298613848326220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1098983324787834936) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 918841536836894748) (lf 7969939277134040809492) (lf 1286173)) (node (lf 9076653868811560468630) (lf 15032746024) (lf 8117513259410799607882) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 891787499385962504) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 1004423676739420234) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 747672310303211528) (lf 1409359877)) (node (lf 1351717) (lf 123158390030390) (lf 6936741474914936373286) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 123158187737132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1004423673115541524) (lf 1892581) (lf 1892581))) (node (node (lf 702640716170477700) (lf 3547567) (lf 7748371178268217606156) (lf 702640716170477700)) (node (lf 33538124898341) (lf 702640709660016656) (lf 9002839868166017318962) (lf 33538124898341)) (node (lf 99739700883462732043010058) (lf 123157382594612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925291) (lf 122606955561002) (lf 1925291) (lf 1925291))) (node (node (lf 810733704834072708) (lf 3424633) (lf 6936714443421567451156) (lf 810733704834072708)) (node (lf 64325524299797) (lf 1116978477548273692) (lf 9002956967253887303740) (lf 64325524299797)) (node (lf 50033483997203) (lf 1117015866715603022) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662517) (lf 1044957721713770556) (lf 16443662517) (lf 16443662517))) (node (node (lf 121506572230805) (lf 102265520603176) (lf 7748380198661611896868) (lf 121506572230805)) (node (lf 136901614297269) (lf 1116991671687872552) (lf 9003002018643323879512) (lf 136901614297269)) (node (lf 1549304248486510676) (lf 1044957718224109576) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056437) (lf 127550328922192) (lf 2056437) (lf 2056437)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 7748461248061741924360) (lf 2617319431)) (node (lf 1368103) (lf 107215269298240) (lf 846767994779959334) (lf 1368103)) (node (lf 1728707) (lf 123159664312364) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1004406082002976804) (lf 1876069) (lf 1876069))) (node (node (lf 13892706443) (lf 3457357) (lf 765688907835981836) (lf 13892706443)) (node (lf 131403384971407) (lf 810727101253910544) (lf 9003056040948131495986) (lf 131403384971407)) (node (lf 1679437) (lf 9150503894947532996662) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 97862910771250) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563860617) (lf 878287698908119056) (lf 8560054943508725055508) (lf 14563860617)) (node (lf 134702591025317) (lf 1008908581581832220) (lf 1098989367538040900) (lf 134702591025317)) (node (lf 8929206034056095482002) (lf 105012488036360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 118760074313796) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117414157133615939724) (lf 107214061027372) (lf 801730898189238308) (lf 8117414157133615939724)) (node (lf 103916399648923) (lf 1116998268757737512) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 105012756250636) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 990910678095855704) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9731907719) (lf 3375405) (lf 990866690986770440) (lf 9731907719)) (node (lf 1035927981061849222) (lf 123158994116684) (lf 7969939287029645459494) (lf 1035927981061849222)) (node (lf 1035945575865442498) (lf 837765193840148526) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 1004423674189283364) (lf 6912794663) (lf 6912794663))) (node (node (lf 10805715085) (lf 3490135) (lf 7748479264659274694668) (lf 10805715085)) (node (lf 92484965266054652776169490) (lf 819734302656217104) (lf 8560181064089500958776) (lf 92484965266054652776169490)) (node (lf 14832738445) (lf 1008918479602548800) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723024) (lf 105015709040696) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 972878685320429704) (lf 1080971122617221136) (lf 7969840197942238478356) (lf 972878685320429704)) (node (lf 65424633258023) (lf 123155771981852) (lf 7748542346939895201862) (lf 65424633258023)) (node (lf 64327403610133) (lf 860268901815189512) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554793) (lf 1004418178912763974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826977) (lf 119859854393388) (lf 846766895268331556) (lf 1826977)) (node (lf 33539064504365) (lf 810743593928343596) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839352759550854397980) (lf 1044940126306500620) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056383) (lf 6051162634893771505672) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 6272631650169745866760) (lf 1138823)) (node (lf 1843361) (lf 819754099167117364) (lf 7969939285930133831716) (lf 1843361)) (node (lf 1564735) (lf 963870381587218476) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 1004411578487455764) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 42333143965709) (lf 3359035) (lf 6051198665889813790732) (lf 42333143965709)) (node (lf 58827831894059) (lf 123159665205334) (lf 93463857627178) (lf 58827831894059)) (node (lf 7046995977) (lf 9150422829054728552500) (lf 7046995977) (lf 7046995977)) (node (lf 1117024664621465828) (lf 972882534013272102) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 46732801187861) (lf 3441009) (lf 945832893065330700) (lf 46732801187861)) (node (lf 64325524299827) (lf 783712100156801052) (lf 972880879511175228) (lf 64325524299827)) (node (lf 7583965263) (lf 1080987069562355788) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 1004411581171810364) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537319477261) (lf 981891931620196380) (lf 8117540251321749930004) (lf 33537319477261)) (node (lf 66524279136309) (lf 819750793317302312) (lf 990910671452045392) (lf 66524279136309)) (node (lf 118211661586583) (lf 74773166686216) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 1098989367538212938) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 6936741458422261956616) (lf 4630618117)) (node (lf 29140078338053) (lf 918836589504331834) (lf 9002776811174164250662) (lf 29140078338053)) (node (lf 12953559201) (lf 963882476215304236) (lf 12953559201) (lf 12953559201)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131))) (node (node (lf 918820095354028164) (lf 3293509) (lf 6272640659568023879692) (lf 918820095354028164)) (node (lf 1351112876580225036) (lf 7526974222785304559632) (lf 9002857882564526833714) (lf 1351112876580225036)) (node (lf 120410416455883) (lf 9150548929844295155764) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 122606955659306) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237127) (lf 3539321) (lf 7748371182666264117268) (lf 1237127)) (node (lf 101716973740181) (lf 6715425576528734748700) (lf 9003056046445689634876) (lf 101716973740181)) (node (lf 102158438020456222141603906) (lf 131956428636244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 108858027065412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 88521223348365) (lf 113262784528424) (lf 9002758795676143108132) (lf 88521223348365)) (node (lf 12953526453) (lf 927841584031383592) (lf 12953526453) (lf 12953526453)) (node (lf 16711950553) (lf 860268902083624972) (lf 16711950553) (lf 16711950553)) (node (lf 16846135485) (lf 134155384815696) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 846751501300236296) (lf 10134560903)) (node (lf 56628540153895) (lf 981891934036115520) (lf 91264834371622) (lf 56628540153895)) (node (lf 5839118407) (lf 131956428636204) (lf 5839118407) (lf 5839118407)) (node (lf 7852564549) (lf 891817740586237988) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842263877932630150) (lf 3440975) (lf 9002776796880513089548) (lf 7600842263877932630150)) (node (lf 16174669969) (lf 79170474704912) (lf 8560136028093227171896) (lf 16174669969)) (node (lf 51132458688581) (lf 1008926175512969270) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 105015306485810) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563942549) (lf 819744752043212816) (lf 7305712375291212873748) (lf 14563942549)) (node (lf 134702859460757) (lf 1008911880116764700) (lf 127550328799300) (lf 134702859460757)) (node (lf 48933972369429) (lf 105014769737770) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440393785) (lf 120952655151172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270359) (lf 100060054863916) (lf 8117369123332002562084) (lf 270359)) (node (lf 102816351084699) (lf 123159127375912) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 891789698409218060) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 1098997069152944216) (lf 974959) (lf 974959)))) (node (node (node (lf 2885787659) (lf 3408175) (lf 7748524298456525225992) (lf 2885787659)) (node (lf 57727112241189) (lf 113262784577614) (lf 8560262118987189125158) (lf 57727112241189)) (node (lf 8486466157489704943750) (lf 1008918478394589230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 1099000915631702052) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3473755) (lf 891789696731480076) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 9150503874056812068880) (lf 945857082321141816) (lf 92487031319406406267060242)) (node (lf 61028331806791) (lf 1116998268757901376) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974511) (lf 1004413779926663224) (lf 1974511) (lf 1974511))) (node (node (lf 6107144219) (lf 89620667007004) (lf 81369229721620) (lf 6107144219)) (node (lf 101717107957911) (lf 1080987066341130268) (lf 1044943972181082182) (lf 101717107957911)) (node (lf 64327135043605) (lf 860278797419986952) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 1044943978019749958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1826971) (lf 136352529055788) (lf 891802890871013412) (lf 1826971)) (node (lf 35738221977629) (lf 918829986595848236) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853197) (lf 1098955282677751820) (lf 14832853197) (lf 14832853197)) (node (lf 1958111) (lf 6936606350433440595976) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 7305649318299359805448) (lf 1204363)) (node (lf 303139) (lf 123157383241780) (lf 8117540260117842952228) (lf 303139)) (node (lf 516143) (lf 918836583665713196) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 81370236452884) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81000834017453136196747268) (lf 3277117) (lf 9002677717688710758412) (lf 81000834017453136196747268)) (node (lf 90068884532266470469812234) (lf 123159933640794) (lf 1044928579018293290) (lf 90068884532266470469812234)) (node (lf 7047159817) (lf 918833285667848244) (lf 7047159817) (lf 7047159817)) (node (lf 136355549880548) (lf 1044957720237375526) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10182981059645083369476) (lf 3539313) (lf 1098955282677628940) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 864776894657429532) (lf 7969885255928744820796) (lf 33538930286629)) (node (lf 5436448785) (lf 123159127425102) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 122608163618876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569869) (lf 1116999920441557020) (lf 9003056024455457079316) (lf 51131384569869)) (node (lf 35737953542185) (lf 1116988373152940072) (lf 1099005860212703312) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1004418174752014344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 122609640030288) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 6936777487219280986120) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 981886984287633466) (lf 9002812839971183280166) (lf 88255274378863047984037892)) (node (lf 9445602264933595545760) (lf 1117004865827602476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 1004393987374891044) (lf 1892515) (lf 1892515))) (node (node (lf 5301739535) (lf 3424585) (lf 747674508521160716) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 79167790317584) (lf 9002902918560800620594) (lf 11142328850567594852366)) (node (lf 120410282221707) (lf 1117015864970772532) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925325) (lf 1044928579018416170) (lf 1925325) (lf 1925325))) (node (node (lf 14429642899) (lf 3359103) (lf 9002749779680795328532) (lf 14429642899)) (node (lf 134702859460787) (lf 810733700471226396) (lf 972886377069330500) (lf 134702859460787)) (node (lf 102158438020456222074355730) (lf 8855419057754612645974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 122609103093828) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719763613) (lf 119857706909736) (lf 765702101975515172) (lf 121508719763613)) (node (lf 1116998273120780468) (lf 1116992771199516712) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 67626206978123) (lf 860278797688422412) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248788669) (lf 990907373118521426) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8117414143935113560072) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1116998271643877440) (lf 1044926379994939430) (lf 88859811120682653817520134)) (node (lf 5839052807) (lf 6862999539014284247086) (lf 5839052807) (lf 5839052807)) (node (lf 16443580645) (lf 105014366961700) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389081661512728588) (lf 3162451) (lf 7453313345080875483148) (lf 10035389081661512728588)) (node (lf 16107552912) (lf 6641611572038928285712) (lf 101160439021624) (lf 16107552912)) (node (lf 44535388872717) (lf 1008911882130030650) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 990896933328093234) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458889) (lf 918823943845543952) (lf 9002812830075578630164) (lf 12416458889)) (node (lf 9002857885867424759956) (lf 7896125283639350624284) (lf 1044950569250865220) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 12818571332) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 127558314950724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 778267) (lf 112161125400620) (lf 828752495953510436) (lf 778267)) (node (lf 9224227824150620029098) (lf 131948912214056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 76972189941772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1044957723861254236) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597722763) (lf 3522863) (lf 909801896888844296) (lf 9597722763)) (node (lf 31338833158153) (lf 123159128072270) (lf 6789203553321033809962) (lf 31338833158153)) (node (lf 4765294601) (lf 1080959575597416494) (lf 4765294601) (lf 4765294601)) (node (lf 16577781927) (lf 860288695038050342) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570453523) (lf 3244381) (lf 972854491232108556) (lf 5570453523)) (node (lf 6863008549520194945170) (lf 123154966675472) (lf 1098979471933440056) (lf 6863008549520194945170)) (node (lf 131405532717255) (lf 1117015865776078912) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105585) (lf 945860937456959544) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 810737553593761820) (lf 1044916484390289428) (lf 12550643867)) (node (lf 135802102669463) (lf 100059182366760) (lf 8117540278809540624454) (lf 135802102669463)) (node (lf 48934106587207) (lf 1004403881100640264) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 1099000917913403462) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1564815) (lf 864786796906020910) (lf 990882084149559332) (lf 1564815)) (node (lf 11658617006051033448476) (lf 819754091852234796) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101304989) (lf 860280997248581652) (lf 15101304989) (lf 15101304989)) (node (lf 8658034801) (lf 8117197971152999383048) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 155659) (lf 2105569) (lf 666607516205088776) (lf 155659)) (node (lf 4362346513) (lf 107214061338670) (lf 8560181053094384680996) (lf 4362346513)) (node (lf 12685107381) (lf 963869282075574316) (lf 12685107381) (lf 12685107381)) (node (lf 778327) (lf 846758100181942292) (lf 778327) (lf 778327))) (node (node (lf 13624270987) (lf 3309875) (lf 1044909887320621064) (lf 13624270987)) (node (lf 10920940896786378424328) (lf 117660831105108) (lf 8560118005998136262698) (lf 10920940896786378424328)) (node (lf 5973270537) (lf 7084369478396991160372) (lf 5973270537) (lf 5973270537)) (node (lf 66528037642281) (lf 122606687125542) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3260771) (lf 9002902897670079692812) (lf 12013723795)) (node (lf 1482805) (lf 85764860084252) (lf 8560262128882793775160) (lf 1482805)) (node (lf 999912930287337614) (lf 963882476215369804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 1044940129259290680) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111115) (lf 864780749122306076) (lf 990873288056635412) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 5637505064) (lf 990902974870585418) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 74773166587912) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185273) (lf 972888583004946506) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 6272640657369000624136) (lf 7158066364012550996100)) (node (lf 1368227) (lf 100066497560630) (lf 9003056033251550101540) (lf 1368227)) (node (lf 1581121) (lf 105558753935404) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 972882532805312532) (lf 876647) (lf 876647))) (node (node (lf 112709673787525) (lf 3473729) (lf 6936714439023520940044) (lf 112709673787525)) (node (lf 1053937981793255562) (lf 136354475827320) (lf 828760193340211250) (lf 1053937981793255562)) (node (lf 58829979623499) (lf 9150512901047276126260) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958123) (lf 1004406082405629994) (lf 1958123) (lf 1958123))) (node (node (lf 10537312389) (lf 3252619) (lf 6272631656766815633428) (lf 10537312389)) (node (lf 64325255864341) (lf 981870486713892892) (lf 990895278289190972) (lf 64325255864341)) (node (lf 63227757764691) (lf 1008926177123582030) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724904574675183108148) (lf 990895278490615868) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127663781805736230924) (lf 107214463729704) (lf 747687702660694052) (lf 85837127663781805736230924)) (node (lf 11511308769138242388008) (lf 963869282075574312) (lf 9003002015344788996178) (lf 11511308769138242388008)) (node (lf 66526426882133) (lf 1004423672310235144) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 120952655151184) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 828737102790721544) (lf 11074183301)) (node (lf 125355399856260) (lf 918841539252813888) (lf 8117396146029278461990) (lf 125355399856260)) (node (lf 680003) (lf 15033073708) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 860288694903832612) (lf 1990819) (lf 1990819))) (node (node (lf 11745239183) (lf 3293515) (lf 6789167508031340363788) (lf 11745239183)) (node (lf 11745419407) (lf 79170474672144) (lf 7969939293626715226162) (lf 11745419407)) (node (lf 8634004080183119200394) (lf 1008911881861595190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957100675276) (lf 846774592856358962) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 12416376981) (lf 3506559) (lf 8560036929110215540756) (lf 12416376981)) (node (lf 103916265447573) (lf 7084387479601361141788) (lf 972888576092618820) (lf 103916265447573)) (node (lf 981902380672499858) (lf 1080987070501879898) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 115461539381316) (lf 16577880279) (lf 16577880279))) (node (node (lf 6936696433977169445004) (lf 136352529055784) (lf 9002776810074652622884) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 105558753935400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 860290892316508172) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058959936684220) (lf 1098993770618060882) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1122313) (lf 3522857) (lf 74772159954952) (lf 1122313)) (node (lf 819750800901554310) (lf 963882483530252364) (lf 972868784883367974) (lf 819750800901554310)) (node (lf 127008023109831) (lf 9150395804158429397038) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 972882533879054372) (lf 1892455) (lf 1892455))) (node (node (lf 9731956873) (lf 3391829) (lf 846753700323491852) (lf 9731956873)) (node (lf 32439284441139) (lf 7896017190651223769104) (lf 891813886658396216) (lf 32439284441139)) (node (lf 14832738507) (lf 123157785247802) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323209296) (lf 1099000916571226162) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 972865490509791368) (lf 981891930814890000) (lf 8560117993903508357140) (lf 972865490509791368)) (node (lf 31339772796967) (lf 1008919576698273820) (lf 1044956066809086020) (lf 31339772796967)) (node (lf 51133264076821) (lf 127556167467103) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 108858027147334) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319063) (lf 13086916652) (lf 8560118002699601379364) (lf 1319063)) (node (lf 35738222026805) (lf 131956428636200) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 972882532268441612) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 1099005860212703327) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 8559955857719852957704) (lf 1204357)) (node (lf 15100813469) (lf 1080959579020197934) (lf 990882084149657636) (lf 15100813469)) (node (lf 12953559197) (lf 864791188308672556) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 122605479165972) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3506487) (lf 8560262102494514708488) (lf 7453250302387237781643)) (node (lf 32438613270539) (lf 131954482479188) (lf 7969840210036866383914) (lf 32438613270539)) (node (lf 5436383241) (lf 1008906384169156660) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803303) (lf 122606687223846) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161436819) (lf 3285391) (lf 8117477196528920117260) (lf 14161436819)) (node (lf 64325255864371) (lf 123155771621404) (lf 891816085010546748) (lf 64325255864371)) (node (lf 5436465229) (lf 1008923977966075980) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 1099000916973879352) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537051025429) (lf 927848736091652124) (lf 8117513229723985657876) (lf 33537051025429)) (node (lf 1515577) (lf 131948911886376) (lf 8117540281008563880010) (lf 1515577)) (node (lf 119311441649815) (lf 1004411577682149384) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360888) (lf 1044946171204460618) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 7969741112153366380552) (lf 2483101701)) (node (lf 29140078370853) (lf 1116992774085738550) (lf 7969759143044550311974) (lf 29140078370853)) (node (lf 11806492703664705601568) (lf 1116998268757737516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 1044940126843371540) (lf 1925349) (lf 1925349))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7969732107153134878732) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 6641530507245635469328) (lf 846774591849726002) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 1080962874132299828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 1004411579963850794) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3449251) (lf 738671707312914452) (lf 1237015)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 8117540273311982485564) (lf 64324987297813)) (node (lf 63227623530515) (lf 123159664312404) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712114405) (lf 1098983325056270396) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 105564055535656) (lf 7969741127546529169444) (lf 103914386186381)) (node (lf 12953526455) (lf 837769590141796392) (lf 9003056064037875679324) (lf 12953526455)) (node (lf 136904298930391) (lf 1098983321566609416) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846332093) (lf 127558314950736) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 7969822176946659196936) (lf 4764803079)) (node (lf 30239724216359) (lf 963875884313002048) (lf 7969840207837843128358) (lf 30239724216359)) (node (lf 5704884293) (lf 1117010363385823276) (lf 5704884293) (lf 5704884293)) (node (lf 7852597349) (lf 105014366863396) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3490125) (lf 7748398199865981878284) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 819734300642869264) (lf 846777889579302968) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 123157516812342) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 122607492431922) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139159) (lf 89619861667856) (lf 6789203541226405904404) (lf 14564139159)) (node (lf 134702591025301) (lf 9150422815860589019164) (lf 115454224498756) (lf 134702591025301)) (node (lf 51133264076883) (lf 105012756471820) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 118753631862852) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 98966985670700) (lf 7305712384087305895972) (lf 8117414155484147122316)) (node (lf 138001394393267) (lf 123158993141800) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 76972189843468) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 1044953873624399960) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9731907717) (lf 3391789) (lf 1044909887320522760) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 1080976071694614604) (lf 8560235097389424853030) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 864786791604420654) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 1044940127917113380) (lf 16040927463) (lf 16040927463))) (node (node (lf 10805715081) (lf 3211609) (lf 7969840193544191967244) (lf 10805715081)) (node (lf 92487031319406406334308386) (lf 7084387473004291375120) (lf 9002902921859335503928) (lf 92487031319406406334308386)) (node (lf 120960038027404) (lf 9150503900445091135552) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323209296) (lf 101161445654584) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 972878685320413320) (lf 1116982327450206224) (lf 8560136008302017871892) (lf 972878685320413320)) (node (lf 93696104730989123407855638) (lf 1116978477548601372) (lf 7969903275824812474438) (lf 93696104730989123407855638)) (node (lf 64327672045637) (lf 1004384089891045384) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554777) (lf 972886377539240006) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269911) (lf 15033720876) (lf 7969840206738331500580) (lf 1269911)) (node (lf 33539064504349) (lf 819750793317302316) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977997) (lf 1044912086343999500) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023663) (lf 6124949611188743929864) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 6789140484234552836104) (lf 1204359)) (node (lf 12953329809) (lf 837768497676632116) (lf 8117513238520078680100) (lf 12953329809)) (node (lf 532543) (lf 123157516566572) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 909832138022010900) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217707533) (lf 3391803) (lf 6124985642184786214924) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1080981571400237142) (lf 972870983906525226) (lf 90067113590792198824411146)) (node (lf 7047159889) (lf 864790090139303988) (lf 7047159889) (lf 7047159889)) (node (lf 131957033582820) (lf 1004421475300212774) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10182836931262867980292) (lf 3457393) (lf 972854491232206860) (lf 10182836931262867980292)) (node (lf 29140480991253) (lf 810733698323677212) (lf 1044938474622844988) (lf 29140480991253)) (node (lf 5436465169) (lf 1117015866581385292) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 1004413780195098684) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537050976269) (lf 123156242333724) (lf 9002983966861419020308) (lf 33537050976269)) (node (lf 35737953558569) (lf 837765192095219752) (lf 1044953867785797712) (lf 35737953558569)) (node (lf 135804116066455) (lf 122604673957896) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 1099000918181838922) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 765686708007419912) (lf 2483200005)) (node (lf 55528894341157) (lf 918841538850160698) (lf 6789203551122010554406) (lf 55528894341157)) (node (lf 17248559293) (lf 981896874993221676) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 1098959680724262932) (lf 1925351) (lf 1925351))) (node (node (lf 918820095555379332) (lf 3342661) (lf 6567788564747913576460) (lf 918820095555379332)) (node (lf 1351112876580175884) (lf 7600761199080276983824) (lf 97861904138290) (lf 1351112876580175884)) (node (lf 129206509478091) (lf 1008926175378751540) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 972882534281707562) (lf 15772246187) (lf 15772246187))) (node (node (lf 1499287) (lf 3187075) (lf 7969732111551181389844) (lf 1499287)) (node (lf 134702591025331) (lf 6862999529118679597084) (lf 909835981346619460) (lf 134702591025331)) (node (lf 102157552558725185994768402) (lf 136354475212884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 122608834625604) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682645) (lf 10939433000) (lf 6789167521225479897124) (lf 121506840682645)) (node (lf 136902151184565) (lf 100061195714600) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354476007638) (lf 666609717040283660) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105589) (lf 972892981051457618) (lf 2105589) (lf 2105589)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 7305757404690416893960) (lf 11208302727)) (node (lf 30239724199943) (lf 123158188548160) (lf 945847186716393510) (lf 30239724199943)) (node (lf 6912860231) (lf 136354475212844) (lf 6912860231) (lf 6912860231)) (node (lf 7852564517) (lf 1004411579561197604) (lf 7852564517) (lf 7852564517))) (node (node (lf 1187857) (lf 3457359) (lf 6789203536828359393292) (lf 1187857)) (node (lf 16174817425) (lf 123154966347792) (lf 9002857885863061717048) (lf 16174817425)) (node (lf 42336231399437) (lf 1117015865104990262) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 122607492530226) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416360585) (lf 837759150552727568) (lf 801722102901522452) (lf 12416360585)) (node (lf 134702322458773) (lf 9150449837458353291292) (lf 134148203872324) (lf 134702322458773)) (node (lf 51132995625029) (lf 105015306608690) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122617) (lf 122610311200836) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 270351) (lf 102265520603180) (lf 8560090981101837107236) (lf 270351)) (node (lf 138001260109979) (lf 117653516222504) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974943) (lf 1098997064119607384) (lf 974943) (lf 974943)))) (node (node (node (lf 5033271307) (lf 3440943) (lf 7969885227341442498568) (lf 5033271307)) (node (lf 31338833174537) (lf 963883583041880142) (lf 9002983976757023670310) (lf 31338833174537)) (node (lf 5436399685) (lf 963865983540953134) (lf 5436399685) (lf 5436399685)) (node (lf 16040911047) (lf 860280998456541222) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 3490139) (lf 909804095509397516) (lf 5570207763)) (node (lf 102816619602099) (lf 7896134284241535614992) (lf 972878680488017976) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 8043744292016778559552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 105015709139000) (lf 16175194345) (lf 16175194345))) (node (node (lf 6107389979) (lf 107212853051420) (lf 945837291111743508) (lf 6107389979)) (node (lf 135802102669491) (lf 9150666010240467468316) (lf 1098987168514834502) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 1004393985495842824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775325369) (lf 1044943972181205062) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237135) (lf 810743601377476654) (lf 90165322743844) (lf 1237135)) (node (lf 35738221912093) (lf 95663149137964) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 860277698713649172) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 630578719186059272) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 738665111048454152) (lf 1335435)) (node (lf 319523) (lf 123158390014004) (lf 8560262117887677497380) (lf 319523)) (node (lf 1581247) (lf 102260219002924) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909216) (lf 122605479264276) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 86321394720907) (lf 3350935) (lf 6125057699778824273932) (lf 86321394720907)) (node (lf 102816082649227) (lf 1080983770423492698) (lf 7969939289228668715050) (lf 102816082649227)) (node (lf 12101460473105837752328) (lf 1008918478797242420) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1925227) (lf 1098983323579875366) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 3178869) (lf 7969939272735994298380) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 918820090991181852) (lf 8560181066288524214332) (lf 33538930286613)) (node (lf 62127843418129) (lf 1117005965339295822) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724918087124272316500) (lf 1004418178241675324) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85835946946058649289785356) (lf 10939105320) (lf 6272640672762163413028) (lf 85835946946058649289785356)) (node (lf 66524816023605) (lf 819754091852234792) (lf 8117540285406610391122) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 972882532000006152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 118760074313808) (lf 2056411) (lf 2056411)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 801715505026449416) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 123157785894970) (lf 828753595465138214) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 113255335444524) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 860280998322323492) (lf 1990891) (lf 1990891))) (node (node (lf 3154239499) (lf 3457353) (lf 747674509326467084) (lf 3154239499)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 7969903264829696196658) (lf 11142328850567594819598)) (node (lf 129207314800843) (lf 9150666023434607001652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 1098983323848310826) (lf 1974501) (lf 1974501))) (node (node (lf 12282159239) (lf 3383707) (lf 6272640663966070390804) (lf 12282159239)) (node (lf 99517816152213) (lf 9150395794262824747036) (lf 1044943972181000260) (lf 99517816152213)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 5369266239) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386137229) (lf 15033720872) (lf 7748398213060121411620) (lf 103914386137229)) (node (lf 1531963) (lf 864793387331960872) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 1004393985764278284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007261) (lf 1004423677276291154) (lf 2007261) (lf 2007261)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 8560136001704948105224) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 927853684363739212) (lf 1098969576328691750) (lf 88859811120685952352403462)) (node (lf 6912794631) (lf 7084360467899201519662) (lf 6912794631) (lf 6912794631)) (node (lf 15638241445) (lf 90166329475108) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389081661512728584) (lf 3227987) (lf 828739302619283468) (lf 10035389081661512728584)) (node (lf 131954281660560) (lf 783705505637187600) (lf 945857082321043512) (lf 131954281660560)) (node (lf 51132727140365) (lf 9150449853951027707962) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1004423675128807474) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942537) (lf 918841536031588368) (lf 6936804515414115024916) (lf 14563942537)) (node (lf 9002839869819446395028) (lf 8043699236229295472668) (lf 1098993765584617540) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 122609103093823) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 134153237332036) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 188431) (lf 112163272884268) (lf 7305739405685070168100) (lf 188431)) (node (lf 9224227824150620029082) (lf 136347495596072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 122604942393356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1098999268176199772) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10403029131) (lf 3162419) (lf 8560199052099731406856) (lf 10403029131)) (node (lf 57728185999397) (lf 123159128334414) (lf 6936777505910978658346) (lf 57728185999397)) (node (lf 5973352519) (lf 1116988373153251374) (lf 5973352519) (lf 5973352519)) (node (lf 15503777959) (lf 1004403883113906214) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3277149) (lf 990868890010025996) (lf 10134659219)) (node (lf 8929061901273753084066) (lf 8043744265628499492880) (lf 7969939296925250109496) (lf 8929061901273753084066)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1004418177973239864) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 819744752848519196) (lf 1098959680724041748) (lf 14698127515)) (node (lf 100617327796375) (lf 102258474057768) (lf 8560262136579375169606) (lf 100617327796375)) (node (lf 65426915254355) (lf 860290892048072712) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238745) (lf 111063492853834) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1826959) (lf 918829992434565166) (lf 1044925280483311652) (lf 1826959)) (node (lf 106115557187765) (lf 837768490630152236) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832738461) (lf 860285395295158292) (lf 14832738461) (lf 14832738461)) (node (lf 8658034753) (lf 8559919828922833928200) (lf 8658034753) (lf 8658034753)))))))
set_option maxRecDepth 524288 in
private def p36594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x495e3cf85f70f8d15262268548a28b53248a2857524ad53262b0855d2285531e1128041295618b412341a1840a0fac0b981a0a98b15849ad54c38aea15849ae54c1830e030c10054bf8cb61a62425c8ad10954cb60bb87990a4a16fa938c21102c9497e3d083dca27344e48fc912f0ab647f2806c60f0c1616da368c6d30da2192a802c423026e0e12496c92f12593ff682f8fff032e403a7f5d0051ffa066c0ce8fea9ffb40340cb8ffca0bb19d434a5005a00a3fd40cc905c98470b041524555a2fe4d942aa935e96af466c9b4855f274d152638b8548969f308c5ab8b4f07d22cb28a4d14924e2157c92f53199c723f2c2af8f6299d345c4996855f263115260878548984733a461783eb18454fbe02193eea97b18ec00d826c87bf10841ef54bb83ca07bc0b25003a056400c0cb8feea97307b40fd8164a96f5294a5ac20903de072aa59c1050a9552c6a5394aaa95f52bc2ab854f23f552be90a856323f152b61828027053e06141f054ab80ae09b2a54c60d0c1e1512a53c67d0cf21fea178c22305e15296104816499d30fc41fb8cde96df2dbc67483eb19e9528e22681050a9152863d083dea273528489a8557227152862b8855f242d50be402942ea93f202421e549d889a1522a4dc663048d209e4808826a7831fcc3f893c0a93308440b65497826e0e2a883d107222613cc88e5495844e19d413453d9883e084c206843c90e74f64439549381760afaa48c20b081217fca4643e188420f82a47c4210f420f82a46c17d0399522e35b808d05510a5e1108075052d522636f86db0c95521e11080750539187e408861ea90b52149b184892679521624a847d26fd4d2626f84dd09a64d22a41c7e70fba1e52a40c1390b3951fe0f281ef02cd51f611080790539092e112824a916b240445a547b83ca07bc0b6547981ee00dc197856127fe51de9fc811ca123240441f4243808a090a125c0450495422e22084e103325014a1488b71083227c420506da11642442ae906c999319fc6645475822a0682a39c65b0cea02daa38c7ed0fd2099416745098c160324284546f883e205410d843ca8db205430e546b8d9a107405d82bca8bb08941ab945ca8d3137406c8af2a8cf21fc41d5465816e200c3fd5463889218443078474a8b72054a2d47878eea1e1c3fd5461859e021c06984c6853701e414d487f926e21faa2fc225069651760238248a8b7182c10d861ea8b308440b7c0c901e105ae0b581e702dd515e087854c86df106c1b7426b844e018c164826aa8ab020c26254538c1e04f401381790401514649f8872a89f07ac0fe80f0908b24ec422544d8426512e09c816c816f1e743cd864a816702cc00680b6a893089c13554478106131a664c2271991511632e87810d29510e0ba85c0a7c7184406993e2a883020c264543f8cb61aac363543d8cbe50ee0228246a87308440788167010650de02180ff004d50d609b8213075e05b2a19c79902ee0f1aa18c4210f5250be36887faa85b183421087ab0ff550ae38b810f06010746383864b0e821cd20e7c1cf03ca0742a14c31b0aea03d408f54278ca608faa12c21101e1508e02181bf02591e5e3d087fa8f271e5c3ef8792a843070405a541f850208f2a05d40b25c1507601e80eb0161506e10e832b055a0902a0cc20902d1505e37282dca82b06e407480aca82718d431782a6903b20744908726a81b1d3c0a18388a817502ca065411891a4c1aa07d2eb08ee4bdaa06c65b260d502e24692f69183230449b88aea81300540068070a80f05440a28200a80b195401c857508a1500e37c86f30ff550062b080f7023d4ffe32b832f04814ff63a781430b394fee08f93f990b220f6487883ca7ef1db43bc87faa7eb1da4445893f12514fce3cf85daa7e3197c12253ef810202b29f6c60b0c3d4fae3b993e98f0a1fea9f3c153028e08029f2c7a907b9040604082c1054d03fe08080ff04014f8e3708508a7c31844370850ca78f08ac1a193c6a7bf04dc1d58164a7bb184428453db8fb61bbc49e93d9927e244245cc9371181206640c88b8919b211c48c88cc90d324dc434490d82720802470c81d11c1206e40d890c910b207444253d7844a0d2c12153d59186249c46f48c78cbe091a430c93910c1220e1128242904320844634247844a091a42fc93710bd21ae441892710d54f4e112824a906b0414096413f923220d209ec13d0282009a09dc13f0276009a9e8c1350266009a9e7c79f02fe176a9e6c0bb01bd3326031826c885f105c2174825904a245c3764bbd866a040c18040db8126036a5d8cbb1073e0e441ce8bbc97632ec4664839317992ec61ca83a117614f2e1f68cdaa7934f242a7856325bd4f26970855725fd4f1e081870d06014f16104813702d94f0e0bd817f09914eee0be817b27754f060d681b704014ef623d8495092241da9dcc497262d08f610e823ca55b4ab49de93b8a7674ecc9e08309063a47429e0d2af061647b29ded3bd23e60c2c95a52ada55a0c84184831d23b14efe2928a66a77b0c3c19291caa7734ab49dc53bb8206009c3228302a55b4ab418a832b23914ab68f4831125594ee68ed92a506324b5a9dbc5151a094ed628e850f15f54ece95391e106224b429d8c05b00be080284ac043025900ae9d893b3005600bc84a53b3a76240040198feaa76300b401880371fd9) (ReplayFast.packedGroup 6 0x1eac2ee49138fde167a378c6f12a062cfa378cbad197e1a24650851b07ca1bc464d950b114e245c37546f1975a32fc3448ca10a36302c04c86eb123620dc3788aeb040601a407046f19816100c64a83e5175a32fc65086890a361bac489886f056a0a2ca8446eb8de21f34375550b840a541aa84c2d118cd541e400842eaa0b20dc4544847908e540e65e94fb8bfa53ea423c8471979540602093d2a92f197434c4cb5922e1bba47ac0830169211e59f8215292e08545d683e511ea2bac30e82030bf217c46508cb9012a05d40d18847027e01a428e80e091eb085430e85f9194232c42f88cb902ea08545d683e527da16c465a85251816026447a8c9b040a068c421884511e2228c2df87c9085d23d620182d705a2325465f8c6712861a2428d86cd11ea245c37554ff91562472a7ec2190c39530602094c0a9f7083c30e54f9a95a01c2a7bc663048953d6468882ea9e71b3c15f54f18cea52aaa77c6730d3153b647088b2a9d7128c49354e983ee05b2a73c21527d9539610793eca9c7011ca60c65f27a552c6042808d27b952b602980550401525e2f0861ca927207c42654798cb61a52a39c1e3121151b606e86ed28c320e448e54438daa142aa1cc90f0c5550be32d905ca85302f406f54278082220aa0dc895078d5056087871706054ffe005801702594f362259438a77708aca56532d8846525a845c2272961308e22594608aab53242aa494784564eea06dc20301b5251630694c09287181499649418f3a50ba49fc227184524f620e94929277182ca364939844e51ca49bc21d28f124be01c908a85371a9414d49278c0a510a490c03727fd246632b941a92070874a134901807a505247bc03928510406114810085db088c1764239843a08e2218c41708610af620e82bc8533088414c429d84420a72259c445096522b610393cc86e3106c1b8425d843e097212dc21f04b5097e10f825e857f107415f44af888a12ba11fc21d047d08ee10e823a8483087412042f584460bd2179c22305e50bbe11182ee885b105c216442b882e10aa214c4170851114622084508a73111c29c44658886119229ac4470a6914f6223853c8a6f111c29b45c18c0a170227bc60909ed22ae45688aa90fb22b443e4867915a219a41cc8ad1071078e48181e29093240c42448cf9206233a46cc90311b1227e48188f6906f240c41b4009913e002242ec89f10b9222644f8888903f240440f482d920220b2471c90111c501ee48c807a922f246448b48d79232235a45fc919117d21e648c887890e32464438486592322192475c92f11d522f649788bc91e724ec47948e79276239a465c93b1195225e49d889690df24ec4374905927e2412411c93f104523c649f88f091d324fc47448d1927e234244ac93f1129222e49f888a921f243c49048ff921e23fa44ec90f1139224e487889291fb249c47e48c3924e230a415c927105523be49c88ee90a324dc4284817926e205a46ec93711b91f6e4a287da921725043ed4909928e1f6a483c9430fb5241649e87da8c57241c3154851920a18aa427c90b0c552136484862a83c721440f14829909e078a411c84d03c501ee414807a8013208c004481f903e002240bc81700110f1e20c83c6879310641e445c38c0a170a2dfc6050b7d160e30385828b0b181c2c244fb8c1213ea27cc60909f14ede28d93b6895b111425644b1888a12c229dc4470a75537e11494dea9af1834a6b525f8842497a9f9c60d27e5187e305861ea93f107ca4f54ab844e52aaa40c60f2901528621094a0a92302a4a4854b3889a52ca9ecc3b527b1090e1128242a8fb1a94a3e5471819e51c2a2ac44b28a9515e38b9456a883112ca20540588825012a19c41928654fc611293f0a88f112ca2353e588424f929e7c5f7279d4f5e02393d6859f10941674245844a0912286c6110a190a8e11482a2854f08a415342a584520a922ebc60d0bad132e22584ca898b112c26244c38896130a5dec22b1779141e30885068a0b1844282450b8c22142a1c3c423070d0e2e211838a871b108c1c64545889a15121f1c42107c50f7621083dc87b710841ed426d844e09b2134c22704d109be113826e855308a415442fd84560bf2180c22b06011536226854c8a8f11342a34267844e099a239c44908e5168630785a08b3f183c2cf459d8c1e16721c2c42307090e262118388860b08ac18242ff84560bfa181c22b06050aae11482aa88eb112423a4471889211c2236c44908d911be224846e898f112c26344c9889613222a5c44d0a95166630785988b37183c2cd443d883e10f230dc60b0c35177e30685de8bb718342ed45d98c1a17622eec60d0bb94f0e22593c28c33182c30c46178c16185a30ec60b0c39535622494d4a9970ecca6554bd8cc650eaa54c44d2951522e114948a8c931924a5e545d8cca51729fec60f27f950ae115942aa81b108ca06426b8cfe09aa41fc901107e04728a4c88f11db240c476488d925e2232124c26704d2002c3168248a28b45148a454e185ae2baaa6fc2c3010a0a9aa6ed0911245536e33e86750f1d536635c86bf0c95535e0c393f2a9ab018c33f8474a9a708ac3d0879b0609534606780cb004d533e0098633048d533631d801b2891532e2118745026e0e22a64d4c90aa615b42b49176a99353242b0855d22f153268c6857526b1)) (q (ReplayFast.packedGroup 6 0x3a2aaf4d5d9071e540471d95e32bb6168c3c581630b663a6c6ba828109122e9c39e81312b4a45242c255d99d06107caed8e7d2bc61f943f995d90f2257a42da8e9f2a0238ec2ba8dfb02b235d413e8ba8abd32e941cb8c96abb339f4a808e3b2bc6576c3f281eb083e57641cb827f1d361dfc9f68c98abb3576c3f281eb2bb24fb45d455e78e1652caaecd5db2bc616d45d45501abc607e40f5950128ba19949e9804102ca07e40f595d8aa033a0caf195db0fca1fccaf095e72a023a6c3c68163092a35d2a80c1f903d61e2c32f950102cd579eaed95e12bc607e43f281eb0fe61e3c32f93d32bcb01040b255e3abb6108c20f80e1077a39f41cc839b1745578674f8423083e011c9e9865f1d36577c07083bd0eb639f2aefc7e50fe65776aee878eabb71f9421187f3083e574473c95df1c76576c74f831b061e37ec73e945f077a197caee55dfaba239e4211841f06160c5c18c8e7d1bf63a7c1de878302ae1e0474a8d75093a3a6aaeec15b0f19576eae88e7903f207ac211841f28ba19946fd93d3061a010473e83bd2bb31e0c0b355d78082575633293d2aba3108421195d0aba73a6c3c08e9eaba30bfc17e8cbd0c621c340078dfb27a63a7c1978e3aab9f108c21295cd80ae099aae5c8012a53081ca9455c9aa6e08f29c6c44d148e292c5288a55149a149425285e32719555e38a9556ab8f458c97e832f23c1571601b8238ab872044a7e55c1842a04e430d87df0b3d56fe39c85a90ec156f610c861eab77205c41d811cab7307bc2ef555981825562adbc13902cd56d6054820b039956ce0c487ab0bb556c64068790ab5f030c0628026ab5b05ec0bc95ab80de01b401355a9842a55c64039570aa0b5414218493b843624eaad3c21927d9569639e813106e1568e42e884eab4324b448b87690faa1b9aacfc109004d50de0408229286d56763428be6a137066c0ce909aab37050c2d04109821a0424100559982164eeaacbc17d080a071aacac42102fa0802ac9c17d07c155f615386d92af9564637080d30a15563e19f9552ab1b0f24ac4842eab170f24ac4c8971145557e04088718d5a0a9a436c4092abd0ad614583e9056a21b44389451114e0af43e6842eab0705f4a5055818e1a1cd2ab1c1750bca51d2ab0c1f129be0f8234ec9052ac11a6e34d862d0d390dbe098873d03c6223c1b7554daac60372aa2c03d015932fe65f818305f932fea158cbf05fd5386318824a997f1c542ed4cbd82060bf265cc1430b3d32c609c859e897b12f40c385dc994312d46054c9b8406024ca364c6783060802605c7dd0fc22cfe2ee8aeb83e24f72493c043015916fe0ba85be91e307c42ee420f841e5512070d58101c11bc601f94ad004d038657580e1197a068e10c88070c3903866338c9b167e553459f8c6719362baca708cbf197a1bc404885f1197205d4a9d8ca10bc20814070956b03461f24421850f11e2329c49386d509461422378d54d196254ec65086f1089e302c04c90e6a9c30384a7085f9197955f635b93dc975b19ec2394aeb81c22bacac18aeb175a55f2a86c79f2a19560e28e8ca0aa3f2044a844c6798ce0b5c65f80e1197a54eca70c51b1941319e6338aea992b13b40594c67997a086c0708bad197e204c65e861d0bf253846504bad8a420386ac080e0919f04dc0b440e1967e1bc4ac18ca1181632c40708c9b07ee113c98940e1967e560c6508c0b197a201c0708c6701da187465885e101320b5c65f8bad119e1bae34486ea919f246c46784e5889e1392633cc0b2b06328459f809901c21bc487583f707e2326c64a82171012527c16887a118ce32f4a2d861d0be232e40b180e10de203c40b780b903e2329c1f0955b0512236c43e951eab0f18bc31f8734ab0b1994122558381c254ec65e541391060914006941281c30384ac0d4fb197955fe10481caaafb1b0c65f557b8d860b8aab7d087203e09d481640e198162bac3788b3f0126038465f956f19360fdcabb90eaaaf3197439a556f81c232fcab795778d8602caab7caeb167e302c0498bad0de255baabac5e12ae7201ca8455718bf21872070cbad18162bac59f809304060382ab7ccbd28de516c03481631ff155b610785fb2a8955ae21781a32ad3212445454fb900e53eaab3c1390b41514e0529452aacb05e40bd8026aa7f0fa4a9f54618e16528a070c68900d21baca3080e0aac704fc41448d391e6234aab0c9110dd9557e0be948eaabb1d1c3fd555b894a556636784f6aaaf1c443fd55558d9e0af2aa9c04727a5206e40d8854aaa3205c4298240aa9f05cc1f581a2aa9b0fdc605554b81760372aa4c7ef059d551e0238164aa8b204430e55438d5a0a92aa0c44f26852436307890caa7f081c04b9528aa47049ca91553d8b62512aa93c8012a4d54ee40385f929f954e60f893f2aa6f217445b553583ee05922e0c799094a1702a99c13b071554c606084f8aa5f1eac2ef552d8e7a04c42c2552b826e0e22a94c42f2a0a0372a93d50b2a4b53fc37646f18de232f2a91c123004d54860f481f702cd547e05c80c9057a1b3c653551d8cea546e02b9448908f074c1e446f18de2204442354e18a3a5382378c6f1197954660bf85dcaa2f1b2c27b55158ac24d3aa89c67f08e554460e4950f83e203c2378c8070de232f2a86c4b50bb91bc637885f92a13085430e55038312) (q (ReplayFast.packedGroup 6 0x108465e83352c1a0b9471d855d1df93d06b068c5b0842108c13a8f41007658d49e3960f197a1bfc183833512062164487963aac7b1574392563b891a3e647d88ef70aba1d6c39256359e8258d4b1bc48d1c3558d67a0803b18b609d4b0696371206216c84896350aea1234b148f98ac6b58d46edc48d1bb558d6b1a8cdf2c73123475856358076316c13a89032c1a58d42468f98ac6b216c45a909118b619ac210842301ee157c08f8451092a0634266848d2c6a0c14007801d015e03ac6c956358dfe1c34b1a56379e8210842118307065e0bfc386848d1f6158d62208c5b043e214c42d88dd10a222d429d86a508a216e47c984cd1bf558ce2758dfa9e8337347a08d852c63109420f95e49e83126c7a0562f9b9a0abc754562d9b823a6c6ec562b8e165272b14c0f7023938ee2118f0d278e3b026c5c77f02d9316e62d8e3b1b15589e3bf8692ac4b03dc21084232c1a0c143868fc6ac4703d407b8e432c1a398a79cc07500ee3aa474d8f38ac430c9411f561f8a8a04421abc66506ae4f4ab0ec00b048d586eb0d86530ca2393ab0dcf590cb239bab0bc7310f1d362e6c58c5aac2b18b431b86c6ac1f1084211960982060c127bac39719a13cce35594469d3f15d42b88e731d071efc7354d8b9d3e362c23e8e83092a3dd26c5ce832c123ccc6c55609ab9e36a2799c47b1d3f3a0c7998e9f1eb1574e3e08e4a9037108c20f95d28d1b206c34656078842108c2128267002e0c1431c8268abfb10842118f5f2bea3b2a74fc4891d3d4fe604082aa9f9f01d404d4e9fab9e36126c5d5cf1b153a6e21084250d6e02341554e99902e214c11f4b5f8b762d7a74ac6090182078a748c0f5062e4fe2745c81f10b53a0e21184250cfe018c1374e779cee3a0c7ea875b1f9d3a0e3af875d1fc939de7808f070eb23c3271dc423084a52526fdc6ab2881316e62d8e829aeb109420f82d898b73a2c62d8dfb0916123c74a81591ae936f6416809c98b736f462d96071d3d31c62e2944098b736f462d8e990ae23a0a62dce9118e238ec01b8c5b060e39dc42d90912c12045a740c5871cfb01642394e7980f21a942584dbd9d2231c471d803718b60c1c6de8e9928ee39de73b8c711c7600dc62d8307048219647414e77abfa1f147404dbd98e238ec01b821d18b60c1c212841f1cfa3a7c32b8e79124208fcaff8e77055e0b6416d8dbd0df603acb078e9a9cf339f474f8e7918e238ec32b8c5b060e57c640e88589cfb3a446388e3b006e316c183961528ee35d46388e3b006e316c18396170ca63a6caf895c504fa39f43c096198df61a6aaf8d5fd2be1585e6388e3b18b60c1c120823f2bfa09f474083491cf958566388e3b006e316c1838425083e3a0c32c961510b60904aff8e77055e0b640758dbcac2b31c471d8e91006e316c1839091023e066caf856138eb215b4392561190b2243c390560f850235d2b04c7c11d02066c3df8e989cf31c0cb048e789d2303dc07a8e911cf2583621084232c17043c38b8304ac13108421186ff0e020c140878e90ac0b109420f96038df60b6ab00c2391056026a000c00100060a7443582f2abfb31c471d82ad2c0131c6a5e8c70abf7199412355e581d60b6266fc421084a57ba638d6031cfa316c21087e50fe6109420f960506a63a7cafd95fd2bca3a6c3c7875b19be31c41458e77054a0a8c317800d048d579662d960506a2580c0fc81eb2bca231aafecdbd18b658141a88dfb00620d4c74f83391cf2580c73e83072c16581cafe55fb9b7a316cb0283511bf600c419c8e7906a63a7cb018e7d060e107cb04960b2bfa57ec5c0560b98b60d4c74f86551d05582662d83531d3e0d446fd96078aea3a0ab02cdbd2c0639f462d842103d607cc211841f1d025814b0383571bf6071c0cb8b19163a0e643988b4eac0f36f474096052c0639f40f581f30846107cb038dfb038e065c58c8b1d072e2c1ab03ce9f2c0639f462d87e50fe6011c4638e9b0f1e1d6c210841f02522d3ab02c2b12c01580e62d8345069a0ccc1a58e811d3e39e46fd94bd1b7a3a0c0cb870301ea316c18388f7107621fc17983c12c0339dcaffc421084a550aafec70301ea578c1cc94dcabf71c0c07a95e30736537608e94dd0e4957e60ac8790abef06fc20955f58e1a0bfaaf9c24310af10840f581f3083e1f14af9482b9056215a8a4d1492b4957ce0e48412abdf020415153f9823a4fe448155ed806e57ae08e93f9047d57a62c394a2abb7161cae8c67308e5540638280fd0a71316ea808e792ba2316aaecc725121e2162a80d5d91c761084212841f18b60c5c18583111bf639f47408157082606fca2782d898b7108c212950118b610846428bfd0516550c73b55d9ab0a578473c8e832a023a7caec8dfb2bda00e42ba95db0e06578e178883f110d5786210842305fe0bf431895df801e4f4aaedd5d1063639e2aecce9f0842108c20f8cbd008e578473c93d3061e197c73e95d3abbe0ef2a80d5e32a0238ecaec95e91d2a57ac0ab8dfb2bde576c32986572ba557be2b58e82abb75764af581571bf657b4a808e3b006e578c3a995db023a20f4848885912460904af78e792be63a7c3818724abe757aca808e3b084a107c16c80eb1b7a0accaf8c7c11d0157be210842305fe1bfc38687251d3d57b6210842301e603d417e8e78abd757a474a8d750932) (ReplayFast.packedGroup 6 0x104a7e0cdbb1d3e3ba61a383491dd237da7ccc6550e4d3ba673987030caa00e407a83070e4e20fc4914e9f9dd2398c74f8347069237dc2ba8e729dd3157c2a88df70a73056c73343399b7614e419c4e9f8842107c74f8e6b038a104a74fc571106b37dc021883498f31084211841f190a321c1f58b34906b06fc41a45398a723a7c6fb4539871e390c02185391ce615742b78e631cd6070441a87c506b514e662d83670a72398c2ab8e828a73010c66f8e3f18b609340fc87ed084207f40f98423089a0414385854b0f7e1f0473585dd1c96158c04183c11cce2884af4815900ca009a19cce4318b60d9c6dd83390caa14e47394b4581ea00e4af1453999be38fc29c83c12ba514e6210842319810ce67218dbb067237dc29c8421083e0c1c18495f71c9514e66fb8c5b06ce397429c8fc095db21fc48f87268a730e3c3f284230fe614e40ac8e730f22399c3ae8cd08a731084211841f1916331466083550252392c1f58b448673390c62d83671b7603d401c830d0672047441e88b308a23974211851d15d90ce6a108e5c80d71084211806b0a720ce47278dbb18f23ba473983430e1a0cf4182800f003a3e6472e80ad284303ac7e0c48f1ae13e660f581f31e831efc0e54ef799be38fa774c06b0672393c29c8dbb18f23ba4b078df700721084211830501e65834731855d060e3bdc26694051dfb22dc420811c9def01acb0683391cc61c0429c8dbb18f20c1c727855d1dd2583c6fb842108460c1400780f3003a00e477b96330b7214ec4728841023e063405a4ef79cc6157472c8ef7116650142678e5c9def00e441e811c9dd35834731855d0e020c1c220863f0c6238ec71f8ef709621c9c48f88dd0a7616e4a208e590d4a3ba2258c4cd09da13ac7358e5900f21a942dd853b27aa12c277bd60d1cc6157438083070006588c6fb8ef7103b20744594ef78c7e18c4731855d0e020c1c2208451099a1c9c48f80431c7638fc3f681f31dd21a9472c80831bf650842ed4ee998b6087c428866b1cde339637d86c698f358342108423084a0bf465e82ff001e007431f870d055638fc7748e631c9e37dc2af84210ff2109420f8413038a4f3c73596331cb216ec6728c7905163112774ce731cc6393c6fb855f00721bfc725832d0fda1f943e3872709da248c05a9091031a500272ac91f0e410ce66ba8339297a37ca6bac42108461c341a082fe86731894a5e83391b8a20ee19995e08c4b1084211833f19790ce631283392be518960f581f31b8e071c1c7871b08421f943f9841f2c0a37b43c7875b169d14e603585390c9e19547ac8e4f287a373229cc06b2c1a10842118d750ca21894386830505fe0d041a180f31cc614e46fb46259ce637cca1e8fe48a73157c01c86510c46189462d821f0842108c386830505fe005c18383411cde36ec66f8e3f023a20ec46e85390a7615ec2dc96331cb201e440b80512ba239526bac2e51c9e57f41a08f5e80d758341728c5b00d6196432b8dcd1e8e57f47af8307066e0cf41a18cdf1dda3c447058ea904e200dc78282ad2b8a216c848811d0ab61efc7a9406b80d635d26ccc00f003a02c25b7c0150161209e31c86310d3101ae7e08b6f00d658fc6da406b98b63ba413880d71f8200ecb068323047e216c848882700d63bdc77e8f410abe03ac6cc4f419e0a316c01d8271064657aa782c0f32c493bf6b06857501d658a46cc4ef798b600ec1388323047e216c848960d1bc203dc2af811c9dd33f0401d8b6f1e825834b1d8ee91bc236d46e295f92bca37ca774c03b2c1a58fc7748ef71dfa57e46cc848f1f313bf6af296349def35ec2478ef69dd358fc01d960d0842108cb208efd01ee157cafc8f0d0e1a0bfc183833d047e3ba442d9091023e066c3df8f04ac835834af2803b0fca07ac0b193ed2c823f547db95f9865e57e411f56418ad62f6ab1fc0eb1ada123c70d563ba7f258146f655e58842108c386833705fd4fe662d8273084a107c07582db0df636a27e0cb6f2c1a0b9462d8dcd1e8e382c01b8fc11aea5794afc823f04e64fe2afcc56101ee51daaf2c0d705ca3f0401b8c5b2bfa3d7c19b8eed04e208fc42d882700d64fe60758d8480d701340354fc1860e3ec619795fc96df3d0462d84210846583c65e863f060e0cd419d8b6f1eb237347768f111c7609c475482ad0476216c41396311b0a00bc7d88425083e1bec16f4fb198b6013406b806a852b096414a885096df108c2108cbd066a0c1c62d8425083e00ec5b7892510ba08fc138963f2bca37125b7c423084232f4183960f0c621bfc31c93c72c1a2dbc6f68de11be6157439287530d312dbe2118421197a583c3188639278e58347d88fc116de1d4c9fc86ff060e1c9a9fcc6991fc938ee210842527f12dbeb068423278e3f0401d8421197a0cec19a83072c1e18fc37f8c5b0fda07cc71d8271047e216c45a84510e4a13347978b6f0bb63f7ca2084d51f252dbe0e084210fca1fcc20f95f916dd3f067e08fc70aa205647ea4fc18ad215740ac8fb69f63108c2108cbd060e583c37f93c72c1a3f0439096411f6258eab20c7252c6b36bc7d8c48f1f6138ee2118421197a0cd4183960f0dfe0b9471d96350e4958fe62d827104e635ea7e0c7530846108465e960f0c621bfc31c93c72c1a1a641838fc11fca1574393563b9b3215746d756358846)))) (q (q (ReplayFast.packedGroup 6 0x1c0c1758f5f0692324a414c06b1d96316c6e6853906ce3bb466f8ea901ea0c5c210842518c631b41a482eb109d13c66e68cdf1d5201ac7658e0b01ea0c5c2128829107e13c429c883518c60d24427cf5f0cae1094502842118da00dc62d8bf7109e0a441478254906b14e466f8ea918b61084127884f1ebe0d2441a8c92909f00dc32b95f1047d14e666f85391d5120fe705856d0ace20fc7af48299c161c0c7af88290ace20fe3e18f5290531c0c7af8421084613c41a48c8b05d6324a278c5a303f207ac0b444a980f60ce403584f11b6a01ac6e184a9031d095610f825304aa524a254c0f5062e20a4149883f1b8a0d242548df2907f316c1b385388527316c2108423084a322c649829318c520a62b885751bd21f0c6f944f1905213c46ff85710aea3b743e18ee489e320a42788571177d13c6414884f09e215d441f87c11fbd20fe2ba856b0abe03d418b884f0cb200ec2208c5b043e1fdc0fe81c5107e08fc42987c31f8e3f5462e81631b5e013440b80791f2613a42e28c7128aa18fc2a285870a153176210841f06be104a41fcc5b04e61f0cb188dae89e3316c71487c3107e38d427882732c6235b2278c5691c4e157471086590076316c11f8c5d10a6189c333866d117238442c3846d08e613c400b85470b72171470b80790965317632c803b0882316c10f87030632157411f8e2110a6214434f86a518e2385a5dfc56f0f8238d2576c2052ad5213e66f8dfd0ae215d475c87c31d7d20a666f88292c72337cb028eba905320a4b188d79091e3b52414c7c10076316c414884f04ea3a42427c7c1105220fc25496051fc912a607a86590076110462d821f0842109438184a9124208fc29c825304aa093c636828f0522524a414c83f1c6a1c0cb1b8e2f0a72213c70b84eb0df650fa149c2931051213e32c803b18b61a94427845109aa1f14714484f8cb200ec220821f115e22dc428885d04aa08fa41fc319062e38d241ac28b180920a632c803b0882087c12782571d3114e62108423084a3304634828b182512a607a9476823f03f4382853a80f70ce4035807b1e22371c01d86591d8a381418b80bf10a6110466f8ea5023e09642b885751e4a1efc797425998b6087c2108423084a322c6498c6305d60a5208fce050076196476280f5062e02fc42d82591afe0d6408f81631e4109662478f18823f15ac41f407b867201ac0f581f300f637346e18db5038e00ec32c831103260904429885b10ba424412c836101ea12a408f8571053112a60cd82998f7e37a212cc0f5088231e414c84a9078209646e044a998b61084576425998b6087c2108425083e0bac1f58c5f04b2095c42788170d3e01cc155429981ea045a0c9c2ad031f57fc6e0407b867201ac03d818f00d63b2c1888c5b0842108c2128cdf106a3aa20c7cecb06c2382c21081eb03e6337c3df8ea91ea6072c15683c103362c6a03dc53906c201ec6ff818f1bee1efc6ff81eb03e63b740e5819b1645063e1568d5280f700ec32c8307017e214c434807b031e064c1568bbe83272efc1e0947d1c2e10842758e1b183a1efc26d8e28831f00ec32c8307017e214c43f886901ea063c15683c105da0bcc314829918b6093c2108b7e831f337c2b88c5c817f316c212841f017d01ee18386590076316c212841f1ce639ac03d80bf847e09d49fc82d880f703d4183844118b6087c20a8423084a107c429885b212222d408f84510326063c73183eb198a31bc1b582eb04b2095c42888170d3e12a405f8e3b00f635544144e6398b6108421184251cc539ae62d8421084610947354e7398b61084211842519be37f4735c3c11cc73304636824f178138fe42d88b508a114e621085391c7e37fc1888c9307822efa71fc421083e0ca46498c9707d2301229cc5391c7d390e3c183bc9c7f37fc2ba8ee51bef15c43df8edc9aa7337c75145398a722efc2ba857119be3afc62ec7bf1d712efe66f8dfc8a730c4462d84210846109441a44b1915624d219cc06b1c86393c6dd8339096214e45df8df71c960c4c62d84210846109466f8e3f106b0f0462e883519092efe0358e4f1b760ce425885391c96391c7218423083e2efc0ad8e671aa6398c17383e71989398e727815b1cce354c7258421083e336c1f98c1e9aa7010c2a885631cc639ac08281c102592efe21084b11c9601ac7218e4f1b760ce429c8cdf1c7e0f042118c8518b62bb62128c5d106b093c5d045399c8620d46fb8ef71c8e0d3c73985390e0619541838e4b0fda1f941e08aed01f61c9c48f887f05de2efc0e087c6977f392c1e08e471aa6316c2108425083e31b466d8b4b057608141dc8bbe95db0f043818aed05e514e62b48538906b390c0f581f302260d847a0883498e313a46384e8385e622244274835906a15c47414b419682093c5854e598ffe1d945e1c935115610c25dfcc5b082a0dac12781e31152108420f8bbf17861ffc2184dfb97e2093c5bf48359c96108420f8cdf1c7e0f0441a8b4b07ee336a41ac421183d12c60358e4f0672391c6dd8e431d3e3ba40358e431c9e0ce472388351cc603f43828dbb1d3e10843fc841f19be104c71f81bf038a4f3c6fb8e6b0f8212c46fd8e731cb20c6c7ccc5bb195520d66dd8fc1106a3f046dd8e9f2842248c3e08e730e060c6c7cc5421a12250843e08e72a843108420f88f7031a) (q (ReplayFast.packedGroup 6 0x19ac3348d019d0e535479b4c378c1e184474b94d51ee12dae2dd8d3094c7183c3088ea129aa3df2333c5bb1a6514ce307860d1da914c608183028097118c02580351ead012e7f18ebf1f7e1c0408c864f1f1a01dc73885311eae157426b860f0c1a18446838d091a02114429984ab009622ba298c21d044639b476f84af8cc6563a231c09102322dac7168dd91eae13bc231404b9172111402584ae88c7135c01a81190ca23b147df8077088a183c3068611186e341c6848d0114c611442988533095622bc025c81710a2012c2318666986f135c7628fbf1e16183c3068c370a4a30d2785d45d1cda0acc3e08f289bb338b476287eb1ce23c2c6ec848d1f393cbe3e08f1e9e5b182c30685e51a2537662ab8dd89e171364762860b0c1a3d2c2dd8d129ce302442774e2d9d8a02447c28f8d1e7a13842ab84ef0c16342a5b5cec5012207b40fa860d1c5a38640e48e250b7639c45b58edd8aae383a738ce2d033a1f047044e338ca600cc1204df18b76047a333c66728c63dca6dac3c128f936b6386810306860c0a278c65909e1241e3b0892d120d24be1a68244907b183c30685472952005c31c94628a770164a31411d8c1e184471d41198c1e183408c8fc50a8e52a400b863928c63de47ae84771f5d046608c8df10c16183429d8fe90e0204747ee84ed0c021f147ae818d03823cb432a855d1c660cb401c8db5024120762dd8559107914ee3df8fdd023b3cbc7c885bb107a155c7ae41199e5e3e44306809102321efc7ee84d91eba3b147e285bb0aae13bc68441199e5e3e4403b8edd0fc6183c3f886111fd204647ee811d1d7e3f146d68f5d0aba207401a86551bd20c1c49788af1e16056c7e9878d0afa14ec7bc800b08dd37a626b8450903b3afc7e287011e5e3e447ae84d7006a19542ae881d08a136b675f8fc51dba14a4299883c994f056c3c7900c925f0c941908f92907b182c3068d308a7718443078edd0afa3de4a6a8e9d043e23743808f2f1f22111429d881700960134a318dad0c5a199c0ab885127a63c2c2558e710eba0c94653411d9fd224bc7198031023a3f1441e8de89dc718043e281c69bd300c46f487c51e5904767ef860f0c1a1134a2b85471dc603cc18d811d107b3d7441e88b328093f7e2ba8f5c9ea703dc193811c925f3cbc7c884d31f5d046608c80351eb904667f481191ea63cbc7c88fe91eba15bc2f080910fd613bc6ec41199c663d742b981991e5e3e4426c892f280a3b8c45b8f4110823f1407b81189f8f1144a9b84f09f831834308808d0d6e132a7ccc70d06053e4e7968e731ce13cbe7d78f5d08ee3cbc7bc4f539d7e3f127a6c1ed03ea3a6412181c8849719941254f418c1e183475c4f2f8c1e1834308846d08de18dc00a84ca9e4b57242284ef789c21142774c0c12aa93b962738e6a9dbb3b943618edc9dcb182c3078d0f0c16183c3088d231cd63e44305860f0c1a129469d4edd9f5e182c30786111a4614546a04cb5996a229a721ce431be13b56082854c9d7f183c3068ebe9d8b1c2ca544ebf820a151a75cc44d28ad3a96331834504893a8e020949a9d3f0cbc11f4dbf9bae53546df4e998cc6554a739c66306a30d44aa94e6b8c1a1844731c6ab0985390e3078611092a11ec6b58dd71c7701642374e35900e5392717c7ab03120f82714c0632a25388620394a09c37202c3ca4797900a1e5a70bc0f50e060c6c08e946705e53846084949c9c0b0794a874dff877e0aa26fec67308e135b61598d6c9bef18fc15448e391c6221a6ecc5230bc237626f9c32b056609026f4c32d032e50026f0c79f0bad37662eb85bb09b234226e9c5bb1a1124de15789369b871ab43634db5a122248c3934daf858221c26d4c74b0c9535e631c826c9adb0ca40cb93fb0481354e35584c699830a9c31b944898f31adc2644c7185825122636c80b0ff531a60b0814f0401317e0bf85de98bb1ffca394bbf88120c0a502c31922ad215609c859a90531d3cacd4539802a131a278c03b0481001e07e831105e620d412040018002188c11d885310d221fc003400185de0004442885904710bb63118240853b0d0cac0429998b6108c20f827504e60ef40ab87811b510a4e00e80b4831f370c0c783110f82371a0c9d4ed08a1063e0c78dc70f8637a41aa86590076316c0c9962d0532378438582930ac6379c0ad95e91b8a374c1b382710cda014411f825d10c22152149c4210846322c64982e905250a662ab80fd0525064e6f487ed03e6128c2ee95e71bc2155c7cc418f831e064c0ad8de70ac60a620c9c19300761964120885310d221fc0c7829d1b823a6c42f8c5b0fda07cc6e2836704e20bb417886ff0e0a3784a5987bf0bb90bb61148c5b000a03f412e8de10cce19ac226870b1bda1974356864a853b316c1e0947d1bb2001c1b38dc502b6379c2b185511bd2378438582598b8a52ca003c2ef05da18a4003829c831f00ec32c81930482214c2208c5b0842108c0c783c104b233041a783671b8912a632c803b017d01ee19c806b00f612a47658e0b006e0c5c07a84f11e9a14e4414883f109f1f047af483f8cae1c0c11f82f1106b21fc429482998b609c41398eed02c6361229cc3390a723d340358ecb18b60d9c77688291ebe15cc3e28f529053108c20f83491c8514e60358ecb062e373462d84210a720d9c7768829106a) (ReplayFast.packedGroup 6 0xa0c4978ef09c7b35e47508e531af20a0471e8d889d4309fc7294e938cca0d4c1224e89864608fa73dc07309023a3a6bbc7e30fe21a0c183832f06520c8c18b8d771d423cc47878ee706e6058c3c68433077935de1918d771c7b058c7784d779aee3b1403983290c5638f42be8f2e9c7b183c5eb822f188535de19487c11e4518ae039847b0c5522162888bd48c5718ac7628f4b0ab61efc7ab462b9aee194c10e80730886341c307860d0c2235e47438f63065e15847a5844d28ae151ca548ecf01e6007400b86390dfe18fc2658f3d09123624a55836528920bc4442862b05821a947564d7988f601ca6bbcd771c7a35e472985751ce935e6089860f0c1a35e47448575263239ec7504e898c1e18347438f4b1cf7151ca54800f002e18e43188fdd27a535e60fd860f0fe2183473d8e871e961134a2b854729520e2400b8d789cf7044c0fd860f0fe218342ba93191d421134a2b94a929720e2431c94aa9c7b35dc7628d011cc936fe332892e9aef157c2b08e531ec634063328c37125e3e4a61bc66527f514ee30786111c7901ce0808073092a35da080c60f0c223402039c11d020201cc3e08f1480e7047429d862d186e36fc03993fb1cad01ce29d86390d06194c0394c37823a3a24531c0571fc901ce0398a63065200dc15981970482216c848811694c7183c30680f301ee153474941018a7618ec5318c37023a040261bc60f0c1a1c043818e9328ae39ea080d4011cae08747448a630c9e14ec31c86371a0e1a0c61b8f910096118c6df85331dbe3a4c7b2844710a21a940808eae9f23500472b8a630c9e1f8c3f88683022600dc1978fc51f221e3c3ad827f01c208fc1af88591e82243c9fc8e929f8b3a2402b8a632802395c61b887f065e3f14133864f0a7618dc68382c11d5e3cdc01b821d0c1a1844220857510a21a947b28edf098636fc26682af08a254dc4904c378c9e214c48f8fdf006e0cbcb09823f186e09fc0b18f90a83f1a2c3924fdf90a63a24327853b0c721a0c2318fdf283e08fc01d8f36a83f0c641928e7b1f220dcc5de4fdf8d06118c13f8fdea80314ec31693fb8082091a29dc53b103a3cda9fcc5610e4937fe2af8de88d3f21fc111885105e61a7c6ff4fe9869a575a7f2c03d1fc703ac0384fdf82ae3e4273dc60f0c2239ea7eec3ab04d9341e40e8d069fa70a0411f4fc586ca0dcc76880f505e13efe0e086009cf73b44a6a8e7a9d27183c3088e9329aa3db27d7c55d1ed93e4e08994b89aef183c3088d8f29aa35da7c8c60f0c223bcca6a8e7e9b7f183c3088dbe9f1b09d41408d769f1302041534f8582ae35ca7bcc6ad02013d760258e429e173c2c185831d1d913c2e77583111d85374e2ab84d51ba53b7e30686110106132a76ac48508f63d42721ce431ba13a0e1a288829cdb0114afd4db9809638cca5e8db886af03f43828e8280971834308804b00e61aac265800d06ae39b204ec2b1033a02721abc60d0c221aac265800d1dca04641ab8e61091a394a1abc7eb0fc639cc1ab87c69cdb526c6fc44458e021c92039c11900963f0403982af103a3ab2039c119103a3d14306804b0c221aac26580731cd600cc08c86531c1e39b4416885b047a111413f8d8902ae3bc2736c4cd0066026c76a86c31cd93b5630586110a323102736c60b18a92e1607e82f28e3f21fc177425b8cd6013413d825a888b194ca0f404b88c6012c222871f006639b238fce331dbe3c2c75f8e6502323b543df8b851cea22cc2ae8701121e1c7c3ac875b1cd23ca60ad8e489e170acc7858ede9e3b1f147984f0b82321f1423d8f15092a04746c14ee382b63c8a76fce331ca60acc3e28f129dab194c328864f1ca651747b14e6d805200d4a4d8e52888b012c23184451c661efc75f8e6c9d2f1ab41544e33808e526a222cebf0f7e111240ec49508f612347b4811d1b2d111601981190ca611147b18b85116e217411e827f05023c3c0ab8db2888b00cc08c8653103a11145c288b710ba38cc19583190f8a3b22222c0330232194c10e881d1e7a3d2c6838ecf088a01dc07e8705063238cc429887f102e2144179869f0d4a0efc756893f1d0e01340288d89023a3cda738c6a510a12e1608c87e30fe257745c24e3d9c7a535472b481d8f7e3d0440e84af1cdb182c7298e751cca15746234b8589224034738481d823220747368b8504ea0a040ab8d769ce33d447c48fd91f7615746f44e6d806604643298f4103f61f8c3f8838b278e1e3c7368ef11dfe3bd473f8f0f09ae09d42ae8f249cdb1f8c0f6827f16fa2e441ca839916f62e0419d843c903b183c30894d5103a2e1413f8e6d066a1fac0fa8373197a1f141f04b858c162e3240ec6110c1e535435682c1127e21c41e5801504ce0dcc17b8e6d04fe20745c28f171e3a13cc78a4e6d9de234ce23d8ef2903b09fc18e8b7a8ccf182c0f681f50c1a3b8a025c04b08c7046470f84811c2a047424d8d6e8097118c0258e6d103a199c653c7e30fe2329a333cebf0fc61fc4306878d0cce39c42dd854f1a6539c63058fcb0aca34da333c60d1fb23eec2ac8666903b012c2318e6d1d7e39c4305860d103a3f647e5854f16d5207608c8759103a3eea738c753201939b608c8f971ce239b43ad87591dea056c7c44e718fc61fc4aee4e6d9f2e3afc7c285591c5b182c69b4dd9892a35f2683c60f0c22))) (q (ReplayFast.packedGroup 6 0x4e446e99394adb716a454a56d982064252b6bc65b2d495b5631786e2acd7143c53f5569840a0fd4b359569033d567e3fb87f50fde01942d0844d2b3d5b4e03f807d04015b4608583cd05f95b3e02e847089f31ce422a84f90b095b3635882a6ac7f57ccb1f56cb81120802092d3d1024a009ab64c1a901695b1e323854aad8b07bc1c456c38016005405a4ffb892a3feab60c5fd2b855afe00a8470ad7b23b445456bb8e5a5ae63f487e109da1f1ab5bc72d0e31558e1fa9562ad6b16d4ade56b387ce2dfab58c66f0d2d5abe00c8470acd708141fa842ca6834d04b354125824a0592b56c6390c7e1b8a479c6090b821e6447956ab8a7e3a72b54d6a9162e0fac5ff56a987ea0f9c58d56a7830a0a9a1abc22306ad51d60b983ef28e9242e113822b070d23ce479890aad4b19bc34956a38d4e1b1a7eec6dd1fb95a8600980210169427638e8115012a4272b4fc59d0b320504238569d889a11242cc49f593e627d432549f193de27c4325569b801600540d880b4ac270e64b095699826e0ecca4c5697865a48828e9c31b23a52e3e62b85a918991f2e903847d23fd1dae342868b171d1d9e3b587cb0ecd35de04c8d76ad2b05fc0e4569381aa0802b48c085054d556e9cb935108f64dca469c5c111a6556ab47c5df03de1682b46cc9d0a1e328ab45d47324b95a26620850f18714e0697d92e708f64b729a0d38126d612049a056878d161282b42c5f72a315a0e1e582a4ad03007400b80d4acff4a7424a9294acfb050c1c6567b843655c2b39c1310b05524e1d8878ea2ab524c8aa9673244d2816502921322660c6c8e85679a33a12348bf5677a2361d6c88e56759ff2446c24a90f8ace70c6c19791d6ace311dc8ff566f88061034181566da9ca4842b35d38126ad5396a7291f6acd317742eb81832939599e1fc81a4a2ab524c89d5131a2aa44c2a1cd4390e4d59962f885dc89f3077c27c548588aa45529ded485277947d624a848923e9598e80f91f7092a4842b30c03b08a1597e28a8cf0acbb042c100565b819201fc04194012c8e141a6bcc6350c6635e2b2cc1890302152ab2bc1430715595601d823ea7eb4fd4ad2565385ce4aba7e7d2dd209611f4973482b8212152a11ec0331f9e20ac11e41a78f161a6a0d2c1a503a6069a5ddcbcb07322eea904c05f04d9473e1dd869aa2634824898831b239d590603f9640aca350541c6564f83120f8ab26c0632891592eb24842ca407407c90191f6ac9312c43b453bda11e4ef4835564780c2163c2395645a2fa41e48ce5643a4260c3c8e85631ac6230641c88c2eac8306bc056563f82c6052c2cf563b80fe06bc05a56398b6232c2901c47d240558de2c288e911750dc64948935111622ac1b881d5085958d61e882a8ac630e541cf8c0eac5b040c1805625838a02cab11c1090a99584e39d87689bfb01646fe5605810202c2afcc20b038d57ce02c8470abe31c0c07a82f2abd700541534357888e0d5a003c705000d0dbe303836e831f01ac0c7409d80ea02726ffc0391bfd20fe18c883e9adb00cc6b64e91806e3a42845d5cf2115308e2128c22aaa719bcaa954578216515a797c6591e5d3f4e3298fd29d1300dc7444de9806a37a23cbc4210f2d0a661a782989def00d477b4e95883a3a52aadc0c12ab517060bb85c084930894124481b8696206aaf2c3f72a153cb62f48f2cab8316c4ae0550d8bea5432a9ec2152a790a6e110829a9243087449055e38082231aa21c1131b714f660649442a79f20249ec4e9d8c1a4f3a73dce7b1d395786240848d23e9577632c85711e5d575e2e284c8aba703fc0964cb98e9e32e2ae8c66f0ce21feaae4c70d066e1cd2638c67518e1083e2f9820eab8b4df49bc85bb26dd566e31d86330d25563e030846ea0ef41dc2478483267941de83b847720d556060f781e7039155aeab585170a4234aaab5cafb0a2a2c12aaac6af0995554e353865b0c95553e33b8470aa271fdc3f7860f0282167ca87c05d04014ed69da8af30a2e3412a76d4ed160a146c57954ed8a42147468a5477a8ee45641889136a8ef0ca418991d2a333082c0628200a0f315bc2ba9198a0e753b48399477091241e2839d4ed20e6419c240906ea9db543ca3b94ed20f1543e8399062a9db51dc24d9338a0f341e49aa5477891e51daa72c47b091a480a9c0d38108f611dc9ce5381a70212349bb4a05940a0c5c19792c4940b28148c55155a2aa0c6418b9180a2ab455419792bca927524c966832f22b5524e18c8317233951de24a847d26e941e624d8483267d41ce83c908708f641ca83cc48d08ee41e2a39c49508fa498a783cc5b04ea09c4783481ba8ba517c32f881a831f063c6e653b1a94e4ec4136545783ea07cca10d5570605500630880c904014c6611384490cfe02da7efc6071a853f7636c864a994317bc25a8ca11f8f18740f281e90bba3f163f493dc9f2702f428c86cb09f13e4604585cd09913cbe01d8fc69e4702041544c6790061e324a2c211128a56ac3068c669d5f082c054816e9d43083421e4d79a7a205926bbc2052a9d340638182f0925f0cbc18d8e4488c7118c76a80728c570cdc180446380e61a0c6bc862b08c612240ac8d888c5735e46808e53006e3b147a580f70c56194c4978073091236246bb95ea9c7b06fc9f74d018d0634046dc492f9af238f43328c371b12) (q (ReplayFast.packedGroup 6 0x157486a528d855e4a32bb6d0a9032e450abb5d09f0562467a8ddc2b3055a4a3c13a90d2a197432c8dd5769a752157c8ce50cb855a0acc86551358aba15d489a827523215cb68a1827529864daa928d13524a244f289ac55d0aea44d2925d24b23d609d498b56b7897a5adcbb38a8b291112f63fb87e90fea5cb47088109097a191c0135767a28a44e413a9645298615c49b55143a25e450c13a917ca17b47dc92a827526a942a685e90a904ea440292dd25b23fa09d49b3488597ce22145e7576581d64922bb1c08309d602d2924c6f524912ede1cc8bb6aec308640b74cc7998e335e1cb83a319ad3fbe7ff82791fdd2f165c08b9107322df25d9cbd3178a0e645d9571b858a0b6a9b9d08f205e09d48104b5588221fa43f0971a969b2d345aa5083a6e6420abafc0c701e15d765e48b0f07ee2e32663ccfd0736331abadcbc917720e645f456a7ad4e2d9a69cc68b0d1234e28c7c56d0aca154c8c74b1b87822c6a8ddd1bb056242a2baccc2716460fac60f528f85660ab485a51c7a1de47bc157928e9fe30ab47f851bfa38e46ec2ae91beaeaf535c6a9508d8ade155c8465599ab320d82708c7f70fea3842924d3cf24915d5685882732185544e10b840d293d4926a89924905b55d46ba88fed2ea70ac480a5751ae8e0abc81357479fde09d47ff573fa16209ec84f5723a28a09ccba35249818e50928b2c6792e7e0b2410b82daa2c34f449385127a38e15d48935031a2c245a42ae9164a0530e8c1cd8c0ea02f1fdc3f487f50fde009cb919488a02749248149023202609e480b5029a05209fc1389030a05340a48285249a4920a0c13b827d2365492692491a304f6479a924c28104e6492290cd13b0abe4862ba7d48905b55d3633c9448ae971b8416d57498cf20b24a24502984ea40a2981c5950bbd4b9697285750abe4c0a972d2e50ac24b7a805d749200e402c2ae9010ae935d242ba855f21195d26838856120d149462af921a8527003c1495027a07609d4813502ba4a2417c80c82752055494692891f104f64692928c27305024942ba3d14504f6489ca61913aae8b47e4897856124015d0e0c48e20ae8319bcb9ec65b0d2d5c96ab385b697772eec5f556bb94d6146c5514be397d216a45f1502dad765c94816901eae4b09dc13e91aaad77490c8f0827320955a6e1f596fcaadf4a64ab7502d84e240b2b00d2dd2096125497d504fa48a4c1c13d904eab3f1cc463355138dea580436297410dbe1a5c07680a90142567c83986e10dbe1124236954f2e4a006400b951329125aec29f84070315567eb0086c50dea4f3c16d86df0d2e567c1dc9716ab3f1bd4b00953b279e0b6c2db90730dbe591c37080a701521b1407684492a9e006400b94892b3e101cb5d56018dea1a9c363865b0e661f843f4973d0dea1a9c363865b01da18b4b4d86312e821b84839846d2a9e5c94b0085c92a255d0637a93cf05b55cfe16482db04d210341d4949ead371bd435386c70cb61ccc3f487e12d365cf63e38411081a5b0c16d86e12a9e41cab4dc6f50d4e1b1c32d862d01da03949e782db0dc241cc3fb87f52c8e553cb4d82009a331a2c3448d18ae7745f4247900eacff59fc13d8281233d59fe8e2827324654a6694c827b050246aa94cd21104e649aa81bd299206e40ec2469038a53359fc24d9298ae735ce482f9055091a4162b9cd739093612549895739a62e123c9945737a7a205b2b00d54f2e4a005c2a553778e2e4dda66ec075055e58025aaccdd16a932d61f58a4096d3200465a950a96b32da428d851516b12da65b1850f16d1337666e83f118595cd62db947aae6705940b581390b6d5cc620383e0ae5f4e04246848125b1226644c88791dd130761f583f7183912c63ff84b1086133661f88cd8ae5b1fdc3fa972b8212151a60ac73918295ca6008801f01695c9e34286eeae4b1fbc33b969f2dc5597e8c7855d22f533eeb2f8cfaae47042438c423d8ca608f2b5bc7e90fde5adab90c80108615c7e3988362ae3b34542278d34ab3f1a9c3fb87e90fea56bc078820109d613b4050818b0bae161c29f959f0cf2192a94cc48f25315c6e3e3834f039d2d36b538b4d07d22ca2b8cc4ed01e15c5e3f087ef2c2d53fe39887908dd3200437494ff2a0d5a9e1fb83eb184108f6157823ca943497cb5394a0ae2b079c0fb80f0acbb597418257139a9614546965711842a1f84b87c5b127d94bc626b92f0ae1b005c0c5408f83de07dc04793d0896312c43b3570b894a4422a8cc72d06c117ce2f99518ae13178c47957078a2634aab82c5b102d15c0e194918aae034bec3ac92fca7334bdc9cc875b272d4a968af92a5062e476a9bbc10f0a95414e829847d25c9480e901832526ae4ddc23e9088adff04a4a5256c585ee5b141ef56fd8e760e64b2556fb83ca1872b7cc46900c95bde008801f015d2e163818b84ad1f1fa43f7968eadeb4cc4240931cade74bac983847b25c159763fb87f5020e5972216c7ff08595bc6962831124255bbe8f692af06324caab76c70d06015bae0648506ac971ffcb2556e9818a01929b9d3730922127482a5373a62e124c82f5083a6624c5424a905aa0ef41dc841935108fa4dcab73d08326a212549cb56e58cba5a92b71c67708d95b8610c861aadab18b4b6a56df950a143c53956dd9496143c52356dbadb62a9a9c2d38526a2) (ReplayFast.packedGroup 6 0x1b2c28c86ec9d83081c7605505826e08543a294cb076605a46d695b0a8970ee434d53c387664cb2760d50501bd39de219878e8b2b578c07843398d86082c064859505ae4f6419c84490daa4f7430886fb0d723a8c9e1974102b2512c3f984230842055c09181291c360bf4ba581cd0f8239dc76080e0ae97070c3df92ad1cee0382ba0c20b2bf21f140e456ab803e1322a25d4072b5a190c9e1459581d60ce606486d527ba4f6430896c1041603c475780a50b2a526c30886d52e9658cc048880500f606fc19c86bf08923a74ba096ab0b0e495ca25846729b1512ea258299137d16563f9867b0d564f0ca2082010b2a3a72ba5c80512821fec3cf9440ae931cac63357419d3a0244a1d807b28c206fc92b45958b2a018423957318e86167ab97c35304955c9e2029592ae371aac265571788da5b8c977c67b0ff53c36ae886929d832ec47238f0d06323b02829d05325dd13e62d484f8adeb20342da861aa753155c2b793a8adc3049c091842529a208040bd9522adb7595ca61964497571a145d545fbaa7617eab5bc227059d17ee2fd893b2d6d5b5e008801900e15adeab682e2aa9355241c656af80ba11bab42c207085d21ce36682bf10e6560e3fe9726aab31b3caac9583057d13e636587fd0d0a1bbc48a891b11d613e2b32d50501b94f2e09b816489f3236427c4c978e161512649cc97192630141f38c1e99270fcc1f48c92992f309c9e58c96acbb1a143b45657aed24daab28c63d2d5d59363658120ac9301c402980590a15572e28c95caac7f24ec171562788e601749ee559f80b201c2acccbdf0d0a2f72ac6c7392a0f59242184cb988160ed475041db828632e49fe8cc32ca1074e1f4828b10021b340e982bd03ae076cac641d390ea514444b88a10792074ca83558391b221ea231c4630231555610a85b52a4b20349f6412190025494215411b8cb2157c07b95ec80070484001811aaa630eec1da8734a71f473c171538d8ce61a5a9c0c65b0c6e1aa43c386949d173a2c11c53758cde589a8d8c44923614d0610881292b5a071a985d2dd09224bea942d3812e5e4b8c23b92eca4931e84b9851658f3e599285ec6f32dad3f4e367953099df00bc7e94cdd8f3e5a12666c74f2cad330e33f964c97771024ac14bb388964e3219bcbb317760cdc6774bbb872e0e8c6664bb5840a12c219bc39b198508f63f092852b4e4a1411e93072e2e4924751951301ae1fbc07586f505b65c6c8b286df0dc257cc9968cb119ba2ed45f1930b066e42f25dad2451776556c67d97130a2a0e645da4cdd860e33745f1918f2e5e122c9714cdda5ee4b8487084dd19b94a169839284a6175c4c1d18cfaa60f1bccba05285a4923a8c353823d2a261fdc3fa87e10fde5c5cbb28211029a0564036924701ce1bd416d974929fa080436f86e1265a57cc942930709de1b1a983c7ef011655542e89724a50b18c4399836306be101cb2e52478f8a1efc1b15245a48a09fc13c91aea48b487c1389274a487496413891faa36319dc325518fa5f6490c13a91e0a1ab4d8489084d7271d33768f1924521c24c1c942803304ea337280bd26b04e2484260ec27904fe46c25aad247261609d48f2423d8dea08f254fc40d05b523d627488f4910b2a5c54f8525151d1cb66128c1d163d12f613a911a890b0cdc99c848526a90cde248847926e908f69e7823c85f709d4bb4423dae9622145aa953b0fde5dc4ba0959f24921fa43fa87e124e64f3c03783ab1962526c845823d097a2f8c17d8b4d24965dcc23c931a85f72214a9d87ef249249ccbb88cb12e82567c25e96db047a01bca4d8157279e1b14353833706c208ac17d974e866f1fa4396833729420f741149488897b2214924823d0fde49ccbb893cf16aa54ecba0959f2ab65c4cb7a975d0d164dfc23b9362847b1fbc92492732ee232c4036814b02ae01bc9e78211110a1b14a9d97412b3e1f143e08331047a5b6c3fb87f501d6039c16d84ef2682080425e808b231e2a2c80b423d86621f043e284070fd249243f087f50756422c037949b0fde49ccbb88cb100da052c0ab93cf042222145aa86c52a761334ba080d70fee03ac07382db2e3613bc9a08201047a112c86a808b2992405cb5b89b696ab17fc0548b54a4e70164aa74885a79e2212854d20d24ce09d49cb4885ad464924442974b041618d431987f70fea5b5406395ad1c23052c1004885ae965a8c33187330c6618c492487f70fd21fd4b6a80c7110a0844037815702960eac036959904012216b5196d5018e492431695f30cc61ccc31a86330c621fbcbb897412b3e1a9c3fb87e90fea1f843e283472dc20844037963f029625141d58e110402130c845963b110a2f8c8548b5988f212442459374910b4e145ac888524e65d9c950d1431a1508f689093ab243a49cc11e92a0aef31554a64856b0aa2464abbbd1f121e60abc948524fa662493c13a91eea4e749cc9d55775a91613ba939d27304ea4872bb8c16324914ede9db976f1a292f9e28d8be6a37746ec8de82b121554936926977123d95dce23b848d263d5dc613a9328aedf4edc2878d2aa4b719dc27e95f291fb17ac458c8fd116146fe26a9108a287179c69850d5818e1fdc3fa80ef02120804867c08b0ba2062a854d25b215242f48a1819916b142b686590cf237e0ac4856855d2165433e15982ad219e))))) (q (q (q (ReplayFast.packedGroup 6 0x35a473e8d4c8c2b17342e584cb107e180c30a86131a9e13fc27e8d692c8e39f41008d4d9a9a35726b4c6030ce619ec6b387fa9a9f180c23697170ce6359a47ac637097e11b2274c4cb0c0a181c28e8aff0d56181c30286091a4234ec41f944109925d8400e8e7d02b218e4339854d1bea3d6a265c4cb107e3d6c47a8f090c1218146a78d691a4e351c2908b03019213a26b4c83f1eb616bc34d4d4f899623d4355844b0b6220fc7ad8f090c12181454d8d272f5a1b545f2979f0ce619d479a95910a163a142418c8103ee361c12785a102c633549bb940c89d34e34b58850a899716c447a86ab1a9e13a404584cb0a6e1814698848f0aea15746c685871ad136360f8850b0daa20fc7848d8c9a9f23d429b86050c2a353c2478d310aea15746b4cd691b3536de3f784fd0b41353e784883f11ea182430286151a4e07a42c3850b0fc21fa436a85371a6215d46a74d8d88ee5ac47bb4d4f83d6180c2d981551e1a38c2274c8f50c12181427485b11a4d13a627485871a9e07f43fb850a9a9f23d4274858b0b0e112c29b86050c06080404385b1153634c42ba860308ee123c7098d8d020a1bc2274c8f50d5614dc302860309d251042618db70aba342426e8d4f08ee5e9c6ea4db78c063584bd384771ed513a66db88f50d56112c41f8f090a6e1824302860309d2388c2ae8fc31ac2378c2d88a9b1a4e5eb425c97a70b4204f401f97151b36036458157a78b1e13fc1004e238c0a16c46984db78a6e195447a86ab2f4e13342748e230aba14d447088b3280a114401a8db69c471aac47a8df50a6e3c243028e230aea34c42d7847729de3daabd3c6052882132404397a71c46378c2ba84dd1a115e9e32a855d0a6a238445997a709ba00d422857a78c06353c100858f08ee37526fac83f0a6e3f0c718855d0a6a23844599405099a1374a208dee91eb16c447a4dab891e36aa6a6c48f1a9923d6bd385371e1220fc3558df509ce172c2e297b10aea15747118fc31ac2112c30188f51bc6137453597ad0f721fec27e9566af635e9c78486ab1bea139c22586031a162a2c26e89030842353c66f806b1aaa355c67387c50782356abd5c60312055e9e29b86ab1bea139c2e28609288e5e9c26e8de30aba17c468e4df589ce37d29f4d5d10c9537d62d88df527d25eacbd353e99bea3c2441f85c51aba3d6c2e586ab0896180c26096bb2f5e112cbd6813d0b4219cc27e93e90d255ebe6ae8f090c06004448157ab8c12146c6954df59bea17342e585c50d5620fc78485371eb63d242b08e0d2f5635740aa8159121a361c27f84831e695eae6ae844b0c12180c53e97ad280537d62e697ab1be95eb633887470c9537d668586091a3a04e46ae851d1bea2bf2bd5c5cb107e3c2430186130b5e3d6c6ae95d10d315ea637d8f5aaf4f18242f88d04abaf161c2e295d70c7e1512bd2c2c1198517ae6d885eb11895e8e08285f50a8d5e862408f34af33126c6c357958aca3d52b10cfdd0a0a142c04180d1004d203640686169ddf1aac3254e518dea1fea6d8c6090c0a01e435284b29b531b5428449038d8e1b54402879f0ff61d1c6d4483f8a6e1234240849b092e3cd46c38f4f1d46394441f8f49120615846d8483f9d02161c31c867f0a92528ca4e8e851d9a38340798275006e20fc1b381631ddd240e29a88dd123e239442e87010c9e240c6d8541f88da57cc6d085871b35240e01b89029fcf13fcb674fe184fe58827ebc5590ae63d24af48e0c9f2b010cbcc4f7b8106010c0584f6189d6020c05848fd8ade23f2256c6090c0a12b2784cf090a6d3d4e15c82dc8a6b181430387010a693c26316865b1ec2123c246848b08ee36ac7e88f771cfa161c7e186070e0218142ae853511ca21040ac81631c623c2401c8f529ec3196c3168f5b0902126c24b8f351b0e3d847a74903865e507c4814f619cfa161c7a4815902c616cc2d88e0d1dde15843ad8d369beb0844a004db182b238326b4c1591c4514de7b085371ad2180c247848d091611dc26e84db099e36c47f38fd71ef637d47f08f950ce637f427e8e7d2c6616342e587b90ff53f2607580ae9c6f01f404193dc8c9b09fc74445eb91fe17aa256c077095914debca8e371ec200e4247848d091611dc6d88fe71fae3dec3398e7d0b0e3f242af853711c222cc228864d2f3f16cc34c579d81ae01c229bc6050c0e03dc29b5795af2a3d82bcdc105004d5e5e2d88d20af2b5e5cbca8db0af3306fcbb148f5808623d2bcbc48b02b23f5a47ac1c111e95e562478f60af271c1417857318aae3cbaaacc06d293152c62d997308e3f1b54a58887081830304aac400184e20d9c11c800110a618a438f57918be224eabc7c72b0e5e3f72bc6c4230e8a1fea63cc08d18f15e1e0319786af17085430c57898d221a3c32551f58e861e3a8a9c8110daa18740f4850aa25f004400f80b0a03b44bc197831922a51f2e80e91f50f955e1e33f8470a03b408c80d847b203947363a5859ea25f44bc18d91ccaf0b18dc3178698af07555c17f470f8e261c3c3fd57818e8e1fec38985a0aeff15648fc52178aba485abbec34527e15dee33a826caee31c2438387faaed31e841f15767a8821ea435b83e0a9e7081c1f4842e9e070304a794f019e063c041005765908a228c214574f8e821cfc325574b8d5a3c8aad8c80b29b21cfc395878e8ddb) (ReplayFast.packedGroup 6 0x150e7e8848b1eb513a60ee8f090c1218143038d3b1a4e13a42348467196e32040fe80c9019a2c0c28e85211a26351c2a1800f0a9618143018d3f0e1e202c6a445438c0a2a6c3038d3b089a009c2a186bb0c95320665b86050c0e34ec274859303ba14dc6408d130a36351c68f8d31089e52cc7a7856d1c19347e3028d130c061c4c69f8d311a92113c4058d44990318243028d27196e4f743038d3b09d2164c2338a9b089a077441f8f090a6e180c25b864b0e2634c468f86971a7e352440587fb2f1a2f942128c5b19aa093c6404d3f8c0a34c430185ab1ac620143874d1f9fa215a47ad4cb78c0a181c69d84e90b26182469381dd107e3c243f086d51a625ac4302878d1fa216ac6a444e98c0a182469386071a7611340ee84e90a161fbc65844e98c0a2a6c3048d270c0e34ec0ee8f0903ee03248e6859f16061fbc3a3851d0a0a192c25b8d1289771aac26441dd8c12181430384bb09d2077469d8d2727c632dc2c385052dd61b5416e4cb7897613a4304860503ba349c54d86071a762a7478486030bde16342338cb727ba07f40648b030a42351c05b8d8c9a073f0c2ae8f5a996f181427481dd0c0e34ec3048d270daa351c2908b031a3e14dc11e8cb70e3a16cc6a445ef8a0a141c3f781f70b41077669f84bb09d207746d286d5089a3c242f788f10bea1854b5d8d028bdf12ec69f84e903ba369436a8d1f107e14dc30385871a82146c68785f5260e17ba6d2c60727ba14140f880c90b0e2c0428e950d1a1d077669f84bb03ba4f740f887d38f3e177a0eec4bb0fd2317c69f84e91b4a15042c684490bb235a46d4851b0bea1b543f485e11a3e13a478487d303ba0764b5d8b6119c253b47ee823d0e32327c172947507de506c4214da989761fa42ef8183030e34fc36a86d909d236942a084690892176455180270bea5c74bd74da58bb2181c3cf85f50bbe343c0f8851b27ba1b546a04aeb8a0a5bac36a8b010a423502478c5050a0e1fa447845d98bae17643f48aea9ad30624a974d3f8c1213a453f8a7d0c0e348c68f84bb107e3c2429b86030f3e34fc2fa8d051ad2177c0f985af0b665dbca0197852f5935a630484e90a6e3c2441f84bb1a3e34fc2fa879f0c0e348c2c4853f1acb18246828a7f14fa180cbb7844f100a1b446a2cd5d0ff534fe3048cdd0c0e348c2d187d703b2540c2d98d2d0e3a32949e78cf12d4e592c690c3a317a9347e27486091a3a13a43038d2f1a3e13a425d8f0915162a343d3879f0daa3f7469a853f0a36175c2fa8d0a9a3f13a468dc6051a61340e29f8fdc9817181c69744e9aaaa13a257fc40d0879240e40389028b5f3e3c2678f5a89d316c425d84e90be2181430385af0bf234322d7c6070c0a1824690851b0a3a34f46d48afe89d316c430286070b5e13a4686851b0a3a34f4ae18afe8b5f12ec2d78c0b1f8d16be2d8883f1e1214dc30486070b5e340c68d86031ad217ba481c5f12df645923d3c50527ba161c23381f10996177a3d1c58d0ff51506b47850489971e8c3d3864a89831b549ee44bb9a3e16c425d84cb107e14dc2608fdb1eb6136c2b78d0a89833c242258d1f0976240c26585371a7e37546a28609097634143028d13098229ac68f84cb08963c2429b86030b0e15042e8853f1a163f746f1856f0a1638ac6b28deb03d20324a3486f11b4937563048d050c0a344c5358d450b0e150429f8d0b2c42378c2b780431c553516685855d0ade3ef269fc44b0976347c48186091a0a181468984bf1aba182468286051a2629ac78497aa9207347c25d8f090a6e180c6a284db09be373c6ae86ab2c6634fc0418d532c661aac6ae844b0c063d242ac89029a8b132c68f84bb08963c2429b8f5509ba37ac3559633288e37542658d1f09763c246a28fbc9bab3594301855d12072a2c4814d458d5658cc6b286031a7f16242e794030d8d347e6a286071a5e347c3028d3b097e2a4c25d8d0f0996112c41f8f090a6e180c2db86150bde5d3c22784fd1eaa35743c28d3f1fad351626595729a7f1e8c3fd4d25842a555430e88110a36351268fc4bb09962bde30486071a0616be30386091a46146c28e8d252b862bda25dcd3f096a12ec30386092b52348a25dcd3f1e12180c68f84bb0b5e35a225dcd1f1baa34fc25a84bb09963c2429b86090c0629f469687851a3a384c6b28df51f7a15747aa4df5889637d2709c6091a7e12d46ea8d2d1a3a347c3c28a7d0976112c78485370c0615bc2ac8d5d1e9237d62e7853f27d1347e6ea8d3f096a132c41f85371bea18242d785ef1a3d375669f84b5099620fc29b8dd50b6237d630485ef1a39378e2ba85731ea937563a98d9b8d861a6a6c6c8050ff535a6ab888070f3e07ac3618f0c9a7f13a42d884cb107e14dc3028d3f0bde34c26a7cf7708ee3d6a69fc6051a7e18246938f090d86351cb5286930a4219cc5818d4d8192142a69fc5b309d117be7ed856f1eb513a630286072b5234ea265c6050c0e132c27485ef0bf234ea636d5551a7d17be30486070bde12d469148f5881a0b62274c4cb0c12181430384e90c2a17c46868d210a36147469e93d915fd185630486071a1e348c28d851d1a824f6458044e98996181430384e91a1e185468644e98996112c304860709d2172c47a86151a4613f46a68c6d0a363502636c60715263c2430185b72e9e31b26a6c83f0fca)) (q (ReplayFast.packedGroup 6 0x34445b88d61196604540a8879f2f1e1cac39787c319a659a4a3084bf1aa22c02669c79f2f1e1cac39787c327e659a40f984bf160307443fd41518c2e181c2818d1116e2358465981151fbe181469d81dd0c06359c6ad8e0728c2334ca658da1020608440a890951602360406c8dc899a718143038d3b19a64f1c76382e719d606243d583de9b431d14a6581370e1a14c40c48d69285a14041004d878776353a6b3c3f519f21cac39795311a9d358630b85031fbe1cc40ee4d4f842610f2688c6170a06181c3028d3b03ba08246884d25915610ba688c17f1d3a17dca308ca18f82072a30bc50303ba181c30b8ca12aaa34443df8d249a8b1e7c2f887fb03d61872636c6731cf9185e28186050c0e31b22ccc7bf0c39140e28185990c2e18140648b030a42351c28e86c31a25185e2cc81e92e1d18566a28dab1eb5140e2cc81e92e1e18542cc81fd0c060774281977101921e8c66a85050896353c2c4861714de177a6acc59f03b9353e28185990c2a1e8c3f381dd03e21efc2ed4cd58fce164c6a047a3819207f40fb86030ff61e8c224846703ba185c62fc66109951e8e2d085cf0a09185e535851d12d118562cc81f12a19140e2cc850303ba14043df88f08b331e8c30b86151a9216640ee860319aa161c2c68c5f27ba12d45358d4f0efe35646ae97710b3d3566301848d1f86359c2ab87fb0b963f6a6a7c5a31a2e50b4670860303b21e7c74e87fb16c2107c2118d5d19da332c246969a98bf166430a86170f4633542c78587089207743f487f70daa13f462f85d91ad2353cb728d5914d62d8467094ed0f86251411e973907de327a6acc4fd0bea17626a7c5b30b313516246979899ab0774283850b1a8a1dfc66a47a39a92077409c87a31a9e141c2858db70e16167a6a7c1dd0c2a16642c3858d1a9e13f43df85d89a9f1e7c0ee86030ff61efc0f985da8f47133430a879f0c2e166430196bb0daa113c2858d5d0f45185e2d885988c2b166430a861727ba141c2d886d903ba181454d86612361185e22586150b32077430b854b0b0e008c2858fdd0cba335230bc5990b62185a6a4c6dd08ce142a6a2c1dd0daa13f4b728cd59a9e1234bd0461783ba18543028a9b027236dc28584670b3d18562cc861503ba185c385870d0c0a180c2d881391b6e5dc42118c5b1aae354466a836702b6356230bc1dd0e16180c09c8db72ee235842af8d5c8c2b16649f193dd0daa077431893750c2e16be0ee870b0e1a1bfc2d786148c2f0774385870d0c7e1bfc2468f3b1d9a185c6a284d31b9d351630286071e763d246e780fd0a7a4f5425646178c0a181c7c48f3b1e923aac07e853d27aa36c230ac6050c0e3e3c7708fc301fa14f446f88c31b6212b475e955f1bdd16660ee85990c2a1fbc30b883f8e16520230bc7ef2d3a077441f86611fb918562cc81dd0c064f74285861508ce185a65bccb71e9e125c7ad483f8c0a539c54d46178896077441f86170cc21aac2738d1e907f07743028a9b0b3f112c3308eee8b330774301859927ba142c22584b5097e119c537859f0c2a192c2278f4f107e5aec24b97a8907f1efc30b4615aee21c2c6a2459f8a16119c9ee84bf096a112c0ee86030b3e20fc32586151a8b1c1c0fc859c907f20fc69f8a6a8b3f112c38585c50c96185c535459983ba19840ee85990e161fbcb4e86d90dba167c3254cb7891a122c7e84a6f8cc207722ccc7ef1a9216622cfc59f14de17c430b4a6f899a1b54b5d459f8fd2167c0f781e727da29ac25a93030a0d167e36a87f70fde167c2ce84fd107e328455185211a0625a410894010b9203ac277483f94d629bcad3852112b9185626587fb27ba1d1c25f864a83bb32dc0ee453f8c7218f423385de8307060c01344e9877205aa0eec1dd09d2150a29bc53f0a6d13a66d484e88a6f1d1cb4f44e98c1213a43038d2303ba14dc30a969f0e8634b43048d1d0b563ee42ae8f4e8c2b57cc0ee8523107e507c2478f4e8bbf3f74282850b097e07dc8e6864a89d3077427485438a863d3c23b8f6e8a8711fc2458f3489d3177c27486150a7e11340ee8f090a6e119c2a184b5097e17143258a6b1516113cbca8f4e8a87185423385df0b2613a42268f090a86361c245883f15d64f7406486971aba180c6a24d878a86185423385df0b2613a422681dd1e12180c6b18f4f091e368457593dd01921a5c6a2c69910161fecb6b84ca95d71b54b58461589d2077430a84b515d6150c3398d8695d7181c57545df89d235142ef84b50c2b18546d28da98ce6150a6d2c1dd1b0f39f4681c83f1e9e123c6d0483f8932122c6c345df8c0e3514274883f1e1214dc6d285df03e24f7436a8d2f2d62340a6d2c4e90c0e35145498a95107e3c2429b87e9099614143398d031a5d36360f781f71f8a177a6a4c7e909fa56e42ce4d458272150c0ee859908ce3c242ce87430d3135060f884ff0bbd13a60ee8f090c12181430384e9196e2a7469d8d27153616642338d411a8a35242ce80c90e8e2c0c325851d0d7a344a6a0ccb703ba13a46a04d49996e18140ee84e90c0e34ec3048d270b32119c54d8a9d1e124f746a2859d0e8e3bba6a2c6050c0e04e469d45998b3616640fb87ef0a15350630286071a761fbca404d3f842a187a68fd6ab0c9532de0ee86ba8a87077441f85429903025457644e983ba13a435dc80729cd) (q (ReplayFast.packedGroup 6 0x7ac21184250f461f5c7888dcd00f6337c40d8ea905161f1430e8c6a81f30c1c3d385951c9e357462d84150846109420f82391d96094c5f78c0f04a2373403d8cdf02263aa41e083c505763c441a38355037e3bb47af8b1904e2195c38182050476067c429884310fe208c07c82f084a30c1c2ca8e4f084a107c01982510482580cb0d425184723b2c12880f51c16231c211825304723b2c3d385951c9e316c1e08f11068e3bb41388b7c84a3214c2ca8e4f00663ce4211825313aa10945f78c5b043e205c1288b7c84a708e476587a70b2a393c62d842505d20d9c77682951e220d1c1a48e0b00f63d7c01b8f391242214c12989cb049e2682129cc5b043e109440b825704a62de214ac8f10f4d08e618387a70b2a393c62d821f0842108c212841f2c1601ac7a38033088e276470583350676583c1a18eed1e221bfc31f8f5f04e20a9432b82391d52214c42c890f149e294414a8bf294a30e643904a4f8846107c60783eb02522c624ecc423060e213c5be85951c9e316c212841f13b1213e2ca8e4f18b6109420f884f13b309d416d86fb1eb1213e21184212c163d1c22385951c9e316c03580331e7203dc10f84250472214c40b825716f11e9e2ca8e4f18b6087c2108423084a1e9c4278e0b00f600dc79c87d717e227641278257149e0c1c11c8853102e03d407b8ecb2c163d1a527c595109e01ec3eb8e0b1c9e10845ff83171f61213e3d38c5b084210946fd881b98b6108420f87a30fae3c446e6806b037e3b2c2098367068e3bb23d3c5950842108c60687d700d601ec3d38eca8faf165472780912bfe58ba3d3c423084230343d18f110b2a393c62d87a7068e3bb41388bae8f4f108c2108c0d0f463c442ca8e4f190a0c6442747a38b2a393c15688c68b2b1e8c7658c5b0f4e3bb41b385950842108c3eb8baf16fa0a2c46347a7a97a1e8c765881b1c161e9c1a28f110b2a07ac0f98dcd038e065c45888f18782231eaff8ea89163316c2108423168120ee1898197166d1e9e212841f05b2509c121944e8f471e9c41d8eec8b2b22c42ca883b1d9516563d18c5b084207f40f58425083e16544638b968b2b23c44588c5b03fa07ac212841f05ce0b642ca8f5904f62e645c98b79068a0fa478848f198b607f40f58423084a107c5ca88c784f60b647ac8595a87a1652458cc5b0846109477687a71d960d9c5ca87d798b609dc13c8d852bc63d623d3cc5b0842108cb05806b1aea18947a38f391ebe382c22380f70ac200c419387090f473a8c6c24709843e0134add46df982230941cc8c3c8db31dfca4b4617807e574c0d694068c2b011c46345ef9d4603c22efc60f0c2212d22ecc5d91ead176e37d86968bb318447d4881d08ee123c08c8f731bfa369a2dfc7bf0f8243c22d7c4332395163e10a81688a8317942df41dd876e2bfa0c3c4250dbe1fea0a8c609030e0544302854103ba181cbcb418783ba56a40c344b58ce611b20c3c18703ba15042d8815115ed061e2f881dc8307061c0c141dd896a150453781dd0b1e1dfca77458f8c0e18240a88d23096a15042c7858714fe29f43028d270c2a16bc3f288052ad64edc4a285f52a7116be0a884b50c121854af9863924e634743038d230a8216342c38a6f0c0a349c301879f1aca17d43fd81f327e5150e361956a896b150c0a8860914de181c69181dd0b5e16cc6968735279e33c469081d90f9e2f0c25a45af8c12181c691870b0e0e559a2a0c1511a0632dc6fe85428a7f04e4280c20902cd12fe45885ec896b077438d87d70f9e1d9424b876282a305443db81dc82a307740a88617149e12d431887090e161c1c25f93e30bde346c6c68d410b3a4f7436a8d3526ea16bc3448bda897f185c0a886051a62077425a870b0a02293c30b8151097e04e46db44bf8e0e1c343019771285a3a6c6aa8d5719ce0f043e18d5a896b293c30b81510bb6150429f8a8b14de3f743d384bf096a192c3a587a31a9114fe2ec8a4f0bb6150430b81510c062a2c29f4541889a112c22485408a7f3f7429f85df0996192c25f93dd03fa33543fd45db8c2e054468d45018c2e054430285011a6117662ed81dc8a03293c30b815103ba14042ec88f1089a1c2c233858715161b6462f8b3e8db3077436c91b10bb7197465b4501949e185c0a881dd0c0612d42ed81fd0a025dc43d1874b151635622edc79f0c06077452785db1a92185c0a88a8b0b3d176e38585db03de07cc6db9770949f185c0a88c0a8c2f54243df81dc8a0717c4a8441518c2e54240a886d50c2e140c30286070be217e469e851b1a19054630b81510a0607743028607149e0e3c54985f10f8651bc67b83a317c1293e0ee866102a21d4c0ee8603149e107cbb893cf0e69293e30b850303ba1814301860716e233dc5288a4f0be2240c6a284bf0c3a1c1c32581e90cf6142a5b8c7d702a21f3c0ee871b0c2e2dc43b28935115607642184b718b46539a580c3a928dd2a4ea8486178a0605443a981dd16021efc30286071a761e7c5498a950c06185c33084b5097e343c6698b710bd23c9c68895b319d60fbc1f58cf91965344679386050c0e34ec3cf870b0a92174439a83df19d60fac67cd3cf19f1334e3cf866102fe3a7438594610c963f740e581e903d64bbc2854b018f82077230bd6690e1617620a8c50303ba181430186070c2e34ec54a8a931fbe) (ReplayFast.packedGroup 6 0x26242fe85fb2b822eca6b2c0250036008400984a5103617e42269067210242142ab8a4c9ac7296c4ad8d5d1496146405e80671ac2295452c94fb042a55c44c48a470406129406f94f52a2d3586225844d0f3e175c2f88a589abb1b84224844b01a614326adc1e9059d35669cf93610aba4eb26abc44d0b5616945538d558e4e2a526a8c44d273e4d842af91949a8b1914319806b19721cd26a0c6330c821b1a69ec6d50a0934ee71087a106861f1a68dcd1b1a462862696c0d327c1348e1048129039508e617b8238945328a44148a869a370c1c32286331a361cd469187a10f8e201c5464d23860e18cc3228d1b0e6a009418182090396073412192ad02b638d45464d21ab1250ca68dc2092dea2a32467c3b3119d346610495949a230824b4a4d0d97d216ac5ed4d03a5fa484c18e932a99f319843634cf799ee0cac15d4cf799ee44f418a912899ef0c4c19691d88b9f1fec2e7834e99d71ee43d887fa99ab459c971855f2601334e2d8861e997b0e2c65bc67b0e9e39f2643c3af20093216a0381c898d716c4a2d4c5f8cf61d0c73e4c5d89c2135c7c54c0d889e127a605c6d524e5110680e844097ff0864a924bf18d4e1aa43fd4befada65a4a5f0d197226e0c648ac4bd190061e52312c625021e4ff25e1d1fb242a157c89b4baf8fde1f843ca4b978e561cbc32540cb884a032c0458200967b45fc2b2917a9663070c0964ac38cf61d0c23a4ac18e86167249bc4eb1e6522d689d831323ad22c606480c3098d215e5618399158120ee06484c08e4f04e43a185b30b391c269cb827f24191ade1cd8c868d471b840698251084a1844284959100c638a42d8890d02724fb404593cd0fbe56ac086859c8d4304dc90446258e9e59f2220c22d2401105610993ca87f7197ca2f436d8d66172c264436b8d225d3a1a9c08d0d6e0a9a1a7c70f0a950cf631c86310d250bbe18c832b065e454215dc2bb062e0ca495a42bba2e20c448ae42978e8a4f0a0cad50505ee532a07dc7390b52597205fc3eb2a1501ae4078d86800f035c170400181f2316c22080012bfe3adc003803500ea02fc71380fb060e065476d80f5052e0d4c7ea85750e1201aa14bc1951db602fc7138007012257fc75b842103d607cc2128f21038e065c1e088b11661065607d80bf000207e40f5833302d103ee05f8e27000e024400081eb03e6215c79081c701f6065c76d8d752c1a3f54a64832d167903ee0038091017e215c79095ff1d6e0f0405f8e27000e024421081eb03e63c840e3883a817f000474c8007000257fc75b8e731e420ac43128edb0782316c0fc842103fa07ac0f9842306963c041b38c0c80d73a8c6cf4007800252f46f3400180021f0407d40019cce01ac76d8f21062203ec01d865918b607e40fe81eb03e610943df81951bce01ecaaf80bf1d6e21641e082ad113a001c00083fd1f6e3c040c68105069e42520cacfcd1cce01ac76d831101f600ec32c87ed03e60acc27082412e62577442d8fb71c4e20b4af3809d0bba3a6c75b40fb9cce01ac76d803b0cb2358c62d84151faa0c64381833d0e4e3c841598a6f10a62164434887f121e227439088b50e060f041779487052e0bcc1fe83fb06d60db435086a3057603ec0ca8c5c916b57fc75b472780d63b6c7ea831900761964aff8eb7055e090442d88b509521f147e644a98ade3bda19ece6700d63b6c18c803b0cb2379c03d833d1e421f147ca8fcd1f0e12a42b784d51c7d0cf6212955f1d6e01ac76d8703063200ec32c82ad12320f04429885910d2243ca3e8f872c662e5c393406b8842108c19e8fd500d60c1c1978cbd1c4d01aeb068fb7067a3f540358421084610945d78cbd05fe0bf4713863f003a0aac49b8eb6975f58347db833d1faa15740358baf06763c841598f2f09ba3e7a5d7d60d1f6e0cf47ea855d00d619640fc81eb1c4e03dc6b68f21066205a219ed60d1f6e01ac32c842108461c6c6d6870d1c4e0bfc782855f067a35b47904b9980723bf25cbc55d0ade3edc2e28fcc972b441423b90fc96e3183caae4b41aaae0c1259fc09915d92bfe38080f729b92bde163944895270f341824a6f8cae37ca528c219010614243f087f70dba596cad34a4f807e5e6a522c7fd114a568445349d9817a572a4eac3eb2a1605ccac549d19bf224bc73a49cb84d2099c31b95ea934305fc66e85f7039607342758f7a9057034c387882a92430a8c04296ca85df1c0c1e082ee91e3171c2a248c7a5ca40c2427c6dd1cf9210e9bb88289037291c52280268fcb03f4bc947d78ca608ea3d3d31726261204987418f831e36ea3d1c4dd09ae3dfa2cac59521b6437c26790dc8b2b165496e84d325b5165626e92f0878b5c6c2774335821a5b1cab2422d845a407495d831722fd0bc668c8bd30d0a2f4214cc6370c5e1a5214ad31d264a13cc99142578c7a18d434a4253859e0b6a128c2292d6d08e63a28388833f55940e340f98b2a393c21187a7033e03e411c8f390066095c70582511d9657f4197884f17f9094662d8423062e09441298bfc84af1654727823900663ce40cf80f90f4e316c2108423197a3b2c128825317fa0c641858f5f1dda0a645be4253843e0ba4173824f04ae27447454251884610945f682e717dd08e60cf80f90f4e1654210841f1b9a01ac03d8cdf1d963aa41e095f71e21067e3d385950fca)))) (q (q (ReplayFast.packedGroup 6 0x84416a93ed2e261c2222fc01b0c7609b417294cb0df6566a10ec46505ca087422f84b30c92532c4e345278cb2595222fc45f138d087610e836506ce192493b89c70e62269a259d4cf089a46bc93686590fca20d4b2a446588ca0d941b3864924b1119610e936508ca0b944e394cb13551196a6791fb0136006c13f924326c631c494b82ad0f824c5210ed4cf0e060c3c10e84650c920d9425987e5094e21fc8fd891f0cae1c82259d4cd0bf6109ca67809b1b6e006c2269215274231c494f82af223e1bec07582e2894f195438184b288cb11941878703299e11349218655094e0d9c138921509671f9444489252c79129ea6792430892498423b926688cb0c3c381838f299e11344e389a708be119432a84a7235e49b4b2a855d2bb1129e32487451b511196224844b267a4d1c92c94cd1aba26d222fc38f05ca09341b389ab08bb1d141c3421d8e36533c1c786830f2611244e3827f043a47ea22dcda51521116607e83c105e621aca3e409ba99e026a22bc17d07b50906224845708b20904a07445988920bb2120cdb70026006c1204457889226e2120cdf300e1026e04d844904820bb6aad8477091a4dfa120c6330c76176a10ed20508f6487a04dc59b1b6e006c21f80130892112c226933d268e4d648fd89e71b920bb4295852d08ae43f401980771bea090410e885b094e20b4bce809a843b00cc10e89bb0482117cad144579b6e006c0098fe285db11642cd91fb13ce3724226935908964d1c224933d08b6117487e803305da188431386290482214c40c88dd0a7a00146e7846485db47ec2cd89e708b2117487e8033118a372410e844d26b2112c9a38449267a10fc176852f0f7e4d9432b824110a622e44288457096511766db8021002607042768fc888b7166c22c88c523f6279c6e4821d089a4d64225934708924cf421f845b08aa117429485271bd612cc410884d1beb195c3df9364918b112c9a38021002601dc4624deb88964d1c010843f002618844dd88c5a1fa070427680b488b3166c4f387bf1b490bb610e88c508b21154004881711ca214c17648c5843a12cc6f588c9118a117442e88e105db0bb429e4deb801223242594dc99b9245e46d283290f864c526e4c3071b6e2cc40ab9315063a4b824ddc21d006601dcaa8459b8026006c6db80710892166c8fd89b9a40a11dc90649b19ac62a222cdcdeb0c6618ec2cd8def13721a5c34c95bd05ae26c440d89bb1bea155c4e08db708960e7479780eb1b9137d6224844d26f211dc9c849bb88924f6499e89bb2486351616a94cc937337bc2248df513723514240955a937337bc6fd936304fe26e26fdcdf5089211dcaad4df58892112c226936f267a4de49bf84d50cb200ec2ab827f1e49166e6f58449089611346f9859b26de4cf49bc95c509aa155c5448a4714c9166e224844d1b6e052c2cd81571bea351423d93590ab645e26fac44908962a1c22a96eb14e937ce224844d1b6e052c2cd81570c8a0094319863b0d2e1a649ec83b90f020ecc6d2830114322a1ca428a749bdf1124a0792e09bd711249b0937d08ee4e526f3c32b0652465a6e4d0d51b924d1c26c90fc9bc74aa418c93089bc34b4c0ab916c9bab112c22692c9258e16ec95f4bc3804a004c22694af178604b40e1921c936b26d46e7c4f326a13736225844d241616ec90a4dc989aa138488649bb937611544da4db7889241da598c02500262cc26d5c7e70fba1e426d4c80329fd369e17182dd084e17ea6d2c44d29924d946d0d1970abe4e8a5d9c47d22052966038907294ab008432082a710d9206e40d8a589497291c01085ff01520f12523c5f51ac528c6224844b2dd5206e4ad8a55103654ec523844908965bac5188a4a903717ec1708025003600840098bb30d86206a3e9c44b089a1f4a5d9cbb314b1353e2d19778976713345268bb31495326e09c8d4e949b11242258d3c8bf717ec1688a591aba292c2fd953b148e256c52a8a31894a2934523844b2dba55024adc5f11ac517ee2fd895b19360b4c5188da085770bbc15d4a318c6619045184da185a635042fc89989b3f0dec1364d8d858e08026c0c7c5293d28c62ff86c693032604518899d075e08324c0c645004a35d44c0806b2cde532a6bac40f00d5353e224844d0b62166a64dc5fb12b635d46c082d31a9e191431986410c7627c45528d5d077635b453f80bd0a321b2c64d4d87ae7e0a04baa4d4f90121f146a74d85945a20a454a4d8185a617e46a04d758c6619044b582d30bf21b1a0f2c1e50879351622693ab2742155c9b1495b8bf635144ad4d6d954e1ff45524d459a8a0836106840f293d3516169843308760eec00d863b2b3635b410680210c82004c6ba81cf039602c40f8817d05520b3c6a296b89aeb11240ab90729adb0ebc136495b8bf6008400980ad12b5264e4c088291325256e22584ef12b5359e7fa8ff11fd9359691291d5061e47926b1c44b089a37826b0c51314fd256e319864105a61b1a481c021002602c22fdca5912b6357452585fb12052ece4ad8903948e144c48149b18e865a722fdc6c30bf52626ab680210026112c05684ee9207291c4ad80210026112ca7d8903131202bc52a80952e1517ee2fd89b094b70854b7a45fb8bf6358452a45fb9ac6256c03485b914b635745258519017a112452c8d652a2e236c41c80df0406) (q (ReplayFast.packedGroup 6 0x5dc3cc86290bc216fc0d08a71131a2934530821b1402277c1f8828b11320f2210dd4fb0a5e26342fd82d50ffe0fac4af821d13bd06862df85e105e614a43cc8605083218a4224844b089a086c6ae85fb0ffe06845408c9b094a170454b8885113e1ce49b6938309ea24220d0c629043617ec3ff8d5d0a7a178417994fb0a520b543e287bf0342263c4a689770a2602f4a9f41a18c5217ec3ff820507d60684454842e843716fc2f08021077e009417994fb031614a41be8a1112f6293450185c111f2212c10d881b1aee273210dc21b28b50df62df85e100420efc01282f329f6062c29484190c520df44cd852b149a263c36788d311e6144c3ff894d1036086cade437d8a7a16fc2f08021077e009417994fb031614a4314837d103608141f58591149a326c376864914ed1bb63ff89431a4a23e22c8c81b07d61ffc0bb844908961644b758a810c93143c4694591903632044b6437d8a5e18cc320945b0d8e086e3e2946f0436107c30586450036008431d8a4d05ae1bd406a8ceb04020df42c887508a7b16fc2f082f30a5e53ec29487990c0a10643148a8f14ca26443248a4d14ea170447c889f10961bb450386cf11a6242428987ff0a7a258a376c5fb1aee279a324c6290892113441045bf8dca16fa2a0d0f90e1244520d0c3eb0f321134424889f03421504089856119d114a629485bf85e63504297c44b0bf21922294ca8905e618a44f68a4d14f6112422594fb132a05cc1f886c314d25a842f480990b7e441c38e8a1b0a5210343e2881b2b861ffc10e89668a531134873855d21d90bce1798a9c85eb4a3cbb542f38dda0bd453685290c521ffc54685e30c8a18cc320863b149a29fc2e0881911f21b3c4558a0d13e253cc179452994da2a342f185fb103628345268a7f11a614bc29446ed8d860bd65528721153a35b420c86290c0a1e6429682410fb621e441286051ada18a454686ed151a35b4314959b0c4e1a1417a855d26a91bb630282410a5a242444f8905122215044cc8a7f14961bb44b548358a4a59ca412c6450c66190431d8d5d146228344b5946b051627c2410c7390e7628a2390c72114da2a946b684190c522a7430287990a5a09044b587db0a3e2092390ca6d146229fc6b68721153a206620c86290a5a5c2454647218d962a92314c629154d1a7e8c5855d22e918a6314869f14e617e4ae189888d3f2a44227869f12b62a8234fc629099a2934542844b094a5b7c9a1466d812a43e2314ca910042004c2268aa90c5219b453994fb133a1a7c4b880af0a3e025488a90f90f7e1c262ae911c8d3f256c550866d14e62aa4548844908965bac5428511094a5502336c5f90c53112c314864989de008400994fb2a7602b2314caa9152200840098a73100e256ca7d94fd1542267405789710bc6025428f91188c4f29fc28a8aa48c43064c8e3459b886640aa29ec2d710350bd629682f5046a090434289068a5f29346b0452d8892113439c873b1b0914ae224844d0e721cec4c9452985ae25aa253c44901d641ca232ccb51331117e382845888b708240e381ef02d110fe24b933e85eb105c20e85fb1419097e22a8fd2846b08d46ab8a8c84831b2c3668a7f1aba283211ac2350b4a16a412042358b4608d412f42f385aa25aa12fca95150e16acaaa8a988483555454842378cb237a211ac449089a215210ec09315d9064e04d819305660ab48684193a99e026c85782b1238103f616a807080f307d43fd4051807619640c94009a99e087411a800900a201e48f192e10cb200ec232407980f228643988a9080f336dc0ab844d08be35442ad857126b1014611a8db7046e01e41204009846a088ca678db7004210fc31d8449089611343df8051001247ec9059215240a488407e8655094e15743928365123e52ac8d7866d10a21a7c35291c0848336dc0ab845b07722862004c44d0f7e014411b8235044636dc0108641087e18ec224844b0482002499e934726b24d9407e86570e4a247c43f87e505e60d941df94ab0552496494b866d1ce1002632c803b001109066db807982ae3692004c44d00a208d41118db70042190421f863b0892112c03c933d268e4d649b280fd0e4a247c492887f0fca0bcc1b283bf29560aa492c8009252d01e610e94cf048101463828703274500260288079001108de10e8dee846b0874172825f06220c5c18c82f5046a1f0c6db8de302ae465a11ac25f062e026c11b8235043a36dc22f815708cb112c22692e125fe4bcc98293c90325117e225844d22f2460c8c691950b76155c4d842f59bc236da0c9c4d5032637c212fc21d05ca533c6db91e304be47bc0ab947684bf533c10e91e3060e36dc12f87c324420c6c0ab913684bf533c5e1921d1b9a26c210ed4cf00421904225844d043a0c1c184830d061647bc89b91fb241648545e180fd0e0a2cc490e8dcd09aa37c447288df1112230c73c91c110e20aa42fd83bf07220bd210ec38f299e087422f924504be119440d8db70c66190422586fb05ba1b1c07780eb096736042774465a99e4914213960284bf0874a67845f05ca112422682b91aba17ec1cb8465144a12cc1389215240a1f94028866d1102218412f44b38892112c932926109e6499a232c38f2009117e10e801b0c7609b4172845f299653346ae801b0c7609b41c794cf1b6e004ca9587df00e2) (ReplayFast.packedGroup 6 0x2a349e493048137026c12083f9047208d43e293248a5316d429642f3825a2a3408a8528848308e404d801b094e0bcc120897b1aba17ec4c783f32c99090605782390136006c253853d1aea206c1f9824102410bce11c809b0036129c36682f310360fcc090453d8b6a38d2179c09b0042190415c82a7094e02bc3a98645004a01ac1dd8981081e100cb37898505160b9c93e4239815e5554179409b815e08d404d82390b6a0bce179801a847308d404d853d04720c1c25380af089205640b192850efe5304ae342f38a420bcc4b5453d894e02bc224806720e61e2c29e847d25b914a625380af089a46148b187830d3d065624492d88037170429485910036065400985bf08924f6416a8627145a28341278a0d094e02bc2268a7f1e0621dc44695a51aa9189eb5a80ae8b8302bcaaa8aa48b7f01c411cc2351b6e129c057844920e61e2c11c4529938614a44e04591815e08d40338db70b6a27042c880af046a019c6db85b500d225aa2c8c23500ce36dc05785b5089a1c9c00d81950c7609b42c885c10b7e28b22e0c0af046a019c6db85b50c66004c22683b90f061e2c0ad93d32e462a322dfc01b0c7609b416a844927b2129c2df8273049e28245018455299e477a2c8c0670036065431d826d0c66112434b859104e6533c3e545bf894e1124920847d247d1646b4594730912494a11cd0470472412229ec4a708924b6424792e688cb412423d90508687129c224833b88fa1254976423988ee412a0cac0af046a006c0098297032a08e46db8d4500e108e611c80af0b6a0ecc05784a70892113454688c70efe4a1211cc0af052e16d41d994cb026e164422484a7004a004c0ac85bf025a08e419d834320a62a3429e84a70aba119496745bf815e0ecc0ac853d02aa0a5ca6686d70b6a1d14a658137049a112421184a70c8a009400d80132dfe251c18185bf20a62a342ae8ef11b1916fe057877f08c61e5a2c8c5fb299906562c880af076611242268829094e08d4319863b032a16fc34b96f28b7f129c0578449089a05645478885118e4ba496f877f08f64c020cac0af29961914012844b089a35a41818aa50b6a06522c8c0af046a36dc2da8aa48a7b129c224844d25d24b7c23e904c8a5f1cf441a44a78a5e129c057801b0026112422687270a52270454a839d072e287c5168731052e53345468d5d05aa29fc038896b08aa01a4831907b0aba41d2294c0af046a006c00996b50a5114be29586330c761a5c253838f015e27041ce8397143e28b43a2821c8a5b17e4406452baaaa02ba253c6330a5618ec34b881b015e006c009844b00d614b403884a71a821f14277452d8c6614ac31d8697089241ca295c235002602bc40d82d7003601c46db85fb299a16d4a6789c1071e1bec809452980e216d46db44f5812e0372179c44908961454b758a7e843b200cb0b421b8fd21f1a0d0c80f10160b7a0b8c4011d4102be0b880af14da0684518821b02e218a432286330c8218ec4cc86c313e235b4552862704821a14373862902e214b45468235122a247449688ab0ec2579438e881b279e287a10dc1a1043628c4525421b82e202bc53641a182e202bc53686c32b36006c009844914b105c664d80af0c6618ec224844d0a5e299c0b881a114c2115499d9371091a1a649bd41a18a5e02bc0b8844908962934b758a7112be18a422686850a42566c9c94171815e29949df80af02e2112c2268a371ad229a2057c21b05e6293426681710896113405781a1148235a4300886d043a008432082d5054d0df626e852a834302bc17981a1089611341be84f509ba14a488587bf0a57157488945298a7a02ba27ac44908960df499b8235268e11349a282f3015e06843df934d0ac245cc0ac848320c90df6179895b015e086c52681a10892113426784d30a7a43d487d84f314f6149464d8a76815f0df4179821b099a0084009844b269213d4a7d95c3015e443c26790fe89eb0bcc10d8a4d2cd50df60d085e10bc613d46b18a9c85e70bcc0d0844b089a4d0c9c1837d0aae4e2c3df938686fb112c22693430aba4e0a179c37d12b60df40d085290bfa14f429587bf094a265417989ec8a7b17f426696a08a57086c52685fd131e06843df89e305e702641794529aa3e086a27ac21b0bc2547a1bec171089611341be8d6914810df610d8a4d06f90f2639d83990ec90df654e84a514fd0bce226854085571f9c3e341a18342086e2668d408343279c31481a10ffe11342258171147635a4544821b132205f42048d1b0bfa2a3210dc1750bce0fdc59f41a182e228ec226844b1ad22a24266881b05ae258c48181a1132202545268a75094a144c88441a18bf629520b8c6290342256c52387d302e2358c2f0821b0556350432286330c8218ec16b881b0ffe0fac5768a6d013227c2155c1a1089a3a744ad8998843706842268e9d12b626640d08a4712b6086c536421d9ac225aa10dc21b0342113474e895b077e18a432280250c660084320863b002608743ff85fb10360aac50693cf13e24f4c4e0828b0e6a04b41818a1f088208bc893421d85e6206c1f581a11ac617843e9817112b625ac32286330c8218ec10e89f085e7086c01081a1148e004c2268e9d015e256c3148645004a18cc9e78735025a25ac9e7909d143d086e0d0895b1519068617988072a120bcca7d852f0a52))) (q (ReplayFast.packedGroup 6 0x48436b82cf05a607c40fb85130bf229f44f78a57040e188409f88a72ed228fc1f48429071e0e5c1c28a2a8c43089411394290df64a6225ed0bf097a42aa2fcc23302420b5405c89688a2708cc09082d50172144c4b445af8822348a2c8d7690825144e1198291024202e453e85130d8629aa27ac257044a089c8c78225044e405a12bc225044e1a0c8c7827904fe46aa090c233024216bc2c886210bf213d4313862900d6095a314c22b044a089c114956f02ae0ed41dd83af0c521a1c994921125864a748c48317055a273a314c647045618d4321863d145e27d40708a4307da594a313c213293d17e609085910c4216bc21985f88c4302e44b480b904660a4428c8a7c8bf302e44f7822b044a10343e085f9045e4744909830f23c117e605c8a1c8b5f0b8c090c23305a202e452b85910b5e02e4119829114fa031c12886c9047a28741ce8515024116be05c823307ca13d44f7859587d228fa2c8c0b915450bbe54d89970bca2a2a05cc0b92a760bba287c50f12ea0fac4eb450f87d20fdc4c144f7840e5c8227ac22b04520f6c1ee81f10fd209421b4c5f92c7d0bbe11980b905de18d431e869705225944b6b907285df089c11486d7059e07a4ab840b984660a4400f8643044e08a426382ef0b5e102c16986d7059e02e40f881e903ee143c1b484f712a225644a784f50b2a164404c894b0c4225bc4a78643003e131c00c82250c6a18f411480112ca201c434c87cb0d160abc94d4621894a083c4b24591a25e4424252916512c913de321801f098e143c1b4912f09ee276c04b9109094a459452944f78c86007c263822b0452081c2c8899f012e0374417813f22ca5da446888a7137a26b425294f30f9a13da2c8d12f09ea165400c86350c7a004403886990bf6025c4f980690b21165689788110c86007c2638019044a089c00880710b2a4fb43c5956e89eb08ac00c822700220e3c1d18397070a28bc2da807102d90da61158227045225844f08a49040e025c27a8417105e04fc44a88a722ca5da453c8a390c0a05dc3cc94f307d255341e387ff08520da4541838f08ba288a287c50f0a3a25822fdc225044e17066c397471fd916be32186350b5d0bbe11986350c860bbc2d7c2d50d8d0bbe11994fb12ba262cb7b82ef081718d432186c685df0a4452f85170032004407e89b313ba01a40498ff88523034c3708250846708cc16d8a0b05221f14a8f4291803e00441778291015a1704b9442918466102c16f86c313920bbc4bc82910816254c04990eb0a3a27fa205c2ef12f20a444e482250c6a190c2e089ff0d8e026437d90a713460bae11382eb217609d487942efa9f6282a175c22704520abc916827525210ba694690ea8523272411989fd07d20fcc4fd85fb13ed0a3e3cf87c6846708ac1138233190e27e2119c64104660eec310862913f508ce10985af0466268a12ac22b044a04a420583588467284c31982ef073608cc50782570d0e4c343e092d4846718844fd89490456089400f82270452004440982d7087a27244a9862713ee102c4bc80ad012642e486390d7214a0a4414782eb05d208cc11882548c4f0b9c31345af8c6618844fd822b044a0ed44fb89a305ce272411785ae8c6718844fd863b0c6627da31dc3b50c7619069e789f68c7718844fd83ef041a25e2177c22b044a1c6c17783e50c764ab41ad89f68c7718ec1da89f68c770bbc31089fb0c670fb44e4462985ce27244d18627845608941c9822f23910bbe3138979041a103c31489f70456089c4d1863306320bbc91c827302ae40f2319c62113f608ac11291cb05ce0ebc4fc46298c4e25e438d822b044a102c1da835a8c4f189c509862113f608ac1128227279e27dc314900513f227241ca82e7239208bc4d14629a79e27dc31089fb075e27e44d182e70c5208bc4e44629845608942d746278e3608ac112862713ee18a4197831b064e0eec8e446298e36189c4fb818d0c4227ec1158023044a089c008812d07760a5c4fc82e722520c948a74627845608941db840d06b5188611582290806497a04dc189013517ee1158229080e497a2e0d53b141516fe36d82ce8b231ffc76045558012084409395232b5e027c07841e58fce1f7c1ff81e507bd14f600480eb268114b62c38e288a570f7c1ed85298d6a3e22253c27b050246ba226c2c105b5112e3b7877b0ff5112620481ca868709d474842f38e821a0214ad4c90aaa353c6d0424184f6451211cc0090f4a1ea4bc442358ad2154c9ad41938aca158c2a7935e815f43ac993819922d5026e11582290f560f8a012c0d30776032416c4021801207dc06680d102da293c0b4401b9c0a071a004c6330c76002432286410a5627c2009c3b72a250026009800900361b9425380af0c6618ec22685b50d2e270450f8a8d0d120ee497193010686157c828815922cd004e00d86e50042190400982a91b4e18cc00d86e50c821b1c11a94cf1b6e112c075819309de1f148e34013846a533c6db801b0dca00843208013054e0b6c16e840301d61882009c63300361b9432086c7046a36dc224844b1aba17ec21382e301d65244a9d84ef0f8a266453f83f7052900260578239060e006c37280250c6619040098241031a1b1c29482f30c66190400d86e50d8e291c0578529153a0c1c2538753046a1914012844d0012026c6ea83010766) (q (ReplayFast.packedGroup 6 0x89c114883504fe2142423c225044e03ac1148847248a122c24b884b10a309c486182af2465212e11291fe908f089441a91e7092e478a41ac22704522094157922b04ea4a1a412d0b904ea438a03cc1f300f108d62b2823480a3155c028482387ca33da07dc7fd01f514de31c85369043194c7f04255876a095240dc71311e120360858a928f9700cc53744a98caa12a220ac3af08291936329864c8f9304d4aac41dd901e07723d4c4ed2c491d962da95048e431cfcba4470982a23872376c1511e851b9e0a88d948db705447d6469582a23e9a324c1511d1918ee0a88ef88bf3054472f45b982a237722cac1511f01144e0a88f9a8a1f05447d9445d82a23d9a20dc1511f410df600482b9017253421b7d5e129c90bae20d836e856b17a48a14291840a558a097c7ff2c25035e05c80d7025e5b04148828b13dd0a4609796c104562eec51f412f800e103c34f40d7800e103c05c82b905b208ac5dd80070822103cb608339143a001c1f280b9147e295c53e839d1dd221d4a288897114217e421487c9108d001e05c80d708ba04bc148828b0e42001ca7d89be825f18ec22e80d7000e02e411582270452202409782eb051648b493f824f05ce0ad2175c12f08ba035c05c822b044e267c127923905ce4f3c4e7412f8c66117406b80b9044a18d4113863d0452274c4d4828b245a1a548dc40d7800e08ac114925f29f60a442ca80d7000e53ec52b40d781ae001c17580a9025d0bae06b800706fa17fcada81cf1c0a117417581570419117600394fb045608a492f8a3e85d70a4400394fb05d51076a9d89ee86fb102c148800729f6035c115822924be0b5c1758a3e85230a4400342eb87d2295a15ec0c927b9035e05c80d70c910a46a7d89ee81af001c3e988050522035c4cf83ed056b32e44d240d7800e1f4c402829101720894113822900d60ad412780d70172093c323822b044a18d41138cb9139e0b9c8d0832b0e6a48f215ac7cb07da32e43198a1485231a7c3e9822b0452497c05c8225044e18cc4eb89ad1442093c06bc2f50d8644ba003c2910e1202e415c80072a760baa003c0070c6a190c6724007800e0a4415a80d7044a089c15e902b12e50bae17582dc81af001c115897d0452497c4c1829101ae0df405c828b12e90df61158225045249fc3b291b885d7001c4a5822b0452497c4c180b9003e00444ba80ad05161b9a15ac291000e089411389732dae40aa148c22b0452497c15a8290857b1c24403822b044a0af41ac81592b4d0af6384880702c6569a15ac22b0452497c00393cf0a1e261a06bc023002204b2003c0090e1208ac114925f0172191c01186350c8618f406b953b2e52001c4eb89dd101a0af431d95c313ca17842f88d1f13d6152c41d82b513c10af6a9d812f8c6a190c09740078e12035ca9d9729000e08ac114925f0172089411382bd146a026417582910a1e0bd4519824f16022882175c2250c6a190c85386c70df60baa15ec0b90c6a190c14583f10e421b1a15ac7bf094a234c988837d2641001e15a80070e1208ac114925f017226bc4d6899f129e143c145953b0f510ad638486350c86035ca9d812f85ae1b1a06bc007045608a492f80b9003e00444a88957015a1b6a003c01f0022035c3768007025e02b415a899f0db602e215ac0b905720b74b6b8512825f1bb406b822b0452497c05c82b9044a007c00880ad13ae024c85382dd045608a492f86fb05d626b2003c0090dda035c115822924be191c31a801f0c8618f4008800708ba16e4056812f13ae024c3618a351a3e43ac87484cf21cd04be003845d10361bb438482b502ea181405c8203017608ac114925f083a04bc41181e3057a228443d889b13a65a1421494330f9a0d9c49e412f8456089c097882113a60e141c7842911520eac42489e52ac6273a410c13113d2140e10a8cd288bb206c384880708ba0ad428189ea856b080c05c80bb01260ad222ec807045608a492f850314790af605c80bb083a08ac113882303c6228443d968508521f343ff838f057a1174521828b13e5206e06b822b0452497c51980b9003e004405689db0db70a2c36d46ed8dda206c1f583f113b5206e115822924be1bb42878a3290330544759400781720ae4003480d845608a492f82910a1e4f3c4ed47098e1227ba3e9cf5301711c26384822b0452497c05c828b147d1f2e31989d28ddb08ac114925f0dd91c264f7822b0452497c51f899707e202e415c870905b61c844df47a9ae5226cc04c90c88e4308a411291b9044e48b413a86fb25211c264cb83f10e120b5c3908229044a46e4113922d0c6a18f43d4869584ea4a4403586948f5318cc4d44765862e452a390c22907e208ac93f8227245a02e412782e7279e2692384c01f002202b436d89968ddb4f3c14846e784524324361809713151b6e05c82b904520fc486480930132257436182dc8d9f054478d469f8172192615c82d88c8b006431e84728c8304dc1c645f98456089c215838f0bf226fa31dc0b905720b6a0f3c1e7087918ce1158227190d18a614589ac8a271bec28946219306024c4ab45f9872e4014515459ba00a26a2289c225044e166c80942918522144c4eb83f91305144e1f683ef12e90a464e78a1707e225f2119c3ab0456089c8024121827252c205cc121017226fa090c0b904660a4411582270452) (ReplayFast.packedGroup 6 0x51240b593c527fd239e2a5870b0f361f1a415c6e10c22109441548e58be253f2428cf0710a10bd662d8f2b04ea392a0f3c2f5245a42ec15791a483cb0ea40f296c507121f740f347d38dfa394234fc60d047a200c3cf87fb0c531af436288348b3702240ae8e1083130c9c57f402b83121eac71783df06a650ac6b440118026004401589a480231f4c0088013100a0e3c472859b072a271437d80190c7a47d4b6b801f88e641ca008c01100261f4c47280070172201434f843302e2267c31488e68023007c00880ad0026239405c82b9000e08ac112894f133e25cc16c8093086623c685290e50632435a2cdc22b044e166a473c22b044a08a493e91b706324a22472c7c1000d237e00989b691bb004c4cf48d38462059a427c0612a1d142606497610a12213c28348d190920722224c17d0891231610494bb038d230e12694a70cea118a44dd1f30636472a44cc0d1004d225e10481ef038e223604f80a50461222666193e32f0d019631e86750ce6019401348858d2208e4265818a90fb21f449a43718ffe04bc1cc873b06e1220603f96c890f71fbc3f0878e90f30c7411d45558246155243bc0a101e121ae33b92ee8af31d9c2bc886191ce24aa004c009172d0dae004836a866b002419a46a380121a8a42ac0091a3d132e00484ca830700240c1419f8012067a425c00928a521260049564908f0024ad8483580125d3a378c0092dc11b4600495328cd30024b9b464b80124582047c009011d049600481248c8f00247ee464380122512319c0092aa5188600495aa8c330024ad645fb801256ba2edc0092a451746004943689eb0024a44441d80121bc21abc00929b10d2600486d084af00249dd4255801224e2119c00928c9074600481d0816f002405b413b801204ea118c00927a104f6004813c804f002401340d78012192a04dc4e71cc5004e009809b0057001c05c82b911e9004e04d802b0046035c1cd839713e6004c4ed40d781ae4f3c04d40d7804608c404d802b18b6001c1f280b905720b6c4ed80d712ea201411e820508522294450888d28a2569478189e913c2183c9ec883b04661e7c3fd858d2b7a27ba119c0090c8e18d4321863d083a347a04dc02b0046001c1f280b90572273c1c9825505b6276c06b841312ea026c10289eb085208cc45442558056008c4e783930462001c1158227086648dc173840313ad00ae011822b044e274c0158254846308c412b402b804600aa146d16704ea44aa12bc0b9049e008c115822713a609568028023139e001c1f280b905720e3c21983b305b6276c4f980d70ffe104c4ba842b013622a44f5823390920a444f24231804602e4127802b8466274a011c0b90572001c12b843305b6035c00f801100461b0c05a402381720ae4003825708660b6c14683ab04aa2184011824f0ba221540b195bd1455008e05c82b9000e095c21982db051a218412a80d706920d1c011816306ae08c4015828b0f8a1862015c3570456089c11484f5055e48a489f9235005648ba27ac22b044e425c85b90c5005643021abc0b9045608941138229233e4684892909f236a46bc1458031005715b470b40238172191c1158023044a089c42a85fb00560a2c1578669234244948da809b1c2e15842a591ac84af095414680b9044a089c31e8357049e13d48d1839b072e218480991b304ae4f3c52e8847090216cc73e91a889eb09541468225044e13d40758861202513d6146886110690d5e1158227200a0a34112822909ea17448db886106ad17462e880b889eb08ac1139005051a02e427a85d1851621aa27ac28d044e08a427a922b04fe218491944f5851a08a413a827110c24a1a12ac28d01720ae40038225003e08a400882d907fe10cc12a8633015a13d41278955144225fc1458093214209c486344f5803e004414680b905720b6412a80ad000e10cc1ff8225044e08a44308835233e427c1458620851b02e415c80070c8e08ac0118229051a10cc16d82d901ae104c04d97690f821b0c3e297292b8638140ab81630a960a54545428d81720ae414682dd0df6004400c8227044a01c4809428d81720ae431a863d0422176c07580e709ea05640a6828d05b61a5c20f883510961744100428d8bb60a34aaa80eb000e08ac11280d705ae1bec2098835143a026c3e087c505de3592146c5db09ea05340ac80e701d608441158227200a001c32382250c6a18f434c883510a2212c10085d101ae0b5c37a84130f2e1f143a885890b1a44e41468a268ba302e415c80070046089431a801f0c860b6c363840f2b52100c3e2818b09de174489c8a8a89eb176c43b86350c7a1a6442384f490ef001c43b86fb10e921de00386350c7a1a5c43ac7c10f25176e1128635044e18f42ed901290d7001c2038a2090c302e415c80070df62a7a30cc85501de03ac05c82b9000e089c114861910c221ac41a8433068e0b6c06b8875216a44fc0cc899690eb02e4114824f04ea45348698233033225fa435c0b9044a089c114919f049e08cc5154861844a089c11492a3246209d48e14855844e08a4112967f204e4052334c9830d86026451a4357844a089c1148854851b02e41158225044e08a412791a32366467c8d091a7235246b41c9828d05161944334835690ab467c13c91c490a3316c73782791c8d212e11282271c9239ec13c8118906b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d436587eb0fc617843e383e52a4e33cc20181e30832339a0f1c1e30c22182c68e86cb0fc6180c3f8869d0ffa39dc69b41e38c1e182c69787e30fe21ce439e8d372926333a0ebc6110c16145468e41d38c22182c68e86cb07ca1fd40ff840d080e33cc673820503a6549c4ea86e918f613cc144892482ef1fac3f185e1017a1f1c1f2804f0d861fd40ff860b0c1e180c30686111abe05dc623840d080e2db468e8d311a5e34d46798ce702ea1b2caf2820510021e644ea86e9115222840e98289113e241463d85c30b0224920bbc0bd1f2e04fc0bb804f0bc213ba0bbc2431cb60cbc18c8e192db23b4a09fc60b195902f6305842f027e13ec65680bd027e0a2c7cb8223009e17840fa81ed03ae072405581e3065e0c9c72d8e831de904fe3e081e2817b02f40bb8223085e17840fa81ed03ae0724305860d195a34c42dd813f05263d3449742938c1e18342a294e1128505de11185e103ea07b40eb81c903c6156c27d8ec52e5e399209fc0bd094617840fa81ed03ae07240f18ec52e5e05da05ec223085e013c2f081f503da075c0e480a901220a4c0f180bd0c16103c64c822f179102f6027860b08c2110c1f2860b040e159405e89d901ba04fc453842906461b0c65d456587ca182c30686110ac911861f2860b0c1a184423082070a2e15966938ca508120c8c18b8ce31a4210a2255c6c31a8d1186305844395d208bc564422383ae088c71285650c1618341458b6b1c310a2e0eb85e103ea07b414581c884471594217804f0bc207d40f681d7039202ac307860d0c223d0464b8545107a380471c86ff0c7e18c470a82231dbe4f4c2218e19123e37e46548cab1946195c23084ab287115960eb860f0c1a3b747128c9708b114ce3bf900c89f7075c22c85730ae23d8a22cce390ade383a217c41103c5105e2d48d2e871b1bfc380870329523b620ebc60f0c160e34697860d1a62184468e8ebf03c6044c14983e5009e180c2088409081e32b46738cf308321e643618e991a6a1b2c400841703ae39941178bda83af16ec2be857f120a1f6c45088d7085e075c27d44178c162f6c117839d12910e360f1838d0ab2155c3e08f62871b078c75f8f4b0ade1f047e542b78ade3d2a149c1e3056e104414942b783c60f9402785e10c1607b40fa8611039202440548ad71882103c61689d90d863152149c2b703c6182c08981bf1d7e103c1498c09185a3794025838d1dfe0e745c6438d8c16183c626838d18ae1e043c58fcb0aca3eea1c6c5a702b63eea173c77f00950ade3058c468527182c307860d189a31442928c468517184449b41e3809e07d42f081ed039a13ac0e58ebf0c1618340f18f831e8a3e742dd85571a61078e0fa85e1009e56d4361860b0c2255aa098c2ad08b1013e305804f0262327c2f081f50b5e23d2098c3070c16013c61c82930bc218343088e630262078c47a8f4d177633841f6828b0e161f04299428b8c1629ac15b828b19950ade3fc87eb03f61f8c3f8838d11860d5a145c60b18723384173891d1c89078e30686111cc60c1c305804f1a2630e43078eb903c63a6448e817683c704c4306860f1d7217840f681f5194204c430686111cc6182c0278c3916c21f041fc8e0912223c5a0bbce5b0b763992098c3070c16013c61c82930bc21fac3f186b90d7e1f1c098817719da100c1698bcf048a338463a82a5045e0a2c72041778c160e745e741318c16013c3068d130fd61f8c2f087c707ca0c1c61c829303c607540988f4d081e10246768ce108522284451889510de50cc5e782e5045e241c4a282b68263013c305860f1a1e078c0988ccb0c1a344c3f587e30bc21f1c0bb82930d7e1844731830718722d845e78245045e396c72485bb075e0ecc7328ced1a2e3d043ff8907128a55a20f1c8f50c16013c3068d130fd61f8c2f087c702ee078c1838c391e9a2f3c1178e750aca342a0bbc17502ee2d842048ce083c7182c02787eb0fc617843e383e505260c1c61c8417128e33b40f1820516c23d3448e89499cd23ca46fc4947881e23d220bc60b009e0a4c35f860d0c22398c1838d131872183c5e78245045e241c72d8eb90b7624ba0f1c4170c1618446828603085222a474a81e318ea02f416a8af2928b1bec02549438c1e183475f8f41192e274249cc0eb007a2dbc03845338c1a3c5c7898dd31e3d0a4e3058611276e0a4c30686111cc615342998f831f3a374c7a24925859e0934039491d845e2f3a149c5e103ea07b414981c911e90a4e306861128aa013c2f087eb0fc6183c14987c711ea1044121891d123e3ae4492892f12563e5c1978e5a925f3f2c1978e64925716ec2ad8d08924b183470c8e251ba6383a48fc9071c7237e418c8e00923b182c64f4907925e3b9c18b8e748a9b18fc31886c6852718342f0860f03da07d433087c10d8e072c31b863f05265b0c2a694630bc207b40fa81cb0c1a1844a2a804f120e247470a8f151eda066c5af491d923e13cc48e491f809e182c3088d04923b387c2f081ed03ea072c488c04f0c1618346898b610b76066c78f490783ea17840f681cb009e182c70c8f1703362d82027ce6b009e134426a8f44809f3cf426d8f82809b013402780729207002c5b748f98e021c0c7a58f411d9d23d6305860d11ea2db45b085e316e523d6305860d1e5a4a82479c3b30e8a0a5c3ca86752a36) (ReplayFast.packedGroup 6 0xc62be803100e6013473a8f31065238e403b8fd902ae36cc2498f6280ef38e40ad8072809b00c4039804d1c9a0cbc7048ee3009a00c4726832f1c1201cc0ab804d1e2601342498d82809b00c41958e53065a37e4230807309263e12018c031060e0c3408c9585060e1162018c30d1b720cb40188dcb060e090a018c60d0c1e01cc17781e31d720c346dc832d1e3e03dc38084470232193c6838307006201dc753822100ea087c426881f009a092210fc04f0bb2183430886a501363c5a03bc30d1b720cb4789860d0c1e01cc17781e31d720c346dc832d1f823c5c03b80311e3e046432783071bfe087c124d4271b05087e1868119009a22bc306860f00e60bbc0f18eb9061a36e41968f1f01ee111c1838817043e39ec1b982c10491078e0f18ec9065a3802039c073060e0adc78785271dd60cac1968e491c06538c6dc42b780e6078c761804f0bb207ec3f882b708c609341c593c7095601cc0f18ec30e1a0c1c3f881fb056e118c126838b0602003caea42b7861207ec0f682b68613197403981e31d861c341158307009e17643fc87eb03f61f8c0fa87f10f864f1c6d683090715078e03981e3062a0c4c188857d1c7239d41fd944283c7078c18d853b0afa3cc229dc1e30a7601cc18d8f0f009e1f0c2ec453b83c6044c172804f0bb23a9429d41e385ca149c0f1453b8f86247a1fdcf0f07f639d2230c0731291078e0398eeb1c1215f40f18e4d07f636e2173cdb31ec611f47be407385ce01cc186c30727e101ce17381191b720c9c186846300e611ec7b1430d85ce36e41938119060e0c3422ccf63284e12546d9430d85ce36e4186831f060e09341c7804f0bb211643e18ec888b319943f881fb07161c34aef830086130a7446180d707c21dfc15088f285cf0c242be85650a7611640ac82e688b315f42b2804f0bb214ec73a83211c9a070c22c8103071e0c1c230453b8afa153a230c1fb03da14ea22cc45908c23b9a255c7c3095515f602787bf0bb10c261c7804f0bb20c2425587c30acb159473a83271bf1159619183251c710c2602785d9071e1fc40fd824d07160c242a78e7506421f14726454f809e1764192831d1e3904b601f812c8a7704b401f816c8a4f013c3e285d886130e3c02785d9278e1f0c7858e450612393227dc0f5017912ae25584fb1c060c7470444fb86460ca477544ab9c9237e418f8e4c88c30c947224459861e0c2c73a4451885e368c2418fa283c7078c79883111dcd110e33a8696885f121c23f8d9685df0feca2142e78a7635cc149c47d1ca5075e0eb8f4508fa365a111c49b0902088c6d142539daa183c3088f511e6e127471d8d8883c70c641958ec883af11dc2418d8882ef1a143448b12827f194401c8450817b2e64a02404f82ee04fc6df80bd02ee04fc0b1804f08c604640eb81e2827f05dc0278463023204fc778804f0232376402781191de20474699413f84f2078a05ec13f017a013c08c868b03c5088e08e8f70827f078c0bb804f0fc61fc43ca813f1fd2118c08c82751cd21244729413f809e05dc39884630232078ca7b81d6809f013c0f141318a4e1964a9b9660817b04c4716404f82ee197402785e10fea07fc0fa80bd049a04fc36186bd05261e0411195c92af238849e782e709de3c8c12942e7809e1b0c3fa81ff03da18343088fc12e360b3c43b82dc852704fc0bb81fb03da362c30581310fc607b40bb87c1087a33cc05e824d0fe207ec1c5813f051635f413994b928ba3922145c3a31ee904fe1458177027e1e0434d413f8c2237f405e824d0fe207ec1c5813102ee1f8c30581ed0f8210f46798293073a0e8c1cb813f0e623342149cef11df611dc77940bd82ee04c4305860d017a0bbc02787f90fd61f8c0f6829305ce1cc409f87c10d7a10f40048cf311860e7473f42e79b36013a15bc53302d10a4e0bb804f0f02366a145c6c3009d088e0bb804f0c721b0ca2241e38262182c5ed41d7849a3e3413d8d7283a7125408c413182ee3b140988f4b02ee1f0476281311e3e198405e85e10fd61f8c0f681f50ae2158c7128fbb02b610f40e981d71a760f7c84a829d05ce37920ebc60b1699074e3f181ed02ee1f0476281310ae238942b18fbb02b610f478f80bd0fd6182c0fa810307be2d32098c04f0d7a05dc3e087eb03ea156c2a7855703a6075c00e8edd28ba040c1ef82a91e263cf47a88e531d9e3ab40ad8f0b0e0a04c20ebc55b0aae074c2a781770f8202f42f087e30c1607b40fa860d1e263cf47078f510b76056ca2e843d1ca6075c6e890951a762d320ebc2b3033a2c9a0e9c1770f8202f43f581f50c223f0449b83e11d5a3c4c7078dd11b5a0ac40ce8b1b1d9d05de307860d0c2205dcb8d801d0a8e074c0eb8fcb0aae3d8a0ebc559056d074e05e804f0d8605dc7e08611126e075c3058d1d1a6a311c28a81ff0c1607b475a8ddf01260abc0e98afc83af182c5b641d38bde39820bbc0bd009e182c306817703a612ac2f286c316e9074e0bb81d30c16183430881d70bca145469341d782ee074c05e85150c1618445b341d383a63e7475f8fb50ae611620e9c5591f6905de05e860b02ee2db43f587e30bc21f1c305804f0d8634d4623860d1a6216f40e9813f0b76075c08c860b188e4fc45ed822f128639920ebc60b009e1b0c69a860d1a6216f434181d70c22182c68e804f0d86)) (q (ReplayFast.packedGroup 6 0x1f9c3ee878e9223598c488901b093647fa488c48d091e408a483c1bb03620402482c81f226523e6104890c865f4b5c197915e902f205c99548f5906a07ea479c7b70839235e0ae814b088d230e0a6815f020122de19391f28163111c05848a390161e8435f8835023207b444dc6d3108d221670d87930cc220d2437c103004d03b607680e5020121ae0f881f70221213e1189418909b58c45fe8c0107320382420cad3159e0e6456d483d99622e3a40fc323064e484a40ec657006e3a7a3e9c7d301c1205e197916a90030cbc99947fb85220c0200cc0170032005434788848ff314545b347f5994a145465d47f18dee5ac23f5c5d300f11f8e3cf818a8fb7108411c81188fa716a46594797830a009a3c3c41f10260a6239ecbe1065e0c5c9654725a17e09c486f470f830a1c160c080268dff1e4439f83008b2f165c5d646f181161322242c4852ab50cd60bf83348dd3093c1cd93f48d4b17ec07841c58416059c44b81c52e291a760f495348ccf108c09b81008ccb38bc9bb46258422031c08042bb8576226c896461b9a9a592230bc3ab2dfd079617b83ff03c9184640385f10c35183e10a81392e09183632c966081eb0df4167405f80be016c08040bd81ea0c6c05e460b999a1522301c3090bdf06a408045df8bbe17bc8c9856f22ed17be2ab855922fd177eb2f919a8bb31e8420187c68ba3022408041db8e8a524a0a1c74f0286076c31280270bf6061408045cf8fde19ec15e84708b872ec45cf80e107322e8a018c031109d16f6018886a8b3700c42cd45bb80621f4a225c031089516be0189782819700c4065458180622fba2bfc031190915f60188bf08acb00c42e7434f80620d3a2a7c0311a3114ee0188cea8a6700c49f54527806231a227dc031124113ce0188b40830f00c40c344f18062185a255c0312e55118e018978088c300c4a10445980623c32228c0310de1111e01896d2885f00c4387441d80625dc21fdc0312e2d0e3601894f886e700c49c0430d80625e32184c0312ba50bbe018940685cf00c49d842b78062466214cc0312ba10a4e0188796852300c4aab425380625652124c0310ba104260188108846f00c420e4233806252b2111c0311281088601894a6840300c484541ff80621e1a0fdc031046507d601893f683db00c4a0141d7806250c208ec03127cd03fe01880fe823300c43fd41018062080206cc20507ea5d94148409b80621c3cb114073a7c655f2027c031109e11c2026c031044e1eb43db86bd294e035a025c6731d0100e635682a506a6540a018c61101b200c401c804b1bfa0134039809b023a184406c80310072012c6fe8073009a11dc2458f70807300e4027409b88ee3852027c03100e6013406c86111eba37f423b8dd6807301cc06c804f0bb2182c30884ed01d64ed2018c04d007201cc06c80310c1e18343088477091a122c04d8e3b1ee204642998f7d0aea501427d88b71da2210475c96291ed9026e308860f01b238ec039804d08ee013c2ec860d099e026c7b2407380e604040264073809a075c70f807301b2058c2998fb50aea195401c8efb006207ec3f8900d0ea62bfc7ce8f411dae0e241c68b4529e20d9c74741d780e604760ac80d880e73e8c03981f50232124402640c1849e0302039c479009b03640268f51023a3cdc02785d903fe182c0f686111e8a075c79e84f300e6088427684812ad604642f781630cb6394c77886970cea3a1c1388bd4844301cc7a286110c164eda039c04f0bb201cc37d8f5d02261b0c333407380e601347a8857d009e176427682b701b23a8c075962503c7058c1b141d7809e3b942ec407381b204740398f3683a718e43188696809b168c0e9804d0231074e7a2861101b237f423f8f3681b30364305860f03a608842db877f020236220e9c1d3071e07ec0f6816d01b2078c65385df03ae363a06cc2210afa074c06c827d005e0e3c01887e30c16183c3f885b70ea61e3ca5c85df1d7e0b9c32b823f10b2243c1118725046e11f47d7422391f21c0423e8f6c83c707b40fd81d3071e059206cc0d91ae6078c08c85df0526395a0f1c0d9053235ca0e9c0d903a6394c06c81d31ae60a6408c85df08fa395a0e9c22103c6088c124900d0f16074a124cf45049204642ef823783ae3cda111cd8904a6088c6b58031009e17641778237116e217427882b30f8a360a129c22103c6056c6b74237809e176411b8ee51b21088e12982231b2d0bbe2ba855f1b663b146ce42538446094c08c84951e890ade02785d90c1618347df4299892a394a129cf450bbe11f47b442238446046440e82488447078c110804f0bb213b4111424989363622111c65b0f161bec14c86c684430884124811904463e8a124c5df08a23dc2110c2210492046424b8d968493177c2178d8e844312742438499023207d62ef8f6883c735f40f185df1de611f477841e38232125477840d981b207ec0f681650c2a510a06cc2ef03c636e475294bd01b2040640e811881b307b40fa81c70c22183402785d9013604640ff8e431e26362479e819701e23d1406c8aab156e09ec2798100843f0d1412141e3a87a078c9f883450fd607d419983df0cbe1fd40ff81ed29361bec006829920ba0aa416780f105b9078e1dc93f080ef18e439a40738062182c3078611194a115465940318a4e00c2026c49104a5) (q (ReplayFast.packedGroup 6 0x52c45889d5011d1c4635f86fd0dea001c05b835702321c44a8c49d5800e039c0a5864301de040441d816300da1bf437a85cf1c7614eca40810d11cd22c61a984df0202220607c802300f5063e07586fd0dea1bec16a8001000e1ae435f883505da0a4c3d69543023203e4011818f00f51ba68e386e921a20ab485746e985620acc8e044df83061bc226dc01d1aa5133e267911089a3001c036806f0c32067c0e6815702b205149e087948073137c26884db21ed008e4f4848d1d620abc72e40018002202c37d87c10d721afc01180910dea00e44dd894f02b601ec48240238f8a570c3d986bf0d720004374944f004616ea374c7c52b861afc35c87c10002202c37d82ed0047008c41a42ed8f1e058c63340018d860b5c17680008bcb344c68585e516c1121634586e8868f002c21f803080031bec24287b30122000444083bd08220d1c11e96c32e5201ec4db907291031bec00087c52b861ecc40282d513c25d6c4fb44858df620143d986b90422000437a944f01e2046406288b10b9e41ca240cbe50bce2c3a23ad4490016017c21fd63b1c090f4e4408e0480030004176c7c51332570c011c023137d00063618000811f121404782ed267a12049b1408f96b211fc21f4001800200e601187c52b8626fa000c2d500720d4c03680e701d603bc37e86f505ae1bec3e287b3000226dc9ec8d531cc6007404594d7121a26aa000c0f908ea00040ac816300f6254419b84e109ba3e9201cc0eb00de1bec16a86f50dfa03bc073883b0072023c03682670f8a1eccae183d302b2058c4f289d50b6d279607c807b10a231745e749d58d7e1ae44db8463140a035a1e9c7b301d601bc37d82d50dea1bf407780e7107600e403683d308de0dbc4ff848513d60abc5ac847f25250f4e04783d3121a270607c800108eb122c2488faa87a71afc35c86fd0dea07cc23a809b88c6473406b4039abfe1ab44ea89c113ca27d41e982ef0d5a5a0c3e087c5080e00e404d8295090a260cb464a0789165042502c74b0d01280e91f91dd04ea4b8a500c27904fe469a412c825214911d637e86f503e601e42de83570e8e11d24ccc4230dfa1bd435c899892a34a144a889b91b8a0abc72349ff86de121417689eb055e4a5a4fec8350fb527ee21081008d6f2ec435b49f980860c224fbd60113ee126c24792e2824b089493881251d3127de823848d20a127d61538089121927ce114806d0296040427d80890e09273e1538089118506264e78668805b00b40c449f1a0ae11fc82d49ef814e028411849ed8462009c07f816893d72e5423f848b21e9129635a81188183129406049e99cde0abc75d49e788da11bc316961c8ba707bc2d085d30a951ade2e180e107461ada4f2c2a50c6e1ad408c82a509f618fc09c875093c3404c42889e487a70f4c4f084210b7a27841e8804e93cb088413449e387b201e2092c211024a49c24f0c2a5054618dcb5f49df883a0a441b049dd8d721afc05b8996920b202c3d986bf12b626ea40fc905103e0c948c549db92ea0e224ecc9752a55275e9ab951522e90d46bbe835093ab0224b1a43518cbe578c1a8816a8b27164c08c49d381120aa24e8c65b0d8d273e021816a939b1ff43b449c9814e028432549c78ad6466a092c12b0249271632d87bb0f661162440c0431101270e3f787e10f21261e210811903ae261a4b8cb8511c65402074c0e301d200f430c809f12e1257e4af84fa9383053446183d109f526f696e875b26ad26ee41a878c937301644dbc805135a04624dac6ab011d26ce267910e84df536c3c7874504dd212e04f884a87a71ad41e949b1820e1fea4d7c7ab2c9d0dbe1b7966d2ce2481a2cdc8710d5a5a442cd40b5888e02d24d6c5bd08e61d1c1ab43d387a60a924d5c42f293926a625c93dc934f1ecc4bb49a580c213fc08041db901e076a4d1c03108e5267e02f8266933b082c0e447bd8f6a1ef24cdc6b9100a266635f87b3132f25d408c4995847a104a4c9c03108dd165e15c80b9035e02942cb43ad8e8a0eb410e49918dae0ae405c8425101620d408c498f844209b24c6c119044225d4136437b86f604624c5c5710bbd26262ef857516ad261e3d280d6930b2dc43a580d68e7b2f8439e91d32441260e8aa8441091a28124c0c0452c0925fe36b82b90172109435f88f492fb002443d497b821252723dec7bd023125e62ba857326c115ae2b5856d0ace4da24bbc5bd08e125d63a6874901ad25ce15c80b9084a0a7c1e88971846204023d7c7af023125be2c694d492db0aa431f830492d71acc08c477d8ee21df408c457f841215fa4b4d021243e12548fd49678ea204624b2c6ad01ad258e1e8841292c30f440448e9692bf0f44080495d8f661eec08c495b8eee1e2408c49599f1218bca1d49578b1a04622cbc42504621892030c0610b2d255604280d48eb31d644aa93350eba4cc24aac75b0ebe4cca4a9c209038d1e9e3d39773265211ec98d4951a5024a1c24692829297252c82f895120b1252e4a5931f09064ca24a5c94b12a3120424d9056929f20d43c7494d82920554080494b89124c6a4a4d67721bd251e8918ffb21f925169ee8943af0e41ca3acd2d725aa1d649694941810214ac151492f8116354a492c07f0159248633e8d9e923f093462d8291070215f406b413b84da212409d8100923b07c40f481ca8fbb) (ReplayFast.packedGroup 6 0x30241f38c21292200acb4480c088ff0ee409488972dfd10fe10880eb01ce13421a3c12909d10bd63cf81188287202c2aa83470f1e56140a1412598120fd459440ef9022570c211823d13ba1d3429d40c9a6e6129c93a8273243d006637d80c90df6000400c80ef05ae2e0409282d505ea2e4423f839909962df217ac001003210fa077c0010032058c36940198df608442cf82f50032049400082d701de121c4f48e332795167e37d859e8b87199c08590048b3f0bd400c812500020b5c16a848713d2132e09b89b90f4d121e00c812508ff4b4496a848d259d0bd637d82f488eb1dfc1b142f58192006400088dd1d46050e428818e81df03bc0a191f104fa417a0a1c27f05064062077d2d523b60a0482240198df60064064c1252e71006637d8019024a1e9a00cc16300b20b5466180ef0032049400088dd05ae56f406483bd284e01bc211924f02862e3a064cea32b7a0b5466180e701de0064092800111ba0bd49278b8f0296055c4868643019257cc31c867b290210ae084854a819320ec233808b0c42042c086836129021c1c2cf4019824a0b541dc80190f1616cc0b1894b198640ac121945913cd00661dc81250002237423f84cb0b861bdc215848703fe1a3c10880c908da11c4b67804f2b6e0064078442b98b635fc1398e4a803306a400c40c988ea516471b883b01921a3c34883b9042207fc2158eaf014e0c2446945c3824a0b548158cc31295132e108824327ae170a23fc3b30772509c37d82d52b9a049417a924f249a132c24b847f263d132e4058c0b18be04643d6878c830306043104487890e27c424c84832639121e82c9325090e4c6a23acd7f1e32123c07c442b89961acc42a84c928821c4c00a9715158211ca1e4d325263611e49894125824a000423a8b91109a1e8c5bd88dd079226645be43c980020b5c5c0839f0ffe10ac452892d07921c745c3484d8002168c369d5bd171911d60008125087f5ad45c643478fe6063a092c6fb0f4604941a386c3109a404c42882110002237416a843f08ea04dc9e5862d0c6e18e4369874d13b60a4c298484d8422090c44197152a8d0d1e48286c3068d20f62d1883c868f1e8ca1380eb13ea049416b82d500022134ae68825231e280c26e848b17ea309461e8c11091a0d1a4f2cc5b13ca09dc1388d7093eb1bec3d1812529ee214400088dd031d27ce3d687dc93d7199c045862093d340a4617839718311c3e210870e8f471bec3d149e598b635ec1398e468f4724143d149b9998632f221fd01310a2099c4cf800b087d1e8e3d187c52b851e8e4dc87a305aa168c16b800113c91e8e37d87a2938305944469714935f122c23f92d88f47000446e81250aab211c3a0821c838b1e8c07c41258df6071400088dd05ae04942aa4905800223744cc4371ab6615244d74347849e0dc2092c3ab068a08f4482815b02c6201416a80010d861f143d995c3068e049412682690443316c110434784224f64a2c89c1068d071648281c505ae0ee43bb84130dea0a4a4e0c09100f524160e2800111ba0b5c48289c10aa903666178b2d1896036462949c18df626e611e82110d86270404783478f66000446e89b9068e26da482c3b90826108402386f50d721f0448241c58002237416b8411038a15564cc83bc838b07141d996c106720b5400086c302b6058c10596890aaa544404880e5043e06bc03d85268aab17dc06041c5800223740e280eb0c32055cba041c5838a06fc0d58555028e513c15b41d78c6e18fc3a881d693cb30b45fc8b8d182e315c127868b06e1268e0d780ec838b08440b381c5111a5602060cc3917f22e3460b8c4101823142122c5bd13450496b44956f1719011e40586f70eea1f6a000c0010cc60914a4d8047001a002ca5e8ea30dea089416a82d70df621c4702944f2e8249240929073136e1ec4ae18b4c824b000475186fb024a5ce24f0ccdb07e22d4a4ecd353269243fa092c0011d4652f4b8a8663048a526c006800b068a04924eac8f5297d000636180008e1f1c3c46149cf800e07340e7803f10912546157903491cf4b4c8f182b321c122c62aa95f891030fc459c471187d20fdc5a44023a0565d44b3f82b11b0d000601186fb05aa0004388955f0b9d1c4610886b900461bec00080f129be173eb9c8911055a40da1e9c3d31299170eb8a816689bf0f5c1acc10b0609079e1f483f7166d063e35f86b90dfa1bec41a894f0f5a16ea0c1c3e103021fec1ee40238dfa1bd437d82d50002001c07780e70d721afc44080230846199c4ba89d9052616ec99694570f5a330c1b18159011d008e07586fb0002060caff80f90046371c6e082ad1b75060e35c806d01ce03bc37d82d503061c7c4e789f508de023a0c1c2d52b9a22040c780eb0df6000416b81e703064a141b78271011e170c0ac86f50df6491c38895c3140a16da0c1c001000e01bc35c806d031e22041ac84df1076060c0f782d52b9a03ac0f380e701de1bf437a86fb0b9e26e471d82930a761eb4ae188b102b203fc4739480916305a41b185870b5e4ab40708ba918ca1a2c12796db19150d6607380eb01de1bf437a86fb00020b5c0038101291e230c48682ef026656f437484f306b21f4c9568bb10f5a2542440c0e701de0b54440806f2bfe27ca440c1570df622040b1800105aa001c37d80ef01ce01b403786b902ae)))) (q (q (ReplayFast.packedGroup 6 0x356c16e4a1f85b20b8c06382ce8e53438c7f9827b21711c8e1ea818a8c471ca43118722943b040cb374a1ba5f6412c14091e094330cac9684a17841a0b8a150c2a105b1285616782dc94270204508c2c52d99283e97e831923c1283620f82da93cb279416bc65d0ef21db4b5882d69417282c24e849325c5282e8288491208d27d640789f49413196c34b89ff8ce225724fdc10b07c127d640582e2865f0cbc8ed49f190263a824f3c53d0605276e10b880f08791c7e374871f276a483488b82b326492766bb6924a8e0b427c0cb912487bb0f741ef829f0e090b6e21282d985b60b624e3cddb1bd907ee3a281fa8da71b4c2b54989a9164f8a0fdc4f503f5208e0be8e9685f756745f441bd85f606f240bc48b27711faea6987c68e7b24d44338286862f4abc18b916a85f7451417d873c8a3f0cacb8144d9902e47b2253c51f2e0d06f69289744807300e425381bd09b11cf6b969144856b0ad45b642fba26a0bea0fdc7eb03f50b6e00082da8aa748048fd855323f1095e29e82568577208c15d44cf89ba133a2fec7db23e1177e63c93e2837b13848df41b3837a06cc08041b9837206bc080453d820e14f2262c4c50bbe15cc2fe444188821cf243ec87d131126ee8b391e7062e4aaa3f5c26305e504263f581089373200c14c49b3adda1c344d8c10b020e27ec17f49af81c21a2c5d546af8d5e13224ccc8030f1d26169c6959090ef59144c2887685eb202417a496bad5a1072357c6af12d5265e2e285468223206c08844d9a1f213649a14315862a0cac8e84905a6aa24149c4498b861a263a489c1fb12ba001a04dc913013521f6345887d19fd262643e8bca930b591483c8571275d25fe401894e92f322c44e8494b90061f1a486c423132d242e9939119032e461a17bc2f72e85241626b911a91cb44840cb919486db0db408c48e38bee073a1b9c37313a102f62ba80bc916318dc31786968a332bcc68285191a29225e2ab93a28ff31fe45ba433990060ce2447c1eb038d05de0bb8b770d162c42323c6470a1521f63448685179921de9b5857326cd21865b1868716c9215633087b70afa1b1a428c23d12b91f6e3ed83290622456a3edd2b3062e45ba2b0c80b0fb50136362804c805b1584016402183d200820cfc007033d1146104845083cf5aa41f981e68adb15b44bc484d8d7225fa41dc1f91361165e04f8596903f030c43b46a384321a8a27cc51509f1050e38a81428c571c343154625884a189230bc1370c2d176640485d8901b201c47244df8e2a137a3f2c6bf0d72000400880d68443093411047a380020b623c8c56115fd1e362038d3a86e71a9c1b946f786520cac8b446d38ac61b4a2b5c6f70ad62cf237bd36126ca15cc8bc428b851633141cd8cf48da715a44e346d1903e571a359d32b262615d48b546a186be20341b1411f823e238c3f2468f800e176c4a9462193b6089c1c244a780724e1c88c84d726a500e601c84a68bfb156c4c5935e8b3f18dc00a94488af3242c368457797be2edc5e3455580121e4229ec10b0201105e20b8d368a5f26bc96e847925cd13a600385fa89a3202c3c744cba8ee45b48f78317256104f609e859c87cf0f9ca4044c596ae2624a6285de821304241a744a793b24d244d94487a10a4d4c24a939a86af1afc4028357016e2dc2242c985023111d6350821100be1894a244441a26211e42204431971e20f41f3c7e713090ce641a89bb05af1eb408c42d5874210fc6174143879e0bfa092c08b098903be23a816881b31c2c1b040c197da00661278bfc8003000416a82d700320f940608b8101b203bc58383eb07ea2dfc5bd86b9024903be21183e511ba050c19c8b7b02fa5aca06cc00105ae03045c08b7d100a2e34ae195bd2d6a23942fe85a30b622e445c38b8b160e2e243ff8399040a14bcb5e8430818300641f2800111ba0b5c16a80c12b8656f440896b50bc2168c2d880d917e630bc6138c290d160f9c2428b1d11ca30ac29280ef18020e8438e81150af103be16b8001018256f406c8c270b6230a440896b50b460b545f983e711ba03ba1f3c9e9181e093cad2888f11da23942978c2a81b30304ade85b10b46570c2f096b5102200641f2800111ba0b5c1f3848511ca54ec243843f01b21ffc34584a707ea0814ac68c06894f2c8c58b8b25164e2c7c38e8525089e1d9c430857681b3036407044878182000446e80ef07cd12162118339090a06c470243e7818256f42d885a32d6a204400082d705aa27a4b6083e6890b0844075806d00de05640cf43e791ca0f9c3ff8485040a10c4452892d0d1604bc60a8768890b2c5458c8b250e7612121f3cbfb1896313c60c8c53049e45242974339842204dc33382b701da039c4584143826e14f430b40c185ae000461686fb0181049617b94a0818300640008143024a050c108801905aa000419c80c1084604dc60483e7184221b40be949104a6504c15b96890186039c660956e8287121c0a1801905ae000411e84a7169a2ca462b8293040a0e8c3ff868b0e6e541a253c4870286084400c83e50002237416a8339025214f49ef8bf918ae305c620868b049e04bc43e8f02890f050c000847f988e16ac62b443f873a0e8c07041438df6000400c814311ba04941dc85548287202c00c83e50002237421f847f01820ecc0a140c18672006416a800107ca) (q (ReplayFast.packedGroup 6 0xcfe2de80d681b34ddc06c854a866f136428f9213065a44ca16ac2d511350bce2ed94a485b706d405841b1837606c42c042a384d208843d0824d18b609a4133899f0442005400b87e280bb0004008805d10161bec31088470d7e1ae4179894f0f8211d403582da8517595ca6191910aba45f20fcc6b91145017602e8001002208340fc86bf0d7221d435b884083f3201402e800100221044b7f8617025252dc46281f902661f243df87b106ba0cfcb9386f509e509de1be82d8838b591c83940f9851615da02ec00100221afc35c88750d86105437d89f7066e201402e953d042a1bec83995090f6211943e2973913ee000400886bf0d7221d4361841504ee0a8c0e284c11f22091407c8d93092a3eaa232c1f103fa09120e2c465038a0fea151c00109ba147407c874907f60914ab08f91098109de37d89f70002004435f86b910ea105449382a32cea147413b405d8dbe1f1436186bf0f66000400886b910ea201437d90730dea28342428a23136e0fec217801500ba130425d973527e51b7e47c800100221afc35c8875082a201449386fb13ee5ce437a86df0d6e5ce42db816b28f61e345a646dfa0e627dc35c86c30d7e20140008011107e215c3cf87a1016e1b7c2338e63007120fe83986c300020044b3a883f276a119c1ab48f98dea1becb9c89f70f62000400886bf0d7221d43618415100a249c47c88570b6e04aa42bc011090a108407c87490dbe113c04b885691f31ec435c86bf100a0004008833b107e12142db483f938e03e220ac9270df6000421f93cf082a21044c0883f0d861f142cf893b096a59d2420c6fb13ed1d265a7884111f20e641fb8ab08dbf1b7c388c71119b22d4220ad005265a1d2450e841493034f3ca7b9012896b12d45e7497595ae0254594494795e6024c5b04927800255da47ccaef07e22aca231c13908c5239e042894c91372e045c8839f16f519b628e844f0cd921d64ba932c90af304c6258399184d174604285d0907f215c1cdca3101c20e6c5fe47c98156028c118471f82921a0622389268a731d6c327802c88cb11b423786370a710cee4a3833b1ffe12447fb433b892612748804195832a0cec23245658b121592310c0010022226a19fc981067e58122cfc59f161a024c562414182820344b7c44a599be12947914195a5c606548234537810e132225ac51d159112be043810088eb23cc3d685bd0fc90f9e340898687170d6cb048362867f010c1b1429dac4e12d212bc9e9178908663448c5883d707ac04c8097157107ae5ad809315e1063e10c975e82571aec0954189af0e0e2a0b6c53d060104ae19f812b10ea05b43e48001067e04ac3c9866129062ebc4ed81eb000e0ce440186ad145905b619f812b0f2619845d789db03d6004419c86b905c504ae0c78b8d025607ac0b694990f661eec0c7813917c6084419f947b137104ae4ed82d9031e05b4a4c813917c604cc09b82110f92276c0f582e702d60a740c486310cc6502c35b812b06b6534c12b418982da00040f582e728f6062451486c70c6e11d20c4c00704220b9c078821103110a760c7816d293204e45f18211067e07aca3d87b70f5a26e20b6c9db05c605b43dd87b3067e07ac0c786b90d7e004437a84850a6d05b600889db03d60b9c0c7816b28f60a749e2820911f2049c094816d17c6526c11886b705c61bd4abd92f711ce38dc9da429d93b60b8c41f8137002207ac0c7816b0d721afc36189750c4202cc99684af053a0f9c5f186e905821c7a41fc9db05c620fc008833f03d6063c0b583e70a6f2f8c39443e78d86201435f86b907ce1fa436a83490f8e14dc30043e7890a0f9c3cd879f296520fe4ed833f03d6063c50482e2813704e4242809b0fde20fc8d84a098cc21eb43db80110d721bd420e848517c6288c9de49e5941e4a9a4edc627067e21d4313944d04260cfc0f5818f28f620243d98be3137309149de497392e6104a21fc213102610f219fc33f0df65864173942513710cfeb0c89e52d321f24bbd821103d605ac17382490df60cfc21f89da93cb1becb0c89b983d62824171488d837e001c44641eb83d607e40b6485797222df41ca8b7a85cf07a4a74427790ae2b2a0c7c277141a05ac17389b90f262ebca41945d2026063c17187c91006262a0c7c013031d26e613b8a0d02d6185432d86fb13ca1a5c6d589b885cf09dc506816b28f6084ca1a880f14161e4ca41945d05ce404a505ca0d04ee2826035843f8df64c1c504433f93861974b584277887e0b6413b82c90026283419f813704c6526417189dd8dfa277219fd619087e09dc664808e84ef58640b5827720263a6419f900514160a2c2d58cd719f910fe506947b042650d40b6843f133e4824164867d103f2574a4f443fac3205ac80993cf1d310b5621f82d51801062640f818894671bec1714a3187420e4c60c4a2f900628b64c58a1e821304240804a2b8532035a1c5cccd08da563c33d838a9453370cb5182ce8b3f026404b8aaa84ef413c13b859f205d289e37082a4944b4ed49c24729adce1ca4847848d20d51ca624d848f26c509de13c8277211d167e141827724e90a9606982ce85471ca47f7828304ee430a0f2c2c113960b640f282a50b3e0a8a4e5c2c11395288e08c85bd0ea1288600a818b00bd0e1e4ba838687ff0ffc16895ee93b7287c40789db087a) (ReplayFast.packedGroup 6 0x40b7897314860aec3fa4a43843617642d7497385d202bc19b8b16907f08444d8437b85920dea357c08907aa37dc4f346778e1a042a2fec5fd0c310fd6994883f23d90ca619483f52e764622188d7391222228c194831112e6455c0e2c1c52086123481f41c58936123c95c4083a4e204d40b5869d086e020c4e4863d0389020e839841f00c2563cb23858b0cee020c17a86ae93771a6c35b8a4313764a94396821894871a6c4d7888125a90d6661b93fb06ba18c41ac480190024cb2520d6ad0ff522d607388c28e23162c046851e84330864388476b84e2497210cc76b04311f6e20982d9030217f615c80b88b9b1f6c45a85fc824b173409243ef98360fbc58e4a3f9c520b3c51396e2924f3814a27892692e707cc0f8853d0c551cb639688808de3108c333853d0de10c4e1898b548b230b644b9859090fb10cc16c43318a9e0cc40e581f302f2279c1d5830486630cc40d7866705fd21ae031846d2dc618dc154886a816b283405a472389022f3a378c0890e450cae139832b0de10fd643e83f502ed28f63428a44936326c407846898d161a246a549b1818e0b623a4c9b10e9126d63638dc313691c463b58b90862f30d461e8c3b09f230c20b6c16d2d221c42189d22304e249e20c2c31723a20c4c8f64181830a06024f4c09315c506ee05981bb0161136e26d85c88ff727a43fd42db8166010c16d433f8afa0cfa51dc3b505c528e637a8a37941a121251acc05037a2dea518d0cb23d509068058241051524162178a228e9b1d340c343ed87f20fb458544cf899e24121a1d1872736483c9348343258100260048835030d078e0ac81e2943748ec820827b2585134641a84d089a709e490844cf899e134a4feca1b13fa421c13f901e93fb0a0c13e921090d70b3c43580f4910b1bec44249dd810e191a348c69113f921be21189dc8da7168c36946b180021b1a2a2c6dd0a890bd620f82f48aef1ac42bb422b845621ba4b2c22912c9275698389d4935b1f7c4d6413b844e04ea1e9c15907a503be1dc80ee93fb202c4fe45d38fce174a4f5c21113d5166eaff859a923f08ac48f46038086180a516ccc72eb50bb640182ec934b1fcc4d241f9884207e250ec62705c5286694582af21cd0fa61f48b4a93f73fe4140911a92175d4c80c478d87de2dfa396c3f903ce0fb45a34711860227ec17f40af815e242a36fc1032c5a1e3417e45e5a79e0b8a26cc7110e5908d636f85e509b208d2152cc790549283e04a8ad48def1ab4a5095428bbf02545c143f18bbe289a197cb0916f60fc45d0410b86020bfc085948e85d30cbc37b82e89103079c648888118010a3e40385f1051d26f60498c02916f025c5574577859a5a42257c577095e12ea37bc2b3055a4332197d0ab237a0ac48f642a59cc612ec37082a5002a09b2196c32d137a0cbc45b912c865f0c8418f913c865b0cbc37b91e9065a44aa310c7df0c41282e5058d0306420c948f6475da7321d74b804a0b9a0628648f0475d8eba1d7c9ce4a09894e1b424dec323063a0c948b84987937a4d52400c7ef01e91fde29e82fc86ef20046f39697226d07f60fe87f727b9060e354842127ca060c21183770af920068b6880123dd162e9ee85070dba11ca28cd3e319861462057c987015d04262c585890211281665d852115d127a621082fc9353009c44c89a886331c0c18c823a93b719dc73e423bac2208ea4c9c4f1038d249ea00899291f323e4493848d091e424a4e3d1752312125480449b9877242524d8c2fd0e2a0f824c3c19b033a42624c0c7ad0f6e116218bc31706520c448ab426184c20ef22c9c42f0b250db6309836c92d7056c1b047e38f6e25ac39a42b58fc60ad228cc5070a0a0344ba644a7894e1462394c1f103d2071a0dbc729036e2604248849d20cd26060db93550926421a4a7c37506ee0f5c03c810084e7253c139432b865a44ea139c32b212609cc93d494f86560a0413a9032924f41c424d936a86270c4c89945118cb6110a253c4a715f614445824897912e046244cc0cd113123e69ce9357092a4222298c3370a620c5210dc7e10435206e29e84f285571f7c15546418c820ef22e4d7571cc516962d585a51a8515162338a0489b71514a4e84db2cd1119640d8465048a172425548a3866e0cac1949678862b0c54b77489b8cb64e320dbc4990916125c83741ad836e06b4080489784421b8a2e3c6710a75164ea5985c70b26215a43ac875091a123c83f4875a712125483e426b999209ac48644d3a696134c8804841853251e23c6c7152b250f5e08083d713cd1b7e3c686df1081136614084d88bcb41b43c682810bc9215e21794a2907f0a0482c4235a75220fa0c9c19304692106bbf9200907f4d742ac936a8f1b489490b91fc8bcb4ebc9b3855d2749136684690690ab241c20c9c1930bca15bc26c45e58326225c9b242b5856a1792393c72727fa0ef22cec1390b3a15463ef878c846b356411a93690aa24e9a3f1c5e50bc617a45b94269ac0e09a23c6c7e70fde12123a4cbbd060204cc0b344dfa6ee38bca0a426984d2267c26f8220821b043486746f1a04a489c13d91b48dbf15bc2ab921a8ccb0bfcb5685ae88bf4a5495b934308be4d3a01ac03521550c5618a96f08c431f9c3f787f3090915de35586f08a9726c4180451fab22332451344d98ab24d6220ac6652c15))) (q (ReplayFast.packedGroup 6 0x4a120c8c2190d360b6412b818f25f6438c8b38cfb0ff25c4c0c881972dfa305a041c0e72b9e089c0368643010609b466486390cfa04d42d04083ab9e089c108940d010614f44f58888828301840098ea30281004e00989be82830184075814101ce28344618163073a05640a6806f00da08443878205043e0844000869b049206f409a810d09661532124c00104220b4427d869b279e0cbc12497770f8a21da124c69b0fee260c4d7420580c2283410880eb00de01b4073870f118616dc0ac8163040a087e3e0949e840b000434d821117b634e410286390c621d1c2a680b72a26527c3e287f709de043438c42058d42152c0b2d1551959050603080e702c60e740ac806f00da168c00082d9057202e4387818f02821c6c0b2821f2e2633ec3fc8205145a12c472c868b0e762ee210fc5b70d3628b4942858722c64b742af92f482cb1a6c07c8bdb02ca5c4c67d87f91a722ed20a0c06105b201bc03680e7057202e4387818f141a230c2db815902c600040a086390e8e57ccb92871706be1f6c4dd418f9312147a0a0c0e7042200040a04165a31e2f6a0a0c6a10fb6152c4dd41358422190c21540a78d4232b2041c843281901ee7c489410c7e152a030c18f00f6337c072821100c2052412489f901060794b744083831e01ec04182d12abd020e108818f00f6337c072806101fe020402183ed02b6020c66685b312ce54f451689f68107063c072821100f6337c03080ff0102010c1f689f9129a0f4c0ad8083052e0f5405383ff00d5029e0408a11014e337c1e894bd06b5029e66f876f0ef6029c2254083831e0394108808300f501860c7807b0102284466f822901ca08440a081651392018483989670ee61e1429987a10949018609c81350266337c0408e292b1e591c030835500e60fc431c948b293a56cca16836d100616da0a0c18f00f602045088cdf0452039400081a70a4e41ccbd282510652011410f82431cda50ec19989592e720c1c1da88f90c5e18c479183bf07b259641ee83110af616c40a0833f04825d7219fcbdb1a720cfc67987f907ee311a19fca1b12e24e4a194c18f00f6039466f85270002069c83983290b1a0cfc1bdc08114220b4421d852900f10d560408f892afa18dc238433f831e00040d390730652163403d80e519be149c114821106aa4f7c1ea896112d6546439987ad0f6e0cfa1aac18f0002069c83983290b1a01ec0408a1101ca337c29382512f4a084435786408653063c03d80811422039466f852704a200040d3907306230844041c0830b6d094666f87770f12256c053c3d90949020eab8880d2d8631e4053407b800201ec2da869b00f6063c108808300860524ab880b4814f162c237408380f6063ca5e8a0d0b6203941089073147e38a404182d910fa149c1da83af087624ec2e783110f7e119451a40838422059409a8a0d0b62039451f958f2c8e018416c8a510dba162c31e893b13920db203dc18f01ca0844000807b0cb6020c0218149141a03fc22380650d2d020e03d818f000225e4041807b014300040d340838422000405080a7139235e431e869680f7063ca5e8083031e0dec021976300f6039431382d904a2404c164894484a3173c5c64083941a063c072837b04220524223804301fe0f4c041807b06aa0ca443d93cf141a000416c8a1f04a21a7c013432981060dec506818f01ca0f4c2db832904790dee041807b031e08440b2973302721ad451783628107283403d818f01ca08444fc81652e6604e4510808300d50ca61268c5b044e214435e86c50aa101ee03d83ab076a0b6428f896c80f70dec0ad800100f60ebc1d9832880f70dec0c7809102b601ec0a780ed0422244a1bdc18f0122056c03d814f01da0844223887d06f60ee41d585b70a3e24dc4288407047a1ecc3e285891242175cb86437b90fa10cc0c7814f01da039420987bb0f660f343c683bd06f655223c6c0e50b6627fa1f6c22700c6009a197c32f07da1e345834a2f81060394510c2d913ff28fc839469f844e101c34f8a2092db41ccbc3823c865324442e7973906523022489c3110b9e302240fd46f0f8a24ea0c7c81f042203c4063816f289e063c000865b0dc60b64a3c96a513fe527a371c65b0ee61e142be86e30cde0b644ae806a8dc71b8c489492794820c0240fd7150422207c4939072903f063c10880f1018e0b64062816f289e41ccaa7858d103d259e000869a92c75b54b5843d1811208a41e889630d3e062a44bc6631b851e5e0a4822901fe25343cb84fa8fc7198c36346b58cc228343bd876f0f821eb42be800700d6002416c45d58baa1322332c7bb0f6625741648896873b333414b85b687270e741c98c0e847b00049e7823d143d180650693cf145d01de3168076831f08440ad814f141a18042d885b501e226c40c783af08761994b4885770c6e18fc35a89668ccb08444d88433000e0ebc49d83b51c0a0004a7b80490d4a54ec2a685f10216587a300c2110c020ed44d843d5811214f41ea896c8c031f8c3df87e3107e10cc16883af141a053c108866509f600ac30087b10d7a5584b8c4665907e10ec21982d1075e28340ad8211000238140b7948f0cca53dc15d8c090fea0ba23f1c83f05a20eec5068a4300021984a2c87e2948720fc1688211148603c40618870948753dc41f843b08660ebc506815b0422) (q (ReplayFast.packedGroup 6 0x406380a50152027c0a0814f0286001c0de824b0f0653ec2db80e501da1634425854f02f2018c2348f99276e55bc3208b8d06f6173a0dec143000e084400980c7014a41cc04f8141029e0394076854f120e05e40bf8849037a16cc1dd83b30a8e0b643fb818f10d506f600980a5013e05e41f6824301520004b9c8911114626bc43b8c9d195e2e9428d956e8287084400980c7014a41cc04f814302810606091811082cb098416c4143829e268a0a0c8d32b6e191209ac6e900463432099c1c309d206b2092c59710f9044644680cb8c06508c27440c78026084407881bd0e5103060098211138101960a181108027283410880010182032c063806500de1a6c09283090e62032c063821100ca01bc0368013057202e4092815713da0bbc18480890182000434d89c31b561802092c0cb0182019400980c7057202e4000869b03a60504636821112f62ffcaf1806f00da233ca78812513da0b4416b816903de0074467959113860a54167829f060a0d7c2c88c9308821fd41e441258182019400980010d36084446794f10196031c15c80b91162052c312818113a64c1c16740658026032c108812b0182031c078812501fe010c0a389b9088e0194a5f4125800203040658211002604ac15c80b9018e03c40b389ef06e5032e0608211000204cc037951d0d36032c0a282d900d6039c4af823d0611032e06081330196004c1088169027200040fb951d0d360a5c5ff95e305b201ac9e78c6d03a625ec2a58125052a110465640cb818200040654133802604ac06081330002512c10891cf02ca26c2099c013000205ac065d1cf05b1030600981e30266051410c80c7042201b403780c1057202e44f680cb27c604d210cc219279e0b6210cc1e300de084410c81338182004c1088169027204cc0f1806f00da000404780eb08e638ec4ed862d0c7a26a44da421981ce0c22060c1e30026052c06083ab04320ae40638625017206040c78135826a023a10cc249018104364e982ce8183078c060801305a2023c15c80b9029618940c080c7002604d49f1948b021a1c9c51f40c1843e078c07581e3284e052c0ab801304220004073810105b221f41d7945b000e57340c084fb0fee030417486e90916432c40b40c1843211fc5c684cb018249d2124c3b505b1087e1dd82d8826b57cc3168e3b2be6594431b8639026a16720f1c013036d06f621989b082cb03944fc4141827204d456041258d361db432e87792d621eba077c5bd08e5029e5f38bce8117143403cc08b0baa01e2030c68905f5004e0308ea300c2039c00940838c7a18d434b4013810616cc030806f0002283446180ef0efe1dcc636801305a21b8c983861a802701840098a0d010616d405388510fb503be1088061141a020c2d9814d0026237432184ab00de01b4387815902c603bc16886b5101e01b4108887b03b609bc124881b130628d2077c06100de01b400988dd0e1e283446180830b6a05640b181250d6a029e0ac816303c60cb4604401380c2039c0308ea3141a020c2da80010026029c03580ef0ee6074c319895c81df020c053821100c228340a6880f0b6616d40098643095606f4037806d0e1e05640b186b5051621ec0ed881b04920592053c21100c2283404185b3029a16d4009806f00da1c3c461815902c6000416c81410efe1dcc6369591043e074c077832d0e5a279c3fa94cb0d66029a10fc99512b9050603080830b6a004c037806d0e1e05020dec061141a230c04185b3029a01bc03682110e1e190c255821f0379092643d881b06bd087e0308163010616d416881590d6a544c407806b0d0601b4000887b05da09bca2b8c5f1a9a1f142628629056a4edc1a141bd80c201bc036870f0d0605060308a0d1186020c0ac8163024a5c7c39686b505da317c3d341259006283410887db132a1cc41af83ad1035020e04185b10002018434d814d02c601bc036821101d6039c50681bd0432237436d870f0c860494168946f127617840a085b10956086434d81590f860a2a102d28504e20dba0d1d14724de157c92e41418002312c6228c1f17ee31245918c430f32106436687fd0e7213e44848c3f113e53ac284412580c2020c0de80e705b2283446180eb02821a8c00082190b621a6cad481a3024a133c18b41bd80c2020c0b182051d4606f4168946f102a24eca8d87b5044106f6000806100da01bc0b181590d36020c0758a0d01ce0814113870f089a087c0c882110b62053432184ab1c52068c0de90ad0f8a1e9a10fc1a30f8a491c3969776840b020c0a0893b00c2058c3e2946e832334e4acc414180c22834073814d02c601bc10882d9057202e43218141070a170c3788800828308440308a0d010616c4073814d05b20ae405c8643095601bc036870f118605640b18001031e38ec0a08191284e4fec61b83590c5a18c426289950ea21ef20c8c00100c2058c037806d01ce0b6415c80b90e1e020c2d8818f1c7605041088a0d029a190c2558159032206f63df81a28323231c26286b70c260d8c1af89951035050634d80f92509020e030800102c605342db808302820e740ac806f00da168c10880eb01ce2834009870f03220b4427d81bd047a509a0dec00100c2058c0a685b7010605042d18159073a03ac037806d0026039c3878191188e2e34108869b043e4f3c0de839b0b0e) (ReplayFast.packedGroup 6 0xa562d58ba485171c049fc426d8ffe0e8ca83426183ee0b6c058803d2a4106c648181b10165097e69f812083db1be432d8001002207b414c836b0d3109762b3819b0005095e32b802f064a09f411f425184a24b34962848d2575094612886fb1135094695e92bb08ee4b12124c1550491092e3a289988493004c38f423d80260b7211dc3b105b101c6009807081c700340718870846300f4b20940912020e32116c1bf02a6051c340421f890a03ba0e8c1190896561c0e841f383e6223a10cca3f1a59084607a82dc841734b451386e112ae38a20f3c1891051078e32b83252c2208fa0e9c5f70f3e202420787c6837b2b340348b7a836710e408041af941e30ca0d3c6e9013d06065aa8c1d062505bea4e8192821b07c40be810c8287253c2a5409f839e027c06f412f900a19743d686b90de623cc51540418082567a07dd42b2b6632fa06fcb2903662ca410a80df2ae22c7a06fcb23165205bc595844f01be2c840a1812f1a7e16c4592845520ce38ec99c40df80262ab40d38b1f0a3a069c58f8b23165205bc59582150c3e16c45928739102254242f085ab025e004c55680fb089e06040d78b1d05a62c5458380bb0d165a1c06f88bb03aa23a42c2858308a6148c2928505164e4d5483385cb0f0e1b640ac89d6835f03ec0978b2302de2cac59488112a1217840c0844f042a187c2d88b2500262ab410388ad01be2c540ef959108a658dc24f4181889e20cc41888bd1196303422985050946138a0b7c16f0dca05e600982e282df2c8c0d38b1f165205e43658b21089e1b3458a87d50f9a05bc372812f279e2c5c0c08b2d0d0a06ba0c0c06b080606020d7c5ab035e1c7445f89310ec106069e780d3102a107c10a85b5077601ac52d81810eca18443e1812b03a60d442a5882b0aa613c41164179965205e40d9d555165905e60bc87fd1646069c58f816f025e1bbc48a88bd035f113c2d584a0834f56a4594412f802604bc556419f947a13da0c0ca5b0b6a1f0c3c940fb83022cb407d85a916525c4459240fb81f62cac36b8b150daa2c840008aad033e06045968b292e222c9439c845504be235446d88eb107216140ea812f285103ee0cf8181165a1b243f79583123623640098aad01f613e47c98b2508a658e4594419f82862c8436a8b2b02df14840b741438a2e14540a14181aaaa2ca2097c069160d03ee59086e1162a02ec59486e1162a1b5459586c90fde5c4459285a92b061a144398915049a24b407d838f265a2c640978395163a4f3c58b41798d0e2c1a0b7c0131559050e5958001155903063558cf8814b0cec84180c105660ac4052849d238900665f6801916f5050629d84ee82730b6443e820c8267200c31486bd0aa9049632b823a8243169420b40ed845208c40764111824e048c11480271092239a078c149024e048c104822901da005404284510f2d03b615482a706fa153a074d69127b9039e305841481cb0c6caf840e39d46526c0068e9701c6109437d86d70016001c14987a1135a41ca071d4f7002628ea06cc5ff039d032e007801700e1031e3f58360818b014c06a40c38a8a0d5a060d08306760acc4b440a99ace029648582b312a102860e290412586125495b409f813e426c472409fa2da43bc0cc932e81071fdc2a5817d0f4a01ec1f0401b8416006a037c489220501b61ba86af020101960f3872d07de2202030c66b04b9004e506801304220194052806102520602030c06d0026019404f80a500c201bc00380e90c950186036801300ca027c05280610002020c427406f80ca004c0d7806f01c6230a037c01300ca01b4030809f014a0004041864a80db0194030801304220004a25806f00da055c091888d2846180c00380a880db01bc0098065013e0294108806d000e03a4469406f81420182036c013024a019600980c100c20004041861900da0314032806f05de5d02037c013042207dc06185db02d10196009800100c2020c060861900de1a6c10881570296512c1d98953133a040431294010bf6258c6fe81ff02420192062c0130002018404180c10c3222d2060c00100c2020c00982112e2a03c470282b7018602a40d382f28153004c06180c50bb65482030c06101d60184037806d002608440548145024604cc4e781ab01ce0bba054c06100da0844009806f033e02a406080c70f862342063c0b90572083416c40c180c2039c0368211002601bc0cf80a9018208340b4813702720b6415c80b913da1c44ac7808e81830184037806d0026053446181b30c320cd426288de81530184009814b0152038c07481b9000d02a6030814b0026084405483b501ce0b642fe81008153018403682110026055c037819f0296058c07384330202186419a863d0e4e39f404740618026031c0948061018241ca030c013018e185c094821100020ee41da883f014a02a404f9073028233240a780cb000e039407682d90a9e241c0bc817f10920fc4a2a81110c560d3406c886b0b624edcab7806117b64e4c9c4935523124e6c227892a82230004063801302520ed441f80a50152027c10890730282032c0a780e5120e52f41b0854d0661032e06383b50026049441f40c78026084483980c70182049c09181110285030600994a502d6030431e9646818f41cc0098211018e049c09181470196050e0b796510d49031e83980130422))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd437e853b05b228343f38921144e25dc83941eda082419c844905920720f0447b946701c903660b1815d27d9006e1a583450cc6082c06c94bd2936002c07181f3039e1ca400d81ed2d4614ec4908a1483db082c1a2834b297a073c3dc87b101b2526c0068329001607cc394806709821ae44bb81ed20e50ca647184ba81b352f41a5834501b2082a00dd4bd0416019c1a2834b0035082ea5e834501c60ca403386630666089492f820b0df65ce40db9073076a283437e86f505b21364062858d0b7614ec2be80b7007219fc611420b8026198c19486c70d561aa44bc96152936002c1a280e300ce06dc83982dd05c6283421d820b08e10cbe50680d30a4d0ade1a582b71d4603a2194c013076a55ea074c9c72e76271c24d80e8856f58641a283b701c61bec98382b7143d0c6e34d83b727e10c661bc899e828305041744313856240ea188c01301650c26506860283a31f040e840cd8ae20332124ca0d049108b6506822c8433034c10c42db941a0b6a13bc7ed04ed016e02d8af6860b1ab4a6f42df836a28342f741fb884607ea166c65b13a90af63f989ac83071a9c0c1426b844e09aa150c56513550a7e1838530853b195c18c42778e2a0f5a129c80508e90946339829c8473004c55e42378ba20a9a119c59f01be177c55e42178992277426142118df621020ffc0132af504ce3628459053204ca071c0e3293507f6299942e83f35d2cbba41d1abfe23cc38682c50ded071e10b82d8836728341b941a38026068a0a0c1411462123409f41418282432c15682b3091a434a0a0d777091a286209fd0b1238a0ac4bbb4089941a537c1608daf13960b640448379036503a6807848d200d033626a813e804b071c36e93dd019a141433d82bd03fa18dc31680252a8a0504363402581d21b749ee85050ce607f431e86370c5a1bf4012847509a107263b591fe838f1b74282846b057a4f7406681f10cf607f49f182dd0b761b0ca0e87b30d1d069e0d392110ca247da0d3c6530cb24d52074c6dd0a0a119c33d846b057a07f49f180e9038e3f940b1815705b210cc16e825f0a76069a0e3c1c70dba4f740fb81e903e2141423382bd03fa0e3401f85b702d1070e40381c2838f1b7415e93e305ba1b7428293dd03d219ec0fe8811038714ec30e40e98dba18dc1a980e8838300f40758f60837710343dd87b30822101c17189950a6621020b8c17122fd06c62a68d99177e02ca0b8d18b091e123480881712339068ea7d80b282fb14cc0ff812a82e305c4009865b0df6261416e4171a2fe462c6fe8477230105ae37d8013271d04be185825080df3fe4037911a81fb196c85e85c70d25030e00080110185035657485171949033ea06891f199903167148a272d5e28fa055c7df0fce1fbc0e840a383823252043c0871d4227c43f08210810f0b8c16c86d7059d0216330812f1301011e1048013084205f404380850156011c0b3854f02d208cc1dd877502f200442b086d50dae502406a40478156021c0428013002203140b58047010a021c06280a302d5031604380fd015602140fb80c50412233c0be8013029653c46d589c3019e0f8c16781a11075033e0438085018a052c6d580cf0802270c055801300220b8c1508690819f052c009801108b6033cac940fd818a02ac0428087080a0d1c1dc95e306c503160558085010e05f4210820900261e040b580c52b2e00f41c640c58156021410480870f0205a446781f713662eea055c0870412021446780c502d205ac3c9948303ee02ac07e87c108b50446138827f034503f60098011019f00f43e49604815705f4b9380aa818b08240428013010e233c1dc817d08122eec39081cb038e0c042ff8d9881470eec0bc40858246049c04283bb028e09dc2a7408590da0824210817d010e048c09380c501460204042857f025503160098011046e19a2051c1290246021c0be80130022070c03580c50146033c07881c10386049c094812302fa1084104801300220df414f89930cd103c600982de819f05f436f83da818b049c091808702fa1084104801300220a5c9e2866700be0df444c89552a3a520cac940a39016028c1ef93c70dfd028e11c9482810f05f421080130022021c0ad81230252049c4a6837d11322eec401886d03f2044402d8297124d021e04380cf0412028c078817d081217dc43681c72ece0312078c5b302fa108410488030f420912067c2090891031628285770a0d028e009817d084200440518527081201ac0fc82e2814710240fb808702fa108410480130396071c0dd81b1007a1a743d0886d059a256a043c0870026004410480a304a61f240be840912a502ae4d983e28147004c05180d30342004c05580a301a605c416f40ab8146202c0b880d30f45028e043817d084208242ff81c9039602ac051840101e20c142108013019e1a7411980fd0189033e40585b3002600443bb82d9019e1b5c163846f0d820f9a182c0130f1608c434e40f180260824043817d0bfe072c20082e2810f17fc2d9812702fa10844a6812306fa004c0088899010e04a40a48209291a1604295805b052e1b7cb16863f01e1021e0df81c309de021c1a9837107890bee5008a0282e30eec0b842179012085c21e42f398c6093c64542ef8e0a4692176c9b30995050e148814285af0cb407042b78cbe110a15ad4fb1751) (q (ReplayFast.packedGroup 6 0x8b434a80cd0e110726000963309d6083c05941a38dda01cc40c80010a1e068c56b82ad0d9e1ea434a856f15f9068e37686fb0db61bf403988190dca02440a881d903c20374417945103460b6410382ad0d9e10cc31d827f0391081e3ec81e1171a2fe413a82be839300ec28786db0c9e1f641c7875b039211ec335845d0c9224f4031826f1905068e37d86db012205440f087cf05a6068ca948207055a09fc5c641a38c122f24678828127c6070437340738122143c0a881e10f9e004caaf81a300e61b9437686fb1ef20b4c32a86db0c9252f433585f9007609d40e48ac9040e2f22039c50f0122004c0d182e101021ab437694df00e6070427586e713a20c4e24a86da85c305443ec860903b207843e78afb28da34aa0d1d55f002602440a887d90c1218140ec81e10f9e0c4c0d184eb27c60b8457c946d1a510c4e40886e50dda1bec7bc86550db61924a5e866b0bf200ec13a81c90c76036424a86e685c35d2c3d580132a0617cc64a42778fce09dc1c441c98eb61a34410411182220722103c2072cc907ae0f5801315be0b841c783bb077231bc6318207062610a41f98bf686270c4c0098adf17360f9c63e8d3f18f50f9e45389170a421baa189c31303d50b860f582e1062716d463d42e183d60b64407801302560b7437d879518be023a153d587003a0a9c085426d840e09b20f5c1eb0b4631ec69f801305c207ac2d1945b18f507ae63d83e718fa07ac18983ed18de0fa45fb43ed98fe004c56f945b1736058c034868b07da59ec63943ed8a3a1bec843431383d60f9c63e831318de516c0b18c7f17361a2c0098adf00d210cc37d905e862707ac1c783e718fa31fc0098adf040e1ffc21688a5125a0e3c69f85b118ee1ce4189876887d30fdc1f441eb98fe07ac16c43e9a9f62cca189c68b173507ae0098adf28de2e6c1f28bf707d2318c1d0967b29f602cc63981eb0a3a0c4a1f4c40d28dd0f9e0099416840b109cbac83f707d107ce4be8360838720f404f40858f82001c0424111802604420c0c3ef231d044675181630222463c24681631d4604440ac81f328120f9c94281810c1e161c66a8d0a83030564751816300fe0bec1f38e3b1cfa0fb431b8025030213242b881991a222d6a088c15f02b23a8c1f3816307de123423b8205022238ec73e89db0c6e19ec01284ff06f601e437e81c329d90446246860f0b0e342c088921887db38ec73e8637004a3e4427f837a840b081493143e782c6133475181c900fe0bec1f684dd07dd0bee1f388248393280c17d81c887df0fbc138827f24d50fbe26991aa87cf0f9c138827f21850fb68c784dd104901fea0e807d00fe0dea1f3d0b104f2427a108ca0d042107f650681fc8633283418c4133941a04ca11dca0d047502ae50680aa837728340dd41c3941a070a042ca0d0109030e50680c281fb283407e43e3941a235a1f0ca0d0ba109865068260843f283410f40ef941a03ba036ca0d00d9050e50681428107283404143df941a19921eeca0d0fed05b6506816c87b7283448243d9941a266a1ebca0d095d0426506810887ab283442b43d3941a164a0d6ca0d03590f46506859c879b283440d42a1941a0a821e4ca0d08c5094e506825281632834058409b941a026a1dbca0d14450ece50689aa837328340dc43b1941a262a1d6ca0d10a90d5e5068356875328344ae4339941a0ce21cdca0d13bd0e565068430848b2834122438d941a27b21c2ca0d134d0dee50688c286f328344e24375941a26da1b9ca0d12ed0dc6506898e86df28343be436d941a267a1b5ca0d11e50d8650688f480bf283402f413b941a04ea027ca0d009d0136506804c80632834018435d941a16f21acca0d0b750d5650685ae86a328342be434f941a0d3a1a6ca0d0a750d2e5068532868f28342934345941a13ea1a1ca0d09e50cfe5068460867728342234335941a10ba199ca0d08390cc650683fa865328341c64299941a0a62148ca0d052107d650681f4823b283408e40ff941a03fa08cca0d023104065068100859b28344c6426ba63209aa14bc0591fc905c62b881708447004c008872f0e5613d411e41fb87661d1411189990e5e532c386801300220a5c5e885b31c5207ec194806b05b1088e506801300220a5c3a286750662088c1664331865201ac0bc4329941a1d143e0895d260e0ecc125417d941a05f218dd3b700024ed2118ca0d0461006e1b0801b06b905c62b781708053283401441c7838e0b7211bca0d046d09b6345826c8627437c21990ea856f006ca7b41af83d606bc06f428b90b2243c14540038332000a146c70b2bd108ee33088850692112a105c5872c5507ce146914083db08ec13341c58036509a0bbc01b27e103962c38997003a575a071d0f9032e4c4a03ac56b0ada1b4c2b893ac8053235ca0e401b80360adc1a28333069a526ca5e8ea301c600a400981f303da05dc37d9739206e082c03a82b101be115c47c81c50782039456888870a3a36f2105cff7091a3ffa0bbc34d06660d1415b801b01c63a8c0f981ed297a004c16e82e306360edc1d4851f2ad65ce4a7d80df02ee0c4c7ff41f386960d341a282b7003652f475180e32936002c00981f3076e0ca418d8ffd0416418482a857503210ca61a58345056e006ca5e8ea30df63ff4b9c820b832e3fdc2468ff883e73fac50682e30df6) (ReplayFast.packedGroup 6 0x196c3e28007069a0d2c1b0874306721aac128852e86871efc4cc928518be27da19fc745075a092a19cc33925c10cf6106817886734bdc503833925c104b6065812c86734bdca0586fb271a11dc97541d383a61cac19e432d89d650fa0dfc34b037d0c4e08c83cf067d050e18381430659081610289e0861b1eb43db833302a104be192812e83771bec0dd42e18b66527216fc01329e21beca8e942f04aa0b244fa830c85ab1eb43db8118857f1efc27742878dfa008209dc67f00c604ea10bc217055509b636b88050e9a21ba117c287057e0b8458682d516ba1ce40008ab504da2d4406f80690d160b7c5ad93cf16761c74117873d0ecd0b8616a8b5d0b520afa143c2d516ba0afc17082bf0ea62c344308b6305be0b545ae8739139a24d44558313050e2d42189c2df09ee0c4a170c5a716b50b7e16f8b5105c20afa16fc2df057d0b5616a850316c10b5615f828705aa2d4219ac6ad046d0c4e0098ab483db211c35c86bf0c7207b44bf42bf857e2d92165c83506990a1e1708b630d0a1d4c1898b630d0a004c55a83af076a2d0c59d8b0d0e7601a4165893510ce0a1c11780de85971a1416589cc8627004c55a8b630a421a6c97d42e1961a0e849e78b3a85ab2d842d88d3f05aa0b7e1d18b0c85ab2d8c0098ab50a42067c165c5ab16b50afeaaa8b60854b578c09541f38d8a1af40f942818ab2111213ac3c90b6d09be2c38d3c84770d7c2028342844754242db41cd842a199a0c3c0812a89051e02e8221289101463d687b7042e04641ac86612d461f0400387bf044653ec009820904b2268411e86e1039a051c0c382cb2c661f24121870b0e1a0c24a5f956b030a26bc908935525864e6c9c98051271107363d687b7042e04641ac823d0dc21f04009820913421efc33096a3041207340bd83c4842f08ec10b82598026179211dc7070cc2088c39a42178e0e1fbc3e080070cc21ae412986210f82001c35c86c3000219843d687bf044653ec11d825904be085a12cc00719ba268426d81e90c8d085e0008217192e34f4512423ba9f616da111c72f0f5a1f0400382230d7220d41ac422380261eb4111836f142d052600080110691051e15c80b909e905160a38145029204aa116c14708a1015602a93da81db08241f080ec841f0b5410781fb07262e041c88b7c841f2dec60082d5072e07ec5fe42078a864ed20b8d6150cb651e405b834a80eb1b4c2b5807502e246520facd0b0a3a2bf20e4c7dd0761008637a87c50f661afc355800100220ea451b8835039207d4ac8850b22a621f40f8853727e600442db802083eb1afc00080110d561ecc51b87c5098e172400e83b283931afc00080110d560ea441a87b3146e0f643e28cc906ba0f6c2e481c9054a132443e800d2c9201720e4c7c50f661afc00080110d560ea441a8a3707b20f6c2e495b3031e0d74664887d1cfa01720a9c14702a60c2203fc001002201fc0e4872b0d7207b63d6823a839301fc405877106a21e043c18661000200443958349067101fe36186fb00fe00a40e481ed0cfe41ca0f6c6fb00fe000448181c9109a07b20e4c1f50dea072416c87e70002366405987b3069a0a4cba580f5059e010c48e41c98df6072403f41f586b21cfc3a087e4839310cc035407f8002240c37a880b0fba1e4c1d8807f00b9050e0a182ba80e7197419980d680ab072420d807300a903de19180f70ab657b202ac6ed0626015437341e18d563d8427586b08393015437384930dd901560e4829700a9076610995b6839311740e486ed08f2106a0e9c7c1010a001c3194085810a1eb40fa41c98dda11ec36d807380e6068e3bf808482a319843db86bd06ba035a066c975187101560d1807300aa1f043674055819a1a54376815103921c242dc80730c0a06742f688ff1166183402a40cd8d2a1bb42ab85130ac6106c0e4870900e61c2caf480cc839301cc3df81d30db601cc2dc81510d2a06640e4808483a71bb42dc86050ca2068c0a886950ae2066425f8ef6839301cc30286070ea61dfc20d85670bda16b447788fa837f0a6434c41a38f7e01ca02ad45d0bf1014e02a805305bd03960df824880e71bb40e9850f0caa01cc0d1856f0d2a072438481d300e6143c32a81a30aba076428980e503c20336066845c83c3161cbd140cd88fa0332072c50f0caa074c03981a30aba144c26b81d901ca18240f0854d0f8a1ee4a5995e9051e495c6828c392dd6251a0f0c6fd0dea1bec1e986db08f61172039c0730b7107660e980730a1e16e4376841b0caa15a40d141d381ca16520e4c0e500e6143c2dc85950dda19542ba81a281cb01cc28785b90dda1aac0e986db03921a5427387b10f721f1400386cf01ca15740ec85130a9a171419a86d50985039627386ab08f6117407288590f9612542fc86e70cc6496c02c821e83b315d42ae870904b2144a072c8e10a6a144c07284910835074e35581c90d2a139c37d89d08393181425484e111f9068e26b84ad118237a20a8c5b90d2a138437640cd82b21b9a039c013019a01cc048850f0c0a068c37681510166325426688190d2a16542b785ea82a305443ec860503b207843e794fb19ba351ca368b0283470334b1984eb0166074c17140cd819a52f42fc40cd8dda1bec36d807310320004287803b034607242ca8db1119222e442e88af12322084367863b0f52))) (q (ReplayFast.packedGroup 6 0x3d6a3d82e7039903b605d82d316f1029647688370b06077c0ea80dc81170aa41674087828a048c09382090116021c0d5810106fa04e2045c1450246049c35680ec810f0514091812700260044043815b02ae029421d8051025208f41be822d023a06b410b821b0f8e0d4407a947100c600e405b86c5011504a637d81b6814b0594043c087028a048c09381290412004c0088627041e0b64171837d08a21bec0fe80150276015c0ca4087828a04a474c94fb0412004c043806b0c4e056c0ab83af014a08f437d813d03e20db409a86c305b504f60438627024e029411e86f50876056c035814502523a6409194fb0026004408e8153035a05ec0bf86e9069e048410b813c814b055c0ad806b02523a64091812705a60df434d81530149021e16c8165024e05140948e99024653ec104801300220df42288101061206b400a817f010e0ba409d9591078a0c6a0b2c123024e04a4009801105b20b8c11681fd02ca09944264227a4063f3a0fec6d701e9000e4919091000500264018008800b0c3c00241ef83de0c62044c6ad01110446009811083cf18f4113419f82ee0a920c1c00103f9057e0098010811707c4045414d8fce0af2088c1e904c10426290819e819f1ab40c1407981d608c2003c14d000e004c51940079d4601e40a68163000e09dc000957b0221001e0a682d904ee000437a815f00f207b408480cf02b2058c00382c903cd07b6a0480cb007a5514194882301e9079e37e861d0002032c37a8ea32af6000425a82c30da2073c11d82b4821309dc37e815f019e187403c81630739033e13b814d05b20ae405c81630f62033c08482771d4605340b181590f620b6415c80b90b6a09b40e392470d6d04260f685b6819f09dc1ac86f5029a0b6415c80b90e960d5a03cc277029a0b6403c86fd057202e406782630671033e02b87b106e101e613b8001029a0b64163837b0dea058c02b86fd000e0724a048daf02be032c30e81090b6e079c9f195910a3e35243558cb7019e1b0403c41e7af0e079c13a85d306e1042630e81090b6d09de0bc814d82c60532100c7fb07020c4a097c2fb025e2e920a6c14d0df6004c00881ed029a1bd431384370026004440f85b70d7e1ae43d98a36829b207c3138277029a057c0ac8013000e4f3c100427786f24c1c3b983a8840308c421b840305ba50247518e9704020abc36881b32b22034c370818f196e09dc08c42af9d46281407089af1292484494e82af1811080616e81db0fba063c100956b03021b445d4400782c61f04003814980262872003c6c30f82004c0b18007143a1bd41b540078f82001c16887ad0f6e1efc3308a1d0d72052451b822285a31f0400387830efe1dbc0f683ac8593000400881ec858700041688233096a2522145ce7d1c5201720dcc26b07e104be478812f037242ca0d2c9bd15c502660d28298812f025c56d80991575069604b8099159904561458bd317220b445f5851b05922c4c04c82c3279e2f7c07081150bd213941fc88cd03490b465c882c916260004565820305162f4c04c851d05860b4c5ce954b106221149e78bdf01c204542f49666822b03845f494fb162604545ef42c3858605e2164d4fb17d10b0e5f482c329f62c4a161cb91179a06341fb828b17a62f7c2f4800101662b2c049851d21d61f1488c42a9858a0aa43ce8118851756a45f44287815e073c17480de8457073c4b9418785d255bc5c140ff85c6202420780510556086ca5a891d06860b3a029c03d030e38f402980fe844f18b431b8263070d06e618790a280131cbc0044035825e2792019c035007600cc87c4035806a47da068c8030c520462012c0d109fe0094239401f838213ac113865b0c5a24dc0db90731fce591c27e81b92d86007c2c683a8844f1aac14386c6840b53b469e93b483fb1b5c36a9680827f5ddc09f82ad0566434a0dad45b01b21bf40bc41b3802655aa0d4c6272af503fe00393ef010206a40da822b004e250416180fe83170d8c3ac879305ad0186145881c800b21fc42f836704f23404002806081af19cc2c395db08da005ca4e86310e26209c575834a80bf0814bac404d8cbe53ba01cc013044e202416e82c9009a015c01c86bd0d8a0b3416880b68073013402b82dd05be3a8c16382c910125854a5583af041a0cfc05986270f8210343e283a9086a0e0c3a78101125e01c401c9509007e0bc41178317094e28244f4911a809b017c02686bd01ae06cc4a140d79012017c02683510d520b74164812b03fa25bc839405f85a20b72026c04d13a2250a026c2dd05920b0411388090d8a0134135836101ae02dc14882cd002a005c17a843308721f1c92f818b00bd0bd640482dd059259ec13a812a809b0ccc02642d18cf219f41a682f505a258541a4940914c60f121a4c6751285062e2fa85ff03150d0e1a894df07c23a5c16289e30201025e04a809701bd0ce637a886e83ff1f1431381fe853308bc45b80de84a31ee43d8829904231becb9e41c78f721ec41288211038e1ee43d8928513ee097c1ae85b11cf9071e0e3825f86724c2c503849725c5071e12f87c50f721ec494289f706ba39f4af9858d069a1b840e3425f84a21f1400387b10d7e1ae412f83590c4216da12fc6b90d7e1b0c12887c50f721ec419c825f06364c2a12fc0070daa28dc12f425186864c1c3dc87b10532) (q (ReplayFast.packedGroup 6 0x8e0118d7505c5008e00880310dea008a018c0110dea04b403f8087039d008e35f86b9059500860398779292d007e01180190026004415b88050d861afc35c86fb007a0ee403280210f661f14a848031040e1bd451b8331003e55bc11087e504ea06da00fc0b304662f3c00f911880cb201437d803d07560adc03d801905b21bd41cd87e500ca56440c787a106b9019615b88050d861bec01e807b0026006401183ab0dea0e6c3f282d9077202cc35c86bf00ca022413582c7044219f43d687b10f42006ca8483cd040e058417481c280cb004c05980652a12081c057956f161d01963d8835d20e500f635c86bf0d86201400c801300220b6437a8049007a01943cf81b92b21019635c86bf0d86201415b80230032004c00882d900921e7c3d887a12a120194103932707ea1c8a024c26d13220ef201ec12d07b20ef2018d3e305b1008e011802b8df6048a011c07b00320b6437e86f50d7e1ae4135810d00560cbc011402b841200c41c283730f620292011c2092a42042429f84c10a162694122834d0f6652d200cc6fb0032055c0ad81b680330b4c21983b5075e084c00c802300ee1bdc0118d3f005600641da803d110610cc00980110092548437a866106d6014436182530c8e0c6c05982e8809300ac00c801300a20474024402380d200ac00c803d05a610cc40983b5075e084c0b1814f00fa1a0c00988830f7e014437b86c30546187405a82e9004612d203ec01905a610cc1da83af077618ac38682a680ef004c31589b301965482034c3bb00320ed41698433075e084c03495f50e1a561c3d0816c80d301a41da803d110610cc37d85cc80d300ac00c871b05a60ed41d783bb071e004c0708069157e2e7c5c980bb175201dc49982950ecd01de0098abf29f62c24101809311da20dc06d80dd0932120c635952d174d01a61dd83b501c200ac00c871b007a0b4c21983af071e004c03480770ece16ac5724077875e004c1da8ae105a62b741278019071e24a444595a502422b9a034c0e10e36220c034807701060a1443289310ec61cec03e4083910601dc070871b049a027c03480bb049e01f4499883701b62cd4a7d8c8e80fb004cadf87630ece323439b85a303b2567c658407781c21c6c009807d049a027c1278c8f2cf653ec03b82f3191202cc0418b34813f004c632967b29f601dc0f58c6101662cbc041d497089e276203ec7cd00d20a14431886528a224c449e87670b5607aa015c0190056204c109859880570eec1d783b51812006401e88830866084c0158b8f00fa07dc0a782ec80fb0eec0158b8f075e0ed46048019007a220c16984331026084c09c86770b6e132a015c12100330ed401e88830866204c1d782130026004400c802b18120aec08f807d0d7e1e8435c8a3880fb00ac1098433076a204c1d7803d11060eec00c8c0905a601f40a7813905761bd4148810a805701f40a7816300560ed401e888308660b4c109833501521bec09f849b05d101f600c83b5007a220c21983bb025200ac00c83b5007a220c169843310260eec10986f50df601240b395212b6e07bc0a187d301922ea2024c43301a900ae00c83b5007a220c1698433075e0eec109801300561b0c49c80b312060444adb826701060aec3e9813b056900ae01e8213029e004c36180b0803300f400994fb003202b4492807d068e516a00cc0190df60ed401e888305a610cc40983af0776084c69f8c6b029e04e40a04019a9f60ed401e888305a610cc40983af0776084c1c7801301be012400c82bb05ca047c134802b0df6027c11c8b7d01da2e2c101817505d62e242d881d8813f40ac2e0832b04e6065c177827b200100660708b7b003206f43459003292a3ff2024c81301b100f62198813076a0eec02481c502ae00f40b180d5013e539c094cc0908fe0dda04fc013077610cc0248157007a03540b1881300221bd43308253036a1ae43df8395013d03560e282d30df6166c0a04049856e012403dc15b0251012602482d3075e002c133800f0866204c1da8013297a010c03d81d90b621bd437d87fb02420aec5d48cad2ade090406a82a104dd048637a83b50776004c008807706ad01ee40983bb002601eca7d80b328b613b4111407b808652f416983af0016099c0078433076a0eec10985b7024251fca90807b0e92132c5d4813b8df6032209cc34503ae08da09ac65b2d4605c2097c01329d904b635f86b9106a0ea208fc11f06a9049e073934e811f023c0b190728247023c0039072823f0bf40c183dc823b0f8caa24109810e1402080c087002604b207cc27f022902fe1c582fe802f200c3d9835d002e102405f821123e902fe23980151d2e0a2c06282dc802f200c3d9835d0422004440187b306ba1f140f991f50f1e092c0598e2908e61cfc005801727fe0c04a4e8883098a06bc09740998132037ca7d8c54813302640c6801315b202cc61d866d18910266ad48c54812b0a6404c81a4806b279401a9642803f0254a7d801f17b50296043957e803f0254a7d85e10bc62f9466e817f010e0824688801f0395025608085e917b6178440394fd0202179c2f48bd92f22178408085e90bce2f64a8f8ac7178e2f7404a851d14b604540c8978b0b62168c5eb81090e7203e41cc839f174a0bdc5e0817307d602fc5b488a911421f440528895023e0f1a080d575161d) (ReplayFast.packedGroup 6 0x200c0688065256e0f2c3e38047192a08cc87c40278052006c94a800d00261ab437d865b0d8e07fc0fc85d905c5006e00d9313004e1becb9e86710cde0ea2013c00d25ba000c8fb935504fe009c3a9802f26ae0c9401891750c9a21644498043007a003496e9355000647dc018917504fe009c3a981a7005e4d5c1928061269e00dca1592b70e06078a021c365074900f6017800d0062000c1af92dd23ee4d5413f80270ea6069c9ab832522ea01849a7810f0f261c5c1704031804e0034017801b262600f43dd8030807b4d5400191f7001a4b740179357004e1e4c01e882110b2243c1928753034e006c989934f05021f149a9403d80364c4c00180e5006500c643d91f507a900be00d87c12625009e00d93130f82003496e800323ee4d5413f801f930e045200dc00d25ba0a2400191f707ca0ab418e801f26ae006c9aa898704fe049414e8701256e4d3c091937701ce137c20a828f070214b410e847f26a1006e00191f7003e4d5c00692dd063a0ab41f282890df6196c00d802701c241741ad925504e204943808126804f007c1f2825104361bec144806b1296095450f401b8df61d4c00d80fd26a5006e00191f7055a007c9ab8657001a4b7432d86fb0ea6417492a827110f2216c416885310d23cfc04c801b26860cb4a1f90f90066133404e401ba8fa0a6c1e186cd0035007e00191f7055a007c87c8027000647dc00692dd063a00a49aa827f0fae216444e87bf07fa06749a94027803e000c1df83c1256e36b41f282890f7e0a1a00fc7ad000647dc156800d25ba0c74014801f036e0f949aa827f0fae419c3df935310b64244330828909124ce4013917500860a340f0824908be564c6d64027800647dc017802926aa09fc0d3831d01ee066c12e934f022e4d44079820a803f000c8fb82ad01d6003496e831d00524d5413f87d710a621a40e093431b6a4adca3e83bf1b5a45d402880df192a066c9a9401b8eaa1d5c3ad80548007004c001801b1ce645d200dc0030036067c0dd93f08037003496e80031d264d5c193804905ba0ae4171842726aa261c75190670506045424483a703b64ce44488cc9003d000e01e800321f250f49aa8045001a4b740248225022600c4833942701d630dc00d82e3130e01ac08a827924aa531c02b837f05f2009c109833a8063003496e800321f250f49aa828300ce044c022812b048e57ec121863126ae261c00d8539022a4d3c08782e080070124001803102f1000e001803d9c6645d2001c00d26aa01a44c393571d46024496e9313007a044c0718003252a0ac446280de8007012444b81ff26a615cc001862280d3024475190670cc64c4ca2e917501c61eb4244933900a21edc06f835d05624a540e8896480cb1c0c0028e5480930034a5e90f925ba01240148c371d265614a2e935520ce0174989834122ea0a0c0f28197256e4a541e082b116fe115c06f4049a5ba1bec37a86fd29363a8c9aa89870016419c02e82830392045201ec321063e4d5ca2e917480731e4c3ae803501c100c6035869a805319743f88084804b05bc0c9810500e9008e006812a803f217c00cd35524aa096c833400d801a201c00c8013042a007c4bc961527da18742d8814f0be20f5c16e93e308da048a00fc013001a0da400cc00d1022036400f400d801a022400c801305ba0b8c1d7851f0071003600c8013004a008c16e82e3086610e400382b702d600341da83bb02ae04a419b89af24224ca415682b3253a446c16281ec80471984012800700320adc0b5800d00260b8c21d8433004642a492680310052370c25e91bb00a20332018c0190f5a004c00682e30cc2009400382b70022032c1da83bb075e055cb7686bd030a026c3e940238026006400682e3086610e416e8025056e032c1da83af02ae1efcb7680ff030a0474011402580320adc0b5800d002655bc01280310cc2370c16e80c10f5a1f0451487bf00a207c405982330bba061c24091188063003400c82b702d655bc012803d0a9a00c45d4801300320b8c219843908760adc006829f062a033c3d085d9177a5584051806d05d22e3201ec01300320b8c21982b7001a0cdc5d480318026006451d40258032004c1718019001a0adc0b5956f0026004421d8433004a13b416e808f171a173c35682c529be020401840258866003415b816b2ade2444b3a973905662e32011c0af16110066361801f002605ac00880190dfa008c3f386b90d7e1884091805901dd008e37a86fd0756004c00f815701960adc16a83a9069a031a00cc019001a0b6400f893900260adc00880230fce1ae435f804880471bd437e801f02ba052c0ab834305aa0ea41a6822a801b008c361800c8047004c01e800d802653b437d801329da0c6c36a800d2c92007a006c01329da0c6c36a88050d7e1ae415b8011001600343cf821f2b22006416c400d801e003400581f529da201418d86d50046004425d834f040a1464260837504a6030c01287b1046900f6008956b05ba0b8c9f180d32b221b8421d843309ce1aac25c80318d8a0c3413582ab0bb2022a011c4b50002029a00bc0172e7a4c1c3a083a91439005e011880305c60b7400b86ad0d7a0d4435580b30e86086406280390b7e207c0f494ed0c4e07743e094f70f260604003823300dd005e00882e305ba00c4313840d002e048a018c7ad0011)))) (q (q (ReplayFast.packedGroup 5 0xa6000823c804f028407480bd11f1008620581348017000411e8005800a445c87c800b08f2440a005c005001a04ac002911721f2002c248911a8017003486f8005222e0ae405c800b215643e43398dfd12f24f8c37084cd096e008488e8569064a04c4392869b03f653c2002c0290ea600b400280270f1659d2013c0290ea600b40028ff921f2002c855865921be009c88e832504ae2164b3a890f01ae00aa013c753000a068cb3a4005801642ac87c805902b201c484c8163001e437c1918005004e082c08d9114800b002c855832321f21964019911d000a1e4488d804b222900b688190f908fa001c7fc40298052002c85590f90d36446c016805902b201c484c800f02c6437c13f8323022a046c4a4820b222900b634d967480531a6c091400b8026002cb3a80410245002e0bb95e31ff200a488e802d222a43e432f8247033e002caed8bb2805b437c30a909921f219540168753009a2eca002d0f9223a195401d8325104211ec42988592206243c015852d0b0e42fc002854921b100ae88e91150a821112013c1a3223627ec13f816321bd0096000800d0f82052200fc00103a6048a000c0010055004618386d1006a282c081820080030004008800d0d7e201435c80250daa007c02e806326320b3200fc007003d009600f800d004a001c02e4025803e1afc4b7931906b1007e00f800d025600040658c0b00b2004435f88050d720dd43cf834f07a1007e00f800d000204ac14b959f007e116c21f8c0b1d461bec73e86390cf6094c1a68293004a017c0c5401f801a04ac02c86f5000200440a683a88037004c0068a1c8033004c00681a8802b270c6d5817c801327f40149213211209f497e4003804e4d5400692dd00061d7c9a88007004e0034001898700364a543568013001224fc02e87c11439002600f800d25ba009c00d9295005e00c4429885f00120ae416080188013004c006887105b20b7400a8813028d000e004802726aa000c8fb800d01f24b72018c02726aa000c8fb800d25ba09fc00d92950026069c744823f19de45d4019805320cd00be00d9295000647dc18e830b26260f2c95b401f8012009c9aa800323ee003496e827f003e1fa43f382d48013009c006801b252a00bc4f98008805f00343f78a110dea284c43d83ad011a0afa004c02700364a541828013001206844388353023200549ee8ac30245002600d92950d5a08a4017800926ad00be00d929505820ae400692dd060a1ab40139355000647dc38d8793005e5d2c4e980331042214c42f837b003100be00d92950582003496e800323ee0c9438d92550ea6009c9aa827f00364a5400981a70452) (q (ReplayFast.packedGroup 4 0xdc35b821503ce401409b805b00ae05a401f8030802f005c00d96ed05fa000400686bb000a05e40ff85d88037040c0838023001a163c0094017802e003400d80f5026e04040b4401b842a005e006812b0027000412c8001002e1eec0028007001a1ecc0228ea30f82004c0d9803903fe00dc03c83c501f6062409140138052005c3d987bb000a1af436295910dc2016401e4005800a001c009400b8096002a009c001001a014c0028001025e004c0108e3300021f8c355800b0006003400d802d067a08bc0748199090d00b600687c5118a08bc07481972e71006e26b887480270004097800b005a00040978003008e1384000812f00360034009869b13fa244407484870646491c5d44047800204bc00680130d3627f45e7402d800204bc005800d00261a6c4fe8bcf000204bc0018087089e011a00dc00d038e4be2002c01b000208f4016812f000900b6012800d000225e43c98179041a00b4097875c805b01341178c3d012600b2029c33d0621006e0068311041a00aa00bc0010035004e009801680a3057c068404d8026025a025c013012901260af8150808f004c0d7404582be04ca021c15f0155010600981b0807b057c10f403b82be243201bc013281100ce0af8a368063057c1c6402f82be02da016c01315e900ae009800105c5) (ReplayFast.packedGroup 3 0x7a451480f0801f00243e287bb0d8a54240024009a9ee00340048a0b001e0014a7d83110015003ea7b800d0012000c00081ff0d8a0aac00b879b005e1e8405f8303001e00742bc82630479005e00480010f8e20240bc400980061c343d6801f0092005a001c0032ae60024000869b0006005430985b10f620cc40914009800616d400a4003801a004c001871b29ee00245d487c12765000e00284cd0026006c9f88e99004e000a00dc01b0026003401a902d1751006e00097870a22048a00bc661002a000402183ac802b005c000869b0d76005c0098025001a005200bc029001a097c012800d0f26008c009945b002e))) (q (ReplayFast.packedGroup 2 0x3c00386d1002256a40098155044e0d740c496d1009d001e00487c50002005c001800900161af400787b30f7653dc00a800100361fbc1ef80071751006e35e82910066014401d83b7037e048a003c00d000d005e49d817880170004002804129f6002a003c00720590046000800d000a5a8c49d861d0022) (q (ReplayFast.packedGroup 1 0x7fc00085d903f208f4ac8826b144d001e00c80048007000c00082588007000c006881f0055000e00081b3002a003400194f700121f043dd87b30f8a) (ReplayFast.packedGroup 0 0x1a00ac40f800102f2001c00187c1000a1eec36286bd001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36594 : (runProg 6 (evenMask 217) (s36594,get4 s36594 0) p36594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h76 h84 h86 h88 h98 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3273 63),Z6731,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4336,(R Z7256 u98 98),(R u79 Z757 79)⟩,⟨Z1529,(R Z5329 u86 86),Z1529,Z1529⟩,⟨(R Z2396 u106 106),Z6120,(R Z2396 u106 106),(R Z2396 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,(R Z6863 u104 104),(R u65 Z226 65)⟩,⟨Z986,Z4640,(R Z7424 u98 98),Z986⟩,⟨(R u36 Z1824 36),(R Z5499 u48 48),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2645,Z6250,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R Z6998 u98 98),(R u65 Z437 65)⟩,⟨Z1285,(R Z4890 u48 48),Z7675,Z1285⟩,⟨Z2019,(R Z5789 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6474,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4140,Z7144,(R u79 Z656 79)⟩,⟨Z1382,(R (R Z5197 u84 84) u86 86),Z7795,Z1382⟩,⟨Z2203,Z5987,Z2203,Z2203⟩,⟨Z3112,(R Z6603 u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z6759,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4422,Z7286,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5359 u48 48) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6146,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z277,Z3614,Z6902,Z277⟩,⟨Z1064,Z4704,Z7479,Z1064⟩,⟨(R u36 Z1844 36),Z5557,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2713 49),Z6292,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3847,Z7027,(R Z485 u12 12)⟩,⟨Z1301,(R Z5080 u86 86),Z7706,Z1301⟩,⟨(R u36 Z2049 36),Z5823,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2987 u62 62),Z6514,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z694,(R (R Z4191 u84 84) u86 86),Z7175,Z694⟩,⟨Z1409,(R Z5223 u84 84),Z7834,Z1409⟩,⟨Z2241,Z6011,Z2241,Z2241⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z6635 u104 104),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3420,(R Z6811 u104 104),(R u65 Z64 65)⟩,⟨Z889,(R Z4500 u48 48),Z7334,Z889⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5393 u48 48) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6176,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,Z6927,(R u15 Z320 15)⟩,⟨(R u88 Z1156 88),(R Z4771 u84 84),(R Z7614 u104 104),(R u88 Z1156 88)⟩,⟨Z1912,(R Z5591 u106 106),Z1912,Z1912⟩,⟨(R u118 Z2791 118),Z6402,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u79 Z556 79),Z3882,Z7056,(R u79 Z556 79)⟩,⟨Z1323,Z5115,(R Z7740 u98 98),Z1323⟩,⟨Z2122,(R Z5857 u48 48),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R (R Z6542 u98 98) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z715,(R (R Z4240 u48 48) u84 84),Z7197,Z715⟩,⟨Z1452,(R (R Z5251 u84 84) u106 106),Z1452,Z1452⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6662,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z6838,(R u65 Z129 65)⟩,⟨Z960,Z4592,Z7365,Z960⟩,⟨Z1782,Z5422,Z1782,Z1782⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6208 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z3703,Z6977,(R Z379 u24 24)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4813,(R Z7647 u98 98),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1942,(R Z5676 u48 48),Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6439,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4018,(R Z7108 u98 98),(R u76 Z610 76)⟩,⟨Z1339,(R Z5161 u48 48),(R Z7759 u98 98),Z1339⟩,⟨Z2146,Z5931,Z2146,Z2146⟩,⟨Z3092,(R Z6567 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z739 15),(R Z4282 u86 86),(R Z7231 u104 104),(R u15 Z739 15)⟩,⟨Z1497,(R Z5298 u84 84),Z1497,Z1497⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z6699,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u126 Z3294 126) 127),(R Z6741 u104 104),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4348,Z7264,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u126 Z1536 126),(R (R Z5336 u48 48) u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6128,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3561,(R Z6868 u104 104),(R u65 Z237 65)⟩,⟨Z1023,(R Z4656 u106 106),Z7433,Z1023⟩,⟨(R u36 Z1828 36),Z5512,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2666 36),Z6260,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7009 u104 104),(R u65 Z447 65)⟩,⟨Z1289,(R Z5059 u84 84),Z7681,Z1289⟩,⟨(R Z2027 u104 104),(R Z5797 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z6483,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4148,(R Z7155 u104 104),(R u79 Z660 79)⟩,⟨Z1390,(R (R Z5202 u84 84) u86 86),(R Z7800 u104 104),Z1390⟩,⟨Z2218,(R Z5992 u98 98),Z2218,Z2218⟩,⟨Z3116,Z6612,Z3116,Z3116⟩⟩⟩,⟨⟨⟨Z35,Z3366,Z6767,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4444 u106 106),Z7294,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1627 u24 24),(R Z5367 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z6154,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z288,Z3618,(R Z6907 u98 98),Z288⟩,⟨(R Z1074 u86 86),Z4724,Z7573,(R Z1074 u86 86)⟩,⟨Z1881,(R Z5566 u106 106),Z1881,Z1881⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6310 u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u76 Z497 76),Z3858,Z7040,(R u76 Z497 76)⟩,⟨Z1305,(R (R Z5084 u48 48) u86 86),(R Z7715 u104 104),Z1305⟩,⟨Z2087,Z5829,Z2087,Z2087⟩,⟨(R Z2991 u62 62),Z6520,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z702,(R Z4202 u84 84),Z7179,Z702⟩,⟨Z1421,(R (R Z5231 u48 48) u84 84),Z7841,Z1421⟩,⟨(R u36 Z2250 36),Z6018,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3165 127),(R Z6640 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3456,Z6820,(R Z87 u98 98)⟩,⟨(R Z914 u84 84),Z4522,Z7340,(R Z914 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z6188,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3670,Z6935,(R u79 Z335 79)⟩,⟨(R u88 Z1162 88),(R (R Z4780 u48 48) u84 84),Z7623,(R u88 Z1162 88)⟩,⟨Z1922,Z5606,Z1922,Z1922⟩,⟨Z2806,Z6408,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z595 76),Z3915,Z7067,(R u76 Z595 76)⟩,⟨Z1327,Z5129,(R Z7744 u98 98),Z1327⟩,⟨(R Z2133 u106 106),(R Z5864 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6547 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z719,(R Z4254 u86 86),Z7215,Z719⟩,⟨Z1471,(R (R Z5264 u48 48) u84 84),Z1471,Z1471⟩,⟨Z2328,Z6059,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6671,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3517,(R Z6842 u98 98),(R u36 Z160 36)⟩,⟨(R Z965 u84 84),Z4604,(R Z7379 u104 104),(R Z965 u84 84)⟩,⟨Z1809,(R Z5436 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6216,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z390,Z3716,Z6984,Z390⟩,⟨Z1247,(R Z4822 u48 48),Z7654,Z1247⟩,⟨Z1959,(R Z5691 u106 106),Z1959,Z1959⟩,⟨(R (R Z2881 u24 24) u54 54),Z6450,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4034 u48 48),Z7117,(R u76 Z614 76)⟩,⟨Z1344,Z5169,(R Z7765 u98 98),Z1344⟩,⟨Z2150,Z5951,Z2150,Z2150⟩,⟨Z3096,(R Z6576 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z744 79),(R Z4290 u86 86),Z7237,(R u79 Z744 79)⟩,⟨Z1502,(R (R Z5308 u48 48) u84 84),Z1502,Z1502⟩,⟨Z2366,Z6086,Z2366,Z2366⟩,⟨(R u127 Z3254 127),Z6708,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3298 127),Z6747,(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4360,(R Z7275 u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u126 Z1545 126),(R Z5343 u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6134,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z247,Z3581,Z6880,Z247⟩,⟨Z1032,(R Z4668 u106 106),Z7441,Z1032⟩,⟨(R u36 Z1832 36),Z5521,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2684,Z6270,Z2684,Z2684⟩⟩,⟨⟨Z455,Z3826,Z7013,Z455⟩,⟨Z1293,(R Z5070 u84 84),(R Z7689 u98 98),Z1293⟩,⟨Z2033,Z5805,Z2033,Z2033⟩,⟨(R u113 Z2953 113),(R Z6494 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z682,(R Z4164 u106 106),Z7160,Z682⟩,⟨Z1395,(R (R Z5206 u84 84) u86 86),(R Z7818 u104 104),Z1395⟩,⟨Z2225,Z6000,Z2225,Z2225⟩,⟨Z3120,Z6620,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,Z6776,(R u1 Z40 1)⟩,⟨Z876,Z4464,Z7303,Z876⟩,⟨(R Z1631 u24 24),(R Z5382 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z6159,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3635,Z6914,(R Z296 u86 86)⟩,⟨Z1084,Z4755,Z7583,Z1084⟩,⟨Z1896,(R Z5570 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R Z6322 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3862,Z7044,(R u15 Z531 15)⟩,⟨Z1315,Z5090,Z7724,Z1315⟩,⟨Z2095,(R (R Z5843 u48 48) u106 106),Z2095,Z2095⟩,⟨(R u126 Z3004 126),Z6532,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z706,(R Z4212 u84 84),Z7184,Z706⟩,⟨Z1427,(R Z5236 u84 84),Z1427,Z1427⟩,⟨(R u76 Z2275 76),Z6027,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z6650 u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z6826,(R u1 Z104 1)⟩,⟨Z923,Z4532,Z7350,Z923⟩,⟨Z1737,(R (R Z5408 u48 48) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R Z6195 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3680,Z6941,(R u79 Z344 79)⟩,⟨(R u88 Z1216 88),(R Z4787 u86 86),(R Z7636 u104 104),(R u88 Z1216 88)⟩,⟨Z1926,(R Z5636 u106 106),Z1926,Z1926⟩,⟨(R u127 Z2834 127),Z6416,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z3986 u86 86),Z7096,(R u76 Z602 76)⟩,⟨Z1331,Z5139,(R (R Z7749 u98 98) u104 104),Z1331⟩,⟨Z2138,Z5883,Z2138,Z2138⟩,⟨Z3068,(R Z6552 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z723,(R Z4259 u86 86),(R Z7220 u104 104),Z723⟩,⟨Z1481,(R Z5282 u84 84),Z1481,Z1481⟩,⟨Z2339,(R Z6064 u98 98),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6679,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3531,(R Z6847 u98 98),(R (R Z190 u84 84) u100 100)⟩,⟨Z972,Z4612,Z7387,Z972⟩,⟨(R Z1814 u100 100),Z5462,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6224,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3733,Z6988,(R Z401 u104 104)⟩,⟨Z1259,(R Z4869 u106 106),(R Z7660 u104 104),Z1259⟩,⟨Z1977,(R Z5728 u48 48),Z1977,Z1977⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6456 u98 98),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z618,Z4044,Z7127,Z618⟩,⟨Z1366,(R Z5179 u48 48),(R Z7776 u104 104),Z1366⟩,⟨Z2154,Z5962,Z2154,Z2154⟩,⟨Z3101,Z6584,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4300 u48 48) u86 86),Z7245,(R u79 Z748 79)⟩,⟨Z1508,(R Z5315 u86 86),Z1508,Z1508⟩,⟨(R u126 Z2377 126),Z6092,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3258 127),Z6716,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z6753,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4396 u106 106),Z7280,(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),Z6140,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨Z267,Z3594,(R Z6894 u104 104),Z267⟩,⟨Z1045,Z4688,(R Z7450 u98 98),Z1045⟩,⟨(R u36 Z1836 36),(R Z5538 u48 48),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6278,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z481 u12 12),Z3830,(R Z7018 u104 104),(R Z481 u12 12)⟩,⟨Z1297,(R Z5075 u86 86),(R Z7696 u98 98),Z1297⟩,⟨Z2040,Z5814,Z2040,Z2040⟩,⟨Z2961,(R Z6506 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z689,(R Z4176 u48 48),Z7167,Z689⟩,⟨Z1401,(R Z5211 u84 84),(R Z7826 u104 104),Z1401⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z6630 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R Z6786 u104 104),(R u1 Z44 1)⟩,⟨Z885,Z4482,Z7321,Z885⟩,⟨(R u88 Z1649 88),(R (R Z5386 u48 48) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z300,Z3642,Z6920,Z300⟩,⟨Z1129,(R Z4761 u106 106),(R Z7594 u98 98),Z1129⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6334,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3868,Z7049,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1319,Z5104,(R (R Z7734 u98 98) u104 104),Z1319⟩,⟨Z2107,(R Z5850 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z6538 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z711,(R (R Z4228 u84 84) u106 106),Z7191,Z711⟩,⟨(R u76 Z1436 76),(R (R Z5243 u48 48) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6655,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z6832 u104 104),(R u65 Z118 65)⟩,⟨Z935,(R Z4540 u48 48),(R Z7357 u98 98),Z935⟩,⟨(R u36 Z1772 36),(R Z5415 u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2551 49),Z6202,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z366,Z3686,(R Z6964 u104 104),Z366⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4796 u86 86),(R Z7643 u98 98),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1933,Z5654,Z1933,Z1933⟩,⟨(R u127 Z2846 127),Z6428,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4006,Z7102,(R u76 Z606 76)⟩,⟨Z1335,Z5157,(R Z7754 u98 98),Z1335⟩,⟨Z2142,Z5907,Z2142,Z2142⟩,⟨Z3085,(R Z6558 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z730 15),(R Z4267 u86 86),Z7226,(R u15 Z730 15)⟩,⟨Z1493,(R (R Z5293 u84 84) u106 106),Z1493,Z1493⟩,⟨Z2343,Z6070,Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z6688,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3540,Z6853,(R u1 Z213 1)⟩,⟨Z979,Z4630,Z7392,Z979⟩,⟨(R u36 Z1820 36),(R Z5489 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2633 113),Z6242,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3741,(R (R Z6994 u98 98) u104 104),(R u1 Z420 1)⟩,⟨Z1264,Z4878,(R Z7669 u104 104),Z1264⟩,⟨Z2002,(R Z5739 u48 48),Z2002,Z2002⟩,⟨(R u118 Z2896 118),(R Z6467 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4130,(R Z7132 u98 98),(R u79 Z645 79)⟩,⟨Z1375,(R (R Z5193 u84 84) u86 86),Z7782,Z1375⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨Z3108,Z6592,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R Z7251 u98 98),(R u79 Z752 79)⟩,⟨Z1517,(R (R Z5323 u48 48) u86 86),Z1517,Z1517⟩,⟨(R u126 Z2388 126),Z6104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3262 127),(R Z6724 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u126 Z3291 126) 127),Z6732,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),Z4340,(R Z7258 u104 104),(R u15 Z760 15)⟩,⟨(R u126 Z1530 126),(R Z5331 u86 86),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6124,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z227 65),Z3557,(R Z6864 u104 104),(R u65 Z227 65)⟩,⟨Z990,Z4642,(R Z7427 u104 104),Z990⟩,⟨(R u36 Z1825 36),(R Z5504 u48 48),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2647,(R Z6254 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R Z7002 u104 104),(R u65 Z440 65)⟩,⟨Z1286,(R Z4894 u48 48),Z7677,Z1286⟩,⟨Z2022,Z5790,Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z6476,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4142,Z7147,(R u79 Z657 79)⟩,⟨Z1387,(R (R Z5199 u84 84) u86 86),(R Z7797 u104 104),Z1387⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3113,(R Z6604 u104 104),Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z6761,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4438,Z7287,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5361 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6147,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z282,Z3615,Z6904,Z282⟩,⟨(R Z1070 u86 86),(R Z4710 u48 48),Z7483,(R Z1070 u86 86)⟩,⟨Z1871,(R Z5559 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2718 49),Z6298,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3848,Z7028,(R u76 Z486 76)⟩,⟨Z1302,(R (R Z5081 u86 86) u106 106),Z7707,Z1302⟩,⟨Z2083,(R Z5824 u48 48),Z2083,Z2083⟩,⟨(R Z2988 u62 62),Z6516,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z695,(R Z4194 u84 84),Z7176,Z695⟩,⟨Z1412,(R Z5224 u84 84),Z7836,Z1412⟩,⟨Z2242,Z6012,Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R Z6636 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z6815,(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4506,(R Z7336 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5397 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6182,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3665,Z6929,(R u79 Z328 79)⟩,⟨(R u88 Z1158 88),(R Z4773 u84 84),(R Z7615 u104 104),(R u88 Z1158 88)⟩,⟨Z1918,Z5599,Z1918,Z1918⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6404,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u79 Z557 79),Z3883,(R Z7058 u98 98),(R u79 Z557 79)⟩,⟨Z1324,Z5118,(R (R Z7741 u98 98) u104 104),Z1324⟩,⟨Z2125,(R Z5858 u48 48),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R (R Z6543 u98 98) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z716,(R Z4244 u84 84),Z7198,Z716⟩,⟨Z1456,(R Z5256 u84 84),Z1456,Z1456⟩,⟨Z2321,Z6050,Z2321,Z2321⟩,⟨(R u126 Z3222 126),Z6663,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R Z6839 u98 98),(R u65 Z130 65)⟩,⟨Z961,(R Z4593 u106 106),Z7367,Z961⟩,⟨Z1783,(R Z5424 u106 106),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6210,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z380,Z3704,Z6979,Z380⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4817,(R Z7649 u98 98),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z1945 u54 54),(R Z5683 u48 48),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2855,Z6440,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z611 76),(R Z4024 u106 106),(R Z7111 u104 104),(R u76 Z611 76)⟩,⟨Z1340,Z5162,(R Z7760 u98 98),Z1340⟩,⟨Z2147,Z5935,Z2147,Z2147⟩,⟨Z3093,(R Z6568 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z741 15),(R Z4284 u86 86),Z7233,(R u15 Z741 15)⟩,⟨Z1499,(R (R Z5299 u48 48) u84 84),Z1499,Z1499⟩,⟨Z2353,Z6079,Z2353,Z2353⟩,⟨(R u127 Z3251 127),Z6700,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3295 127),Z6742,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4354 u48 48),Z7267,(R u79 Z786 79)⟩,⟨Z1538,(R Z5338 u86 86),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6130 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3572,Z6870,(R u65 Z238 65)⟩,⟨Z1025,(R (R Z4658 u48 48) u106 106),(R Z7434 u98 98),Z1025⟩,⟨(R u36 Z1829 36),(R Z5514 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2667 36),(R Z6266 u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,Z7010,(R u65 Z449 65)⟩,⟨Z1290,(R Z5061 u84 84),Z7682,Z1290⟩,⟨(R Z2028 u104 104),(R (R Z5798 u48 48) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),Z6484,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z669,Z4154,(R Z7157 u104 104),Z669⟩,⟨Z1392,(R (R Z5203 u84 84) u86 86),(R Z7802 u104 104),Z1392⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨Z3117,Z6614,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,Z6768,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4454 u48 48),Z7295,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1628 u24 24),(R Z5368 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3619,(R Z6910 u104 104),Z291⟩,⟨Z1075,(R Z4751 u84 84),Z7575,Z1075⟩,⟨Z1885,(R Z5567 u106 106),Z1885,Z1885⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6311 u98 98),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u76 Z499 76),Z3859,Z7041,(R u76 Z499 76)⟩,⟨Z1306,(R Z5085 u86 86),(R Z7717 u104 104),Z1306⟩,⟨Z2089,(R Z5832 u48 48),Z2089,Z2089⟩,⟨(R u126 Z2992 126),Z6522,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z703,(R Z4204 u84 84),(R Z7181 u104 104),Z703⟩,⟨(R u76 Z1423 76),(R Z5232 u84 84),Z7843,(R u76 Z1423 76)⟩,⟨(R u36 Z2256 36),Z6019,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3166 127),(R Z6642 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R Z6822 u104 104),Z88⟩,⟨(R Z915 u86 86),Z4524,(R Z7343 u98 98),(R Z915 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6190,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,(R Z6936 u98 98),(R u79 Z340 79)⟩,⟨(R u88 Z1165 88),(R Z4782 u84 84),Z7626,(R u88 Z1165 88)⟩,⟨Z1923,(R Z5621 u48 48),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6410 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3978,Z7071,(R u76 Z599 76)⟩,⟨Z1328,(R Z5131 u106 106),(R Z7745 u98 98),Z1328⟩,⟨(R Z2134 u106 106),(R Z5869 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6548 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z720,(R Z4255 u86 86),Z7216,Z720⟩,⟨Z1478,(R Z5265 u84 84),Z1478,Z1478⟩,⟨Z2329,Z6060,Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z6672,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3521,(R Z6843 u98 98),(R Z162 u12 12)⟩,⟨(R Z966 u84 84),(R Z4606 u48 48),(R Z7380 u104 104),(R Z966 u84 84)⟩,⟨Z1810,(R Z5439 u48 48),Z1810,Z1810⟩,⟨(R u49 Z2598 49),Z6218,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,(R Z6985 u104 104),(R u88 Z391 88)⟩,⟨Z1248,Z4824,Z7655,Z1248⟩,⟨(R u118 Z1960 118),(R Z5694 u48 48),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6452,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4036 u48 48),(R Z7121 u104 104),(R u76 Z615 76)⟩,⟨Z1355,(R Z5173 u106 106),(R Z7767 u98 98),Z1355⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z3097,Z6579,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z745 79),(R Z4294 u86 86),(R Z7238 u98 98),(R u79 Z745 79)⟩,⟨Z1503,(R Z5310 u84 84),Z1503,Z1503⟩,⟨(R (R Z2369 u48 48) u62 62),Z6087,(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨(R u127 Z3255 127),Z6713,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3299 127),Z6748,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4362,(R Z7277 u104 104),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1547 u86 86),(R (R Z5345 u86 86) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2492,Z6135,Z2492,Z2492⟩⟩,⟨⟨Z261,Z3585,Z6882,Z261⟩,⟨Z1037,(R Z4678 u48 48),(R Z7444 u98 98),Z1037⟩,⟨(R u36 Z1833 36),(R Z5525 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2694 u100 100),Z6272,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z459,Z3827,Z7015,Z459⟩,⟨Z1294,(R Z5071 u84 84),(R (R Z7690 u98 98) u104 104),Z1294⟩,⟨Z2034,(R Z5807 u48 48),Z2034,Z2034⟩,⟨(R u113 Z2955 113),(R Z6496 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z683,Z4168,Z7162,Z683⟩,⟨Z1396,(R Z5208 u84 84),(R Z7820 u104 104),Z1396⟩,⟨Z2229,(R Z6002 u104 104),Z2229,Z2229⟩,⟨Z3121,Z6626,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,Z6778,(R u1 Z41 1)⟩,⟨Z877,Z4470,Z7304,Z877⟩,⟨(R u88 Z1643 88),(R (R Z5383 u86 86) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2528 113),Z6160,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3637,Z6916,(R Z297 u86 86)⟩,⟨Z1093,Z4757,Z7585,Z1093⟩,⟨Z1897,(R Z5573 u48 48),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6323 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3863,(R Z7046 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1316,(R Z5095 u106 106),Z7726,Z1316⟩,⟨Z2096,(R Z5845 u106 106),Z2096,Z2096⟩,⟨(R u126 Z3009 126),(R Z6534 u98 98),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z707,(R Z4218 u84 84),Z7185,Z707⟩,⟨(R u76 Z1430 76),(R Z5238 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z6028,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z6651 u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z6828,(R u65 Z115 65)⟩,⟨Z925,Z4534,(R Z7353 u98 98),Z925⟩,⟨Z1765,(R Z5410 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R Z6196 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3682,Z6943,(R u79 Z346 79)⟩,⟨(R u88 Z1217 88),(R Z4788 u86 86),Z7638,(R u88 Z1217 88)⟩,⟨Z1928,(R Z5639 u48 48),Z1928,Z1928⟩,⟨(R u127 Z2837 127),Z6420,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3990,(R Z7097 u98 98),(R u76 Z603 76)⟩,⟨Z1332,(R Z5141 u106 106),(R (R Z7750 u98 98) u104 104),Z1332⟩,⟨Z2139,Z5887,Z2139,Z2139⟩,⟨Z3071,(R Z6554 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z726 15),(R Z4262 u86 86),Z7222,(R u15 Z726 15)⟩,⟨Z1482,(R Z5283 u84 84),Z1482,Z1482⟩,⟨Z2340,Z6066,Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z6680,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z194,Z3536,(R Z6849 u104 104),Z194⟩,⟨Z973,Z4616,Z7388,Z973⟩,⟨(R Z1815 u100 100),(R Z5474 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z6230,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z406,Z3735,Z6989,Z406⟩,⟨Z1260,(R Z4872 u48 48),Z7662,Z1260⟩,⟨Z1978,(R (R Z5734 u48 48) u106 106),Z1978,Z1978⟩,⟨(R u118 Z2886 118),Z6460,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4122 u84 84),(R Z7129 u98 98),(R u15 Z621 15)⟩,⟨Z1369,(R Z5183 u48 48),(R Z7777 u104 104),Z1369⟩,⟨Z2155,Z5964,Z2155,Z2155⟩,⟨Z3105,Z6588,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z749 79),(R Z4306 u86 86),Z7247,(R u79 Z749 79)⟩,⟨Z1511,(R Z5316 u86 86),Z1511,Z1511⟩,⟨Z2378,Z6098,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6719,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R Z6754 u98 98),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4404,Z7282,(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,(R Z6142 u104 104),Z2503,Z2503⟩⟩,⟨⟨Z270,Z3595,Z6896,Z270⟩,⟨Z1046,(R Z4694 u48 48),Z7465,Z1046⟩,⟨(R u36 Z1837 36),Z5540,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6282,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z482 u12 12),Z3831,(R Z7019 u104 104),(R Z482 u12 12)⟩,⟨Z1298,(R Z5076 u86 86),(R Z7698 u104 104),Z1298⟩,⟨(R u36 Z2042 36),(R Z5817 u106 106),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2965,(R Z6507 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z690,Z4180,Z7169,Z690⟩,⟨Z1403,(R (R Z5215 u84 84) u106 106),(R Z7827 u104 104),Z1403⟩,⟨Z2237,Z6007,Z2237,Z2237⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6631 u104 104),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,Z6790,(R u1 Z45 1)⟩,⟨Z886,(R Z4488 u106 106),(R Z7325 u104 104),Z886⟩,⟨(R u88 Z1650 88),(R Z5387 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2532 113),Z6170,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3652,Z6921,(R u15 Z308 15)⟩,⟨Z1141,Z4766,(R Z7596 u98 98),Z1141⟩,⟨Z1905,(R Z5581 u48 48),Z1905,Z1905⟩,⟨(R u118 Z2782 118),Z6338,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3875,Z7050,(R u79 Z550 79)⟩,⟨Z1320,Z5106,(R Z7735 u98 98),Z1320⟩,⟨Z2108,(R Z5853 u48 48),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6539 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z712,(R Z4232 u84 84),(R Z7192 u98 98),Z712⟩,⟨(R u76 Z1439 76),(R Z5244 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2300,Z6034,Z2300,Z2300⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6656,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z6834,(R u65 Z126 65)⟩,⟨Z940,Z4544,(R Z7358 u98 98),Z940⟩,⟨(R u36 Z1773 36),Z5418,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6204,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3688,(R Z6972 u98 98),(R Z374 u24 24)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4797 u86 86),(R Z7644 u98 98),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1935,(R Z5656 u106 106),Z1935,Z1935⟩,⟨(R u127 Z2847 127),Z6430,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4008,Z7104,(R u76 Z607 76)⟩,⟨Z1336,(R Z5158 u106 106),(R Z7755 u98 98),Z1336⟩,⟨Z2143,Z5911,Z2143,Z2143⟩,⟨Z3086,(R Z6559 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),(R Z4270 u86 86),Z7227,(R u15 Z732 15)⟩,⟨Z1494,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1494,Z1494⟩,⟨Z2344,(R Z6074 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z6691,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z218,Z3542,Z6855,Z218⟩,⟨Z980,Z4632,Z7396,Z980⟩,⟨(R u36 Z1821 36),(R (R Z5490 u48 48) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2634 113),Z6244,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3743,(R Z6995 u98 98),(R u1 Z423 1)⟩,⟨Z1268,(R Z4879 u48 48),(R Z7670 u104 104),Z1268⟩,⟨Z2003,(R Z5747 u48 48),Z2003,Z2003⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6468 u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4132,(R Z7133 u98 98),(R u79 Z646 79)⟩,⟨Z1376,(R (R Z5194 u84 84) u86 86),Z7784,Z1376⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3109,Z6599,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z753 79),Z4322,(R Z7252 u98 98),(R u79 Z753 79)⟩,⟨(R Z1522 u62 62),(R Z5325 u86 86),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨Z2389,Z6106,Z2389,Z2389⟩,⟨(R u127 Z3263 127),Z6726,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u126 Z3292 126) 127),Z6737,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4343 u106 106),Z7260,(R u15 Z761 15)⟩,⟨Z1532,(R (R Z5333 u86 86) u106 106),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6126,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3559,(R Z6865 u104 104),(R u65 Z232 65)⟩,⟨(R Z995 u24 24),Z4644,Z7429,(R Z995 u24 24)⟩,⟨(R u36 Z1826 36),Z5509,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2664 36),(R Z6255 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z7004,(R u65 Z441 65)⟩,⟨Z1287,(R Z4898 u48 48),Z7678,Z1287⟩,⟨(R Z2024 u104 104),(R Z5792 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6478,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z658 79),Z4144,(R Z7152 u104 104),(R u79 Z658 79)⟩,⟨Z1388,(R (R Z5200 u84 84) u86 86),(R Z7798 u104 104),Z1388⟩,⟨Z2214,(R Z5990 u98 98),Z2214,Z2214⟩,⟨Z3114,Z6608,Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3335,Z6763,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4440,Z7289,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5364 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2512 49),Z6148,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨Z284,Z3616,Z6905,Z284⟩,⟨(R Z1071 u86 86),(R Z4712 u48 48),Z7567,(R Z1071 u86 86)⟩,⟨Z1873,(R Z5562 u48 48),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6306,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3849,Z7037,(R u76 Z488 76)⟩,⟨Z1303,(R Z5082 u86 86),(R Z7713 u104 104),Z1303⟩,⟨Z2084,Z5825,Z2084,Z2084⟩,⟨Z2989,Z6518,Z2989,Z2989⟩⟩,⟨⟨Z696,(R Z4198 u84 84),Z7177,Z696⟩,⟨(R Z1418 u12 12),(R (R Z5228 u84 84) u106 106),Z7837,(R Z1418 u12 12)⟩,⟨(R u36 Z2244 36),Z6015,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3163 127),(R Z6638 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,Z6818,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4518,Z7338,(R (R Z912 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5398 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6184,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,Z6931,(R u79 Z331 79)⟩,⟨(R u88 Z1159 88),(R Z4775 u84 84),(R Z7617 u104 104),(R u88 Z1159 88)⟩,⟨Z1919,(R Z5601 u106 106),Z1919,Z1919⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6406,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u76 Z593 76),Z3884,Z7062,(R u76 Z593 76)⟩,⟨Z1325,(R Z5120 u106 106),(R Z7742 u98 98),Z1325⟩,⟨(R Z2130 u106 106),Z5860,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z717,(R Z4246 u84 84),Z7199,Z717⟩,⟨Z1464,(R Z5259 u84 84),Z1464,Z1464⟩,⟨Z2326,Z6054,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6664,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3512,(R Z6840 u98 98),Z139⟩,⟨Z962,(R Z4596 u106 106),Z7372,Z962⟩,⟨Z1791,(R Z5427 u48 48),Z1791,Z1791⟩,⟨(R u113 Z2576 113),Z6212,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3706,Z6981,(R u88 Z382 88)⟩,⟨Z1235,(R Z4819 u106 106),(R Z7651 u98 98),Z1235⟩,⟨(R Z1950 u54 54),(R Z5688 u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2859,Z6446,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z612 76),Z4030,Z7112,(R u76 Z612 76)⟩,⟨Z1341,Z5163,(R Z7762 u98 98),Z1341⟩,⟨Z2148,Z5939,Z2148,Z2148⟩,⟨Z3094,Z6572,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4286 u86 86) u106 106),Z7234,(R u79 Z742 79)⟩,⟨Z1500,(R (R Z5303 u48 48) u84 84),Z1500,Z1500⟩,⟨Z2355,Z6080,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z6706,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3296 127),Z6744,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4356 u48 48),(R Z7273 u104 104),(R u79 Z787 79)⟩,⟨(R u126 Z1539 126),(R Z5340 u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6131 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3575,Z6873,(R u65 Z239 65)⟩,⟨Z1027,(R (R Z4660 u48 48) u106 106),(R Z7437 u104 104),Z1027⟩,⟨(R u36 Z1830 36),Z5515,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2669,(R Z6267 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z450 65),Z3794,Z7011,(R u65 Z450 65)⟩,⟨Z1291,(R Z5064 u84 84),Z7686,Z1291⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6490,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z671,Z4156,Z7158,Z671⟩,⟨Z1393,(R (R (R Z5204 u48 48) u84 84) u86 86),Z7804,Z1393⟩,⟨Z2223,Z5995,Z2223,Z2223⟩,⟨Z3118,Z6616,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R Z6772 u104 104),(R u1 Z37 1)⟩,⟨Z864,(R Z4456 u48 48),Z7296,Z864⟩,⟨Z1629,(R (R Z5369 u48 48) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6156,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z6911,(R Z294 u86 86)⟩,⟨Z1081,(R Z4752 u86 86),Z7577,Z1081⟩,⟨Z1893,(R (R Z5568 u48 48) u106 106),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6312 u98 98),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z510 u106 106),Z3860,Z7042,(R Z510 u106 106)⟩,⟨Z1307,(R Z5086 u86 86),Z7722,Z1307⟩,⟨Z2090,(R Z5833 u48 48),Z2090,Z2090⟩,⟨(R u126 Z2998 126),Z6524,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z704,(R Z4206 u84 84),Z7182,Z704⟩,⟨Z1424,(R Z5233 u84 84),Z7845,Z1424⟩,⟨(R (R Z2265 u12 12) u48 48),Z6020,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6643 u104 104),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z6823,(R u1 Z91 1)⟩,⟨Z917,(R Z4528 u106 106),(R Z7346 u104 104),Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5404 u48 48) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6192,Z2541,Z2541⟩⟩,⟨⟨(R u79 Z341 79),Z3675,(R Z6939 u104 104),(R u79 Z341 79)⟩,⟨Z1171,(R Z4785 u86 86),Z7631,Z1171⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R Z6411 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z600 76),Z3980,Z7079,(R u76 Z600 76)⟩,⟨Z1329,(R Z5134 u48 48),(R Z7747 u98 98),Z1329⟩,⟨Z2135,Z5875,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z6550 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z721,(R Z4256 u86 86),(R Z7217 u98 98),Z721⟩,⟨Z1479,(R Z5266 u84 84),Z1479,Z1479⟩,⟨Z2330,(R Z6062 u98 98),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6674,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3527,(R Z6844 u98 98),(R u76 Z172 76)⟩,⟨(R Z967 u84 84),(R Z4608 u48 48),Z7383,(R Z967 u84 84)⟩,⟨(R Z1812 u100 100),(R Z5447 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),Z6220,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3722,Z6986,(R u88 Z393 88)⟩,⟨Z1256,(R Z4831 u106 106),Z7657,Z1256⟩,⟨(R u118 Z1970 118),(R Z5721 u48 48),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6454 u98 98),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z616 76),Z4040,Z7123,(R u76 Z616 76)⟩,⟨Z1356,(R (R Z5174 u48 48) u106 106),Z7770,Z1356⟩,⟨Z2152,Z5958,Z2152,Z2152⟩,⟨Z3099,Z6580,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z746 79),(R Z4296 u86 86),(R Z7241 u104 104),(R u79 Z746 79)⟩,⟨Z1505,(R Z5313 u86 86),Z1505,Z1505⟩,⟨(R Z2370 u48 48),Z6090,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3256 127),Z6714,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3300 127),Z6749,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4370,Z7278,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1553,(R Z5346 u86 86),Z1553,Z1553⟩,⟨Z2493,Z6136,Z2493,Z2493⟩⟩,⟨⟨Z262,Z3589,Z6884,Z262⟩,⟨Z1038,(R Z4680 u48 48),(R (R Z7446 u98 98) u104 104),Z1038⟩,⟨(R u36 Z1834 36),Z5530,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2695 u84 84),Z6274,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z478,Z3828,(R Z7016 u104 104),Z478⟩,⟨Z1295,(R Z5073 u86 86),(R Z7692 u98 98),Z1295⟩,⟨(R u36 Z2036 36),(R Z5811 u48 48),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2956 113),Z6500,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z685,Z4172,Z7163,Z685⟩,⟨Z1398,(R Z5209 u84 84),(R Z7823 u104 104),Z1398⟩,⟨Z2230,(R Z6003 u104 104),Z2230,Z2230⟩,⟨Z3122,Z6627,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z6782,(R u1 Z42 1)⟩,⟨Z881,Z4478,Z7306,Z881⟩,⟨(R u88 Z1646 88),(R Z5384 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3639,Z6917,(R Z298 u86 86)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4759,Z7587,(R (R Z1100 u24 24) u54 54)⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨(R u113 Z2744 113),(R Z6324 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3864,Z7047,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1317,Z5102,Z7731,Z1317⟩,⟨Z2104,(R (R Z5847 u48 48) u106 106),Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6535 u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z708,(R Z4224 u84 84),Z7187,Z708⟩,⟨(R u76 Z1432 76),(R Z5239 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2287 76),Z6030,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3213 126),(R Z6652 u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z6829 u98 98),(R u65 Z116 65)⟩,⟨Z926,Z4536,(R (R Z7355 u98 98) u104 104),Z926⟩,⟨(R u36 Z1770 36),(R (R Z5412 u48 48) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2549 49),Z6198,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z349,Z3683,Z6945,Z349⟩,⟨(R u88 Z1218 88),(R (R Z4792 u86 86) u106 106),Z7640,(R u88 Z1218 88)⟩,⟨Z1929,(R Z5643 u48 48),Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z6422 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z604 76),Z3998,Z7098,(R u76 Z604 76)⟩,⟨Z1333,(R Z5144 u48 48),(R (R Z7751 u98 98) u104 104),Z1333⟩,⟨Z2140,Z5895,Z2140,Z2140⟩,⟨Z3075,(R Z6555 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z727 15),(R Z4263 u86 86),Z7223,(R u15 Z727 15)⟩,⟨Z1490,(R (R Z5288 u48 48) u84 84),Z1490,Z1490⟩,⟨Z2341,Z6067,Z2341,Z2341⟩,⟨(R u63 Z3241 63),Z6686,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3538,Z6850,(R u1 Z200 1)⟩,⟨Z974,(R Z4624 u106 106),Z7389,Z974⟩,⟨Z1817,(R Z5477 u48 48),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6232,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,(R Z6992 u98 98),(R u1 Z414 1)⟩,⟨Z1261,Z4874,(R Z7667 u104 104),Z1261⟩,⟨Z1983,(R Z5736 u106 106),Z1983,Z1983⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6464,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4126 u86 86),(R (R Z7130 u98 98) u104 104),(R u15 Z622 15)⟩,⟨Z1370,(R Z5187 u48 48),(R Z7779 u104 104),Z1370⟩,⟨Z2156,Z5966,Z2156,Z2156⟩,⟨Z3106,Z6590,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z750 79),(R Z4308 u86 86),(R Z7248 u98 98),(R u79 Z750 79)⟩,⟨Z1512,(R Z5318 u86 86),Z1512,Z1512⟩,⟨(R u126 Z2382 126),Z6099,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3260 127),Z6720,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,Z6755,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4406 u48 48),Z7283,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5354 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6143 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z272,Z3602,Z6900,Z272⟩,⟨Z1048,(R Z4696 u48 48),(R Z7471 u104 104),Z1048⟩,⟨(R u36 Z1838 36),(R Z5552 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6284,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z483 u12 12),Z3832,(R Z7021 u104 104),(R Z483 u12 12)⟩,⟨Z1299,(R Z5077 u86 86),Z7700,Z1299⟩,⟨(R u36 Z2043 36),(R (R Z5819 u48 48) u106 106),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2981,(R Z6508 u104 104),Z2981,Z2981⟩⟩,⟨⟨Z691,Z4184,Z7171,Z691⟩,⟨Z1405,(R Z5220 u84 84),(R Z7831 u104 104),Z1405⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6632 u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,Z6807,(R u65 Z62 65)⟩,⟨Z887,Z4494,Z7331,Z887⟩,⟨Z1655,(R Z5388 u86 86),Z1655,Z1655⟩,⟨(R u113 Z2533 113),Z6172,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R Z6922 u98 98),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R (R Z4768 u84 84) u86 86),Z7604,(R Z1153 u24 24)⟩,⟨Z1906,(R Z5582 u48 48),Z1906,Z1906⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6339,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R u79 Z551 79),Z3880,Z7052,(R u79 Z551 79)⟩,⟨Z1321,(R Z5108 u106 106),(R Z7736 u98 98),Z1321⟩,⟨Z2109,Z5854,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6540 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z713,(R Z4234 u84 84),(R Z7195 u104 104),Z713⟩,⟨(R Z1442 u84 84),(R Z5245 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2303,Z6038,Z2303,Z2303⟩,⟨(R u126 Z3219 126),Z6659,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z6835,(R u65 Z127 65)⟩,⟨Z941,Z4546,(R Z7359 u98 98),Z941⟩,⟨(R u36 Z1774 36),Z5419,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2569 113),(R Z6206 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3697,Z6974,(R Z377 u24 24)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4799,(R (R Z7645 u98 98) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1937,(R Z5659 u48 48),Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z6434,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4014,Z7106,(R u76 Z608 76)⟩,⟨Z1337,Z5159,(R Z7756 u98 98),Z1337⟩,⟨Z2144,(R Z5915 u98 98),Z2144,Z2144⟩,⟨Z3087,(R Z6560 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z734 15),(R Z4278 u86 86),(R Z7228 u98 98),(R u15 Z734 15)⟩,⟨Z1495,(R (R Z5295 u84 84) u106 106),Z1495,Z1495⟩,⟨Z2345,(R Z6075 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z6692,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3543,(R Z6856 u104 104),(R u65 Z221 65)⟩,⟨Z984,(R Z4634 u48 48),Z7411,Z984⟩,⟨(R u36 Z1822 36),(R Z5491 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2635 113),Z6246,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3745,(R Z6996 u98 98),(R u1 Z426 1)⟩,⟨Z1282,(R (R Z4885 u48 48) u106 106),(R Z7672 u104 104),Z1282⟩,⟨Z2015,(R Z5748 u48 48),Z2015,Z2015⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6470,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4134,(R Z7134 u98 98),(R u79 Z647 79)⟩,⟨Z1377,(R (R Z5195 u84 84) u86 86),Z7787,Z1377⟩,⟨Z2191,Z5984,Z2191,Z2191⟩,⟨Z3110,Z6600,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z754 79),Z4326,(R Z7253 u98 98),(R u79 Z754 79)⟩,⟨(R Z1525 u62 62),(R Z5327 u86 86),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u126 Z2390 126),Z6110,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3269 63),Z6727,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u126 Z3293 126) 127),(R Z6738 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4344 u106 106),Z7262,(R u15 Z766 15)⟩,⟨(R u126 Z1533 126),(R Z5334 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6127,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3560,(R Z6866 u104 104),(R u65 Z233 65)⟩,⟨(R Z996 u24 24),(R Z4652 u106 106),Z7431,(R Z996 u24 24)⟩,⟨(R u36 Z1827 36),Z5510,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2665,(R Z6256 u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z446 65),Z3771,Z7008,(R u65 Z446 65)⟩,⟨Z1288,(R (R Z5057 u84 84) u86 86),Z7679,Z1288⟩,⟨(R Z2025 u104 104),(R Z5796 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),Z6482,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4146,(R Z7154 u104 104),(R u79 Z659 79)⟩,⟨Z1389,(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z7799 u104 104),Z1389⟩,⟨Z2217,(R Z5991 u98 98),Z2217,Z2217⟩,⟨Z3115,Z6610,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z6764,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4442 u106 106),Z7291,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,(R (R Z5366 u86 86) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6150,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z286,Z3617,Z6906,Z286⟩,⟨(R Z1072 u86 86),(R Z4716 u48 48),(R Z7571 u104 104),(R Z1072 u86 86)⟩,⟨Z1879,Z5564,Z1879,Z1879⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6308,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u76 Z496 76),Z3854,Z7038,(R u76 Z496 76)⟩,⟨Z1304,(R Z5083 u86 86),(R Z7714 u104 104),Z1304⟩,⟨Z2086,(R Z5828 u48 48),Z2086,Z2086⟩,⟨(R Z2990 u62 62),Z6519,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z697,(R Z4200 u84 84),(R Z7178 u98 98),Z697⟩,⟨(R Z1420 u12 12),(R Z5229 u84 84),Z7839,(R Z1420 u12 12)⟩,⟨Z2245,Z6016,Z2245,Z2245⟩,⟨(R u127 Z3164 127),(R Z6639 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R Z6819 u98 98),(R u65 Z69 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4520,Z7339,(R (R Z913 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6186,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3668,Z6934,(R u79 Z334 79)⟩,⟨(R u88 Z1161 88),(R (R Z4777 u84 84) u106 106),Z7618,(R u88 Z1161 88)⟩,⟨Z1920,(R Z5604 u48 48),Z1920,Z1920⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6407,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u76 Z594 76),Z3885,Z7065,(R u76 Z594 76)⟩,⟨Z1326,Z5127,(R Z7743 u98 98),Z1326⟩,⟨(R Z2131 u106 106),(R Z5863 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6546 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z718,(R Z4248 u84 84),Z7201,Z718⟩,⟨Z1470,(R (R Z5261 u84 84) u106 106),Z1470,Z1470⟩,⟨Z2327,Z6058,Z2327,Z2327⟩,⟨(R u126 Z3226 126),Z6670,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨Z141,Z3515,(R (R Z6841 u98 98) u104 104),Z141⟩,⟨(R Z964 u84 84),Z4600,(R Z7378 u104 104),(R Z964 u84 84)⟩,⟨Z1808,Z5429,Z1808,Z1808⟩,⟨Z2594,Z6214,Z2594,Z2594⟩⟩,⟨⟨(R u88 Z385 88),Z3708,(R Z6982 u98 98),(R u88 Z385 88)⟩,⟨Z1236,Z4820,(R Z7653 u104 104),Z1236⟩,⟨(R u118 Z1958 118),(R (R Z5689 u48 48) u106 106),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2880 u54 54),Z6448,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z613 76),Z4032,Z7115,(R u76 Z613 76)⟩,⟨Z1343,(R Z5168 u48 48),(R Z7763 u98 98),Z1343⟩,⟨Z2149,Z5943,Z2149,Z2149⟩,⟨Z3095,(R Z6575 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4288 u86 86) u106 106),Z7235,(R u79 Z743 79)⟩,⟨Z1501,(R (R Z5307 u48 48) u84 84),Z1501,Z1501⟩,⟨Z2357,Z6082,Z2357,Z2357⟩,⟨(R u127 Z3253 127),Z6707,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3297 127),Z6745,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4358,(R Z7274 u104 104),(R u79 Z788 79)⟩,⟨(R u126 Z1542 126),(R Z5341 u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z244,Z3578,Z6875,Z244⟩,⟨Z1031,(R Z4664 u106 106),Z7439,Z1031⟩,⟨(R u36 Z1831 36),(R Z5517 u48 48),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2678,(R Z6268 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z452 65),Z3823,Z7012,(R u65 Z452 65)⟩,⟨Z1292,(R (R Z5069 u48 48) u84 84),(R Z7688 u98 98),Z1292⟩,⟨(R u36 Z2031 36),(R Z5803 u48 48),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2952 113),Z6492,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z677,Z4160,Z7159,Z677⟩,⟨Z1394,(R (R Z5205 u84 84) u86 86),Z7808,Z1394⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨Z3119,Z6619,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z6774,(R u1 Z38 1)⟩,⟨Z875,Z4462,Z7302,Z875⟩,⟨(R Z1630 u24 24),(R Z5371 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z6158,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z295,Z3632,Z6912,Z295⟩,⟨Z1082,Z4754,(R Z7581 u104 104),Z1082⟩,⟨Z1894,(R Z5569 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6316,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z512,Z3861,(R Z7043 u98 98),Z512⟩,⟨Z1308,Z5088,Z7723,Z1308⟩,⟨Z2093,(R (R Z5839 u48 48) u106 106),Z2093,Z2093⟩,⟨(R u126 Z3002 126),Z6530,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z705,(R Z4210 u84 84),Z7183,Z705⟩,⟨(R u76 Z1426 76),(R Z5235 u84 84),Z7850,(R u76 Z1426 76)⟩,⟨Z2274,Z6026,Z2274,Z2274⟩,⟨(R u126 Z3210 126),(R Z6644 u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z6824,(R u1 Z92 1)⟩,⟨Z922,Z4530,Z7348,Z922⟩,⟨(R u36 Z1723 36),(R Z5406 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2543 49),(R Z6194 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3677,Z6940,(R u79 Z343 79)⟩,⟨Z1181,(R Z4786 u86 86),(R Z7633 u98 98),Z1181⟩,⟨Z1925,(R (R Z5634 u48 48) u106 106),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z6412 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z3982 u84 84),Z7095,(R u76 Z601 76)⟩,⟨Z1330,Z5136,(R (R Z7748 u98 98) u104 104),Z1330⟩,⟨Z2137,Z5879,Z2137,Z2137⟩,⟨(R u127 Z3063 127),(R Z6551 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z722,(R Z4258 u86 86),Z7218,Z722⟩,⟨Z1480,(R (R Z5281 u48 48) u84 84),Z1480,Z1480⟩,⟨Z2338,(R Z6063 u98 98),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z6678,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3528,(R Z6845 u98 98),(R u76 Z178 76)⟩,⟨Z969,Z4610,Z7385,Z969⟩,⟨(R Z1813 u100 100),(R Z5457 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),Z6222,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3726,Z6987,(R u88 Z396 88)⟩,⟨Z1257,Z4838,Z7659,Z1257⟩,⟨(R (R Z1972 u98 98) u104 104),Z5723,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2884 u24 24),(R Z6455 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z617 76),Z4042,Z7125,(R u76 Z617 76)⟩,⟨Z1364,(R Z5176 u106 106),Z7771,Z1364⟩,⟨Z2153,Z5960,Z2153,Z2153⟩,⟨Z3100,Z6583,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4298 u48 48) u86 86),Z7243,(R u79 Z747 79)⟩,⟨Z1506,(R Z5314 u86 86),Z1506,Z1506⟩,⟨Z2376,Z6091,Z2376,Z2376⟩,⟨(R u127 Z3257 127),Z6715,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6752,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4374,Z7279,(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5348 u48 48) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),Z6138,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨Z263,Z3591,Z6885,Z263⟩,⟨Z1044,Z4684,(R Z7448 u98 98),Z1044⟩,⟨(R u36 Z1835 36),(R Z5535 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6276,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z480 u12 12),Z3829,(R Z7017 u104 104),(R Z480 u12 12)⟩,⟨Z1296,(R Z5074 u86 86),(R Z7694 u98 98),Z1296⟩,⟨(R u36 Z2037 36),(R Z5812 u48 48),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2958 113),Z6504,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z688,(R Z4174 u48 48),Z7166,Z688⟩,⟨Z1399,(R Z5210 u84 84),(R Z7824 u104 104),Z1399⟩,⟨Z2235,(R Z6004 u104 104),Z2235,Z2235⟩,⟨Z3123,Z6628,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R Z6783 u98 98),(R u1 Z43 1)⟩,⟨Z882,Z4480,Z7320,Z882⟩,⟨(R u88 Z1647 88),(R Z5385 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2530 113),Z6167,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3641,Z6919,(R Z299 u86 86)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4760,(R (R Z7590 u98 98) u104 104),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1900,(R Z5577 u48 48),Z1900,Z1900⟩,⟨(R u113 Z2745 113),Z6330,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3866,Z7048,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1318,Z5103,(R Z7733 u98 98),Z1318⟩,⟨Z2105,(R (R Z5848 u48 48) u106 106),Z2105,Z2105⟩,⟨Z3018,(R Z6536 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z710,(R (R Z4226 u84 84) u106 106),Z7190,Z710⟩,⟨Z1433,(R (R Z5240 u84 84) u106 106),Z1433,Z1433⟩,⟨(R (R Z2289 u100 100) u106 106),Z6031,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6654,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z6830,(R u65 Z117 65)⟩,⟨Z934,(R Z4538 u48 48),(R Z7356 u98 98),Z934⟩,⟨(R u36 Z1771 36),(R (R Z5413 u48 48) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2550 49),Z6200,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z353,Z3684,Z6959,Z353⟩,⟨(R u88 Z1228 88),(R (R Z4795 u48 48) u86 86),Z7642,(R u88 Z1228 88)⟩,⟨Z1931,(R Z5648 u48 48),Z1931,Z1931⟩,⟨(R u127 Z2841 127),(R Z6424 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4002,(R Z7100 u104 104),(R u76 Z605 76)⟩,⟨Z1334,Z5146,(R (R Z7753 u98 98) u104 104),Z1334⟩,⟨Z2141,Z5903,Z2141,Z2141⟩,⟨Z3084,(R Z6556 u98 98),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z728 15),(R Z4266 u86 86),Z7224,(R u15 Z728 15)⟩,⟨Z1492,(R (R Z5292 u84 84) u106 106),Z1492,Z1492⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R u63 Z3242 63),Z6687,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3539,Z6851,(R u1 Z201 1)⟩,⟨Z978,Z4628,Z7391,Z978⟩,⟨(R u36 Z1819 36),(R Z5488 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2632 113),Z6234,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z6993 u98 98),(R u1 Z415 1)⟩,⟨Z1262,Z4877,(R Z7668 u104 104),Z1262⟩,⟨Z2001,Z5738,Z2001,Z2001⟩,⟨(R u88 Z2892 88),(R Z6466 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4128 u86 86),(R Z7131 u98 98),(R u15 Z634 15)⟩,⟨Z1371,Z5190,(R Z7781 u104 104),Z1371⟩,⟨Z2157,Z5968,Z2157,Z2157⟩,⟨Z3107,Z6591,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z751 79),Z4314,(R (R Z7250 u98 98) u104 104),(R u79 Z751 79)⟩,⟨Z1514,(R (R Z5320 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u126 Z2384 126),Z6102,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3261 127),(R Z6721 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R Z6757 u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4408 u48 48),Z7284,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5356 u86 86) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2505 u104 104),(R Z6144 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z275,Z3613,Z6901,Z275⟩,⟨Z1063,Z4700,Z7474,Z1063⟩,⟨(R u36 Z1840 36),(R Z5555 u48 48),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2700,Z6290,Z2700,Z2700⟩⟩,⟨⟨Z484,Z3842,Z7022,Z484⟩,⟨Z1300,(R Z5079 u86 86),Z7702,Z1300⟩,⟨Z2046,(R Z5821 u106 106),Z2046,Z2046⟩,⟨(R Z2986 u62 62),Z6512,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z692,(R (R Z4190 u84 84) u86 86),Z7173,Z692⟩,⟨Z1407,(R Z5222 u84 84),Z7833,Z1407⟩,⟨Z2240,Z6010,Z2240,Z2240⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6634 u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R Z6808 u98 98),(R u65 Z63 65)⟩,⟨Z888,(R Z4498 u48 48),(R Z7333 u98 98),Z888⟩,⟨Z1659,(R (R Z5390 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6174,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3656,(R Z6925 u104 104),(R u15 Z314 15)⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),Z7607,(R Z1154 u24 24)⟩,⟨Z1911,Z5584,Z1911,Z1911⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6346,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R u79 Z555 79),Z3881,Z7053,(R u79 Z555 79)⟩,⟨Z1322,Z5113,(R Z7738 u98 98),Z1322⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R (R Z6541 u98 98) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z714,(R (R Z4238 u48 48) u84 84),Z7196,Z714⟩,⟨Z1447,(R Z5247 u84 84),Z1447,Z1447⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6660,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z6836,(R u65 Z128 65)⟩,⟨Z943,Z4590,(R Z7361 u98 98),Z943⟩,⟨(R u36 Z1775 36),Z5420,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u113 Z2571 113),(R Z6207 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3701,(R Z6975 u104 104),(R Z378 u24 24)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4806 u106 106),(R Z7646 u98 98),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1939,Z5661,Z1939,Z1939⟩,⟨(R u127 Z2850 127),Z6436,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4016,Z7107,(R u76 Z609 76)⟩,⟨Z1338,Z5160,(R Z7758 u98 98),Z1338⟩,⟨Z2145,Z5922,Z2145,Z2145⟩,⟨Z3091,(R Z6566 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z735 15),(R Z4280 u86 86),Z7229,(R u15 Z735 15)⟩,⟨Z1496,(R (R Z5296 u84 84) u106 106),Z1496,Z1496⟩,⟨Z2347,(R Z6076 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z6698,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3553,Z6860,(R u65 Z225 65)⟩,⟨Z985,(R Z4636 u48 48),Z7412,Z985⟩,⟨(R u36 Z1823 36),(R Z5492 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2636 113),Z6248,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R Z6997 u98 98),(R u65 Z434 65)⟩,⟨Z1283,Z4889,Z7673,Z1283⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨Z2912,Z6472,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z4138,(R Z7136 u98 98),(R u79 Z648 79)⟩,⟨Z1381,(R (R Z5196 u84 84) u86 86),Z7788,Z1381⟩,⟨Z2192,Z5986,Z2192,Z2192⟩,⟨Z3111,(R Z6602 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z755 79),Z4334,(R Z7254 u98 98),(R u79 Z755 79)⟩,⟨Z1527,(R Z5328 u86 86),Z1527,Z1527⟩,⟨(R u126 Z2394 126),Z6118,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 Z3271 63),Z6728,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36594 ok36594)
