import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 1062964968028889170) (lf 57349)) (node (lf 417827) (lf 1135024764781297750) (lf 828752497564123172) (lf 417827)) (node (lf 7315497035) (lf 102258474123310) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 81370235961352) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 85766403489808) (lf 945853783786012680) (lf 5033517067)) (node (lf 1466419) (lf 7516618768) (lf 7453367404769078444074) (lf 1466419)) (node (lf 6241853523) (lf 123151745286196) (lf 6241853523) (lf 6241853523)) (node (lf 16712130743) (lf 1044912086343999500) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 1116982328255512604) (lf 6936777489418304241676) (lf 702645114753925252)) (node (lf 35737953542169) (lf 9297861658262689251352) (lf 891816086486958140) (lf 35737953542169)) (node (lf 104575551798932480008470554) (lf 102262098100282) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 1062954526426628132) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 927843788759089210) (lf 8560090972305744085012) (lf 33537050976269)) (node (lf 1630403) (lf 1134990677303492632) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 119860190117978) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1062972119954849848) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3162467) (lf 1062977062656868447) (lf 1597575)) (node (lf 10847144912192639614982) (lf 136352529055856) (lf 8707745998485074772004) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 7516717102) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 122608834625544) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474236461066) (lf 119857706909712) (lf 972880879511109640) (lf 9887797112474236461066)) (node (lf 33538930286643) (lf 123151745286160) (lf 8560118010396182773810) (lf 33538930286643)) (node (lf 565269) (lf 112157702848564) (lf 565269) (lf 565269)) (node (lf 141303956054201) (lf 882786897200971796) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429659287) (lf 138551552344110) (lf 846753701934104588) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 1116976278525083672) (lf 7969885260326791331908) (lf 94902964506261946789871642)) (node (lf 6241869853) (lf 112163608428608) (lf 6241869853) (lf 6241869853)) (node (lf 8658067553) (lf 1004421475300212774) (lf 8658067553) (lf 8658067553))) (node (node (lf 720662262378037388) (lf 123156241842240) (lf 8560136008302017871892) (lf 720662262378037388)) (node (lf 12027736550504854511682) (lf 1134992876326256668) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906709733) (lf 9150548943038434689100) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 891820491177246788) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 801722100888010760) (lf 4630683653)) (node (lf 58827831894059) (lf 1116976278524854288) (lf 1062939679261425700) (lf 58827831894059)) (node (lf 131405532717199) (lf 117655261069358) (lf 131405532717199) (lf 131405532717199)) (node (lf 942163) (lf 666609717040283660) (lf 942163) (lf 942163))) (node (node (lf 5301985295) (lf 109964250251288) (lf 1044950569250865160) (lf 5301985295)) (node (lf 33538661720085) (lf 112157702848528) (lf 972875382221635634) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1135026961187029044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 122605479362580) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 123151745187875) (lf 8707908114877520871436) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 1116976278525181976) (lf 8707773038774536716358) (lf 68723839311931)) (node (lf 794719) (lf 1117005965339246656) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 972882534281707562) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 13423370352) (lf 8707836061681529323540) (lf 1319063)) (node (lf 119310502125765) (lf 918844285615964188) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 9298122896727891165262) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 1062957271447494724) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 909817289648668680) (lf 11208417415)) (node (lf 1351821) (lf 4295344144) (lf 882796792604295206) (lf 1351821)) (node (lf 1513271053890732108) (lf 100063074762804) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 8120999989) (lf 882782499154460684) (lf 8120999989) (lf 8120999989))) (node (node (lf 12013707411) (lf 1135014318682636312) (lf 6789140486433576091660) (lf 12013707411)) (node (lf 101717107957911) (lf 123152819290128) (lf 7969903268128231079992) (lf 101717107957911)) (node (lf 119311441666201) (lf 109963377508406) (lf 119311441666201) (lf 119311441666201)) (node (lf 140754468946108) (lf 882795693293994020) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1946378251) (lf 109963377926198) (lf 6789149498030877360148) (lf 1946378251)) (node (lf 516155) (lf 8043708241229526974488) (lf 8707908153360427843666) (lf 516155)) (node (lf 1153045214564909216) (lf 1008918480139583564) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 972882534818578482) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 1135019269370642508) (lf 7748398213060121411620) (lf 4362346525)) (node (lf 120410416455883) (lf 8265069172313467502620) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 1117010363386036310) (lf 16712016101) (lf 16712016101)) (node (lf 3162443) (lf 1004418179181199434) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 122610042765400) (lf 155655)) (node (lf 1466531) (lf 119857707090010) (lf 7305757420083579682852) (lf 1466531)) (node (lf 42336231399437) (lf 123151745187886) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 122606552645640) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624254603) (lf 100066497314832) (lf 1062947375842476040) (lf 13624254603)) (node (lf 63225878437907) (lf 109963377033232) (lf 8707755008982864412714) (lf 63225878437907)) (node (lf 761939) (lf 112163608428596) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 860277698713649172) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 100066497314862) (lf 8707664920497642422284) (lf 85771907383428)) (node (lf 12416639129) (lf 1008889885857529880) (lf 909830484996472892) (lf 12416639129)) (node (lf 120410684874907) (lf 109963645943866) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 860285396503117862) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 7305739396888977145876) (lf 85835946946058649289785356)) (node (lf 6778626117) (lf 1116978477548290076) (lf 6778626117) (lf 6778626117)) (node (lf 8929278100447367282850) (lf 1117015866312949856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 891816086688284732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3342691) (lf 828739301008310280) (lf 1335443)) (node (lf 1368229) (lf 1135043458626453624) (lf 8707755005684329529380) (lf 1368229)) (node (lf 130305886871693) (lf 123158724870190) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 122609640030216) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479093899) (lf 10939662352) (lf 945863679390810120) (lf 112710479093899)) (node (lf 33538661834789) (lf 112163608428560) (lf 7748479285549995622450) (lf 33538661834789)) (node (lf 103367511432038939215151174) (lf 1008919572671742004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 1004411578487455764) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429642887) (lf 102259078152244) (lf 7748515293456293724172) (lf 14429642887)) (node (lf 103916399648939) (lf 7600878297068635340824) (lf 7969939303522319876164) (lf 103916399648939)) (node (lf 6510321741) (lf 136352864600128) (lf 6510321741) (lf 6510321741)) (node (lf 8658034753) (lf 1062954526560845862) (lf 8658034753) (lf 8658034753))) (node (node (lf 846764701413179532) (lf 136352529055808) (lf 882786896999645204) (lf 846764701413179532)) (node (lf 118211393167559) (lf 7527109337371195686940) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 9150566957436944203852) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 909834883244310596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 909808493555515400) (lf 11074183301)) (node (lf 15772115115) (lf 837755296490422288) (lf 6936777503711955402790) (lf 15772115115)) (node (lf 1071978770998018190) (lf 1117012562409111598) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 860278797688422412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 927848735823216664) (lf 6124985642184786214924) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 981897974504865808) (lf 7453331383668640809016) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 136347495825460) (lf 5973401625) (lf 5973401625)) (node (lf 16846315707) (lf 1062954525352886292) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 7516618787) (lf 6789140490831622602772) (lf 101715631349909)) (node (lf 35738221977629) (lf 963880281621315608) (lf 1062958370959097926) (lf 35738221977629)) (node (lf 1843423) (lf 1117010363385823296) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1044940128319766570) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 138551888470140) (lf 6789149506826970382372) (lf 1269911)) (node (lf 118760746303684) (lf 109961632677916) (lf 118760746303684) (lf 118760746303684)) (node (lf 15503777959) (lf 1008919573745631310) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 945864786217418822) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 10939293712) (lf 1044925280483049480) (lf 13745036271623)) (node (lf 1941645) (lf 7516569616) (lf 8707836071577133973542) (lf 1941645)) (node (lf 6107619411) (lf 109963645501492) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172049240116) (lf 1004411577950584844) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 7453223273088327909388) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 138546787516432) (lf 972878680756518968) (lf 7010591510958326464662)) (node (lf 136904298930329) (lf 9150503894947532996662) (lf 136904298930329) (lf 136904298930329)) (node (lf 1056891) (lf 1004411579561197604) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 963870386754863158) (lf 8707610881700160389140) (lf 3959644171)) (node (lf 1564855) (lf 9298086838244058185752) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 963883583377424462) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 1044932977064927282) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 113260637323342) (lf 6789203550022498926628) (lf 6509830169)) (node (lf 120410282221707) (lf 8265105201110486532124) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925227) (lf 9298167939321234718810) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 122609103241290) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3342685) (lf 1062968266563772504) (lf 1106053)) (node (lf 1315106069256880132) (lf 1135026965952036954) (lf 846766896073637924) (lf 1315106069256880132)) (node (lf 6241755205) (lf 1008906378532012078) (lf 6241755205) (lf 6241755205)) (node (lf 13429734148749317144652) (lf 105015306240008) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13624369291) (lf 13423108112) (lf 909828284765110280) (lf 13624369291)) (node (lf 133603213631667) (lf 102258876825616) (lf 8560235099588448108586) (lf 133603213631667)) (node (lf 6241853509) (lf 123158724870196) (lf 6241853509) (lf 6241853509)) (node (lf 8121032761) (lf 1004393986301149204) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838675991) (lf 112161125400622) (lf 7748461250260765179916) (lf 5838675991)) (node (lf 136351858475160) (lf 819738698689445912) (lf 945859282015502396) (lf 136351858475160)) (node (lf 1126021967331803290) (lf 9298077849736501100602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023663) (lf 846767995786592294) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 1116994973108994106) (lf 828743701471100948) (lf 85837127663780156267462668)) (node (lf 125907571875973) (lf 85766202359836) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 1135043458961997944) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 972880879981101116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3309929) (lf 945832893064773640) (lf 872488965)) (node (lf 1908903) (lf 83567178874896) (lf 7969939285930133831716) (lf 1908903)) (node (lf 1062962225558880396) (lf 1008918473160097838) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911055) (lf 6376095752) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758472325) (lf 138551552344080) (lf 945864778902454280) (lf 13758472325)) (node (lf 3557187621) (lf 123158724870160) (lf 8707709977384637136946) (lf 3557187621)) (node (lf 119311441748167) (lf 981902372551442484) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 945860935041040404) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 13086752820) (lf 909804096717406220) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 837753097870065688) (lf 972885277826285636) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 1008918473160097856) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050873) (lf 846770194809847850) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 112163609141324) (lf 8707754996888236507156) (lf 221207)) (node (lf 118210990497927) (lf 9297996768450533867548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 9298167931624653324364) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 1004418178778546244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1062930883167813640) (lf 1105927)) (node (lf 1400973) (lf 927827290380009488) (lf 7969822193439333613606) (lf 1400973)) (node (lf 5302231057) (lf 136347495825454) (lf 5302231057) (lf 5302231057)) (node (lf 16309182643) (lf 1004396184787566604) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 7748299120674179547148) (lf 1204243)) (node (lf 65424767508519) (lf 1135020364117164048) (lf 8707709980683172020280) (lf 65424767508519)) (node (lf 8120967257) (lf 918834384642506806) (lf 8120967257) (lf 8120967257)) (node (lf 2072701) (lf 1004393987374891044) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635278484) (lf 136352529055796) (lf 7453223277486374420500) (lf 828750302635278484)) (node (lf 11658900736126696767540) (lf 1117002668952191000) (lf 8707809069770579001418) (lf 11658900736126696767540)) (node (lf 1843297) (lf 1117015860944044096) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1062972119015325738) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 981896882039767116) (lf 7969741127546529169444) (lf 1237135)) (node (lf 127557845983428) (lf 7896125283639350624284) (lf 127557845983428) (lf 127557845983428)) (node (lf 1621357445551800420) (lf 1135020364117442638) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227973) (lf 1004421477447696454) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 13423370275) (lf 828755793682972680) (lf 1188959098322862084)) (node (lf 15906349197) (lf 102258474123280) (lf 7231925411090868355114) (lf 15906349197)) (node (lf 120410953375891) (lf 102262098051124) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896983) (lf 945832893937762316) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 918841536836894748) (lf 8560027917512914272268) (lf 1220629)) (node (lf 9076653868811560468630) (lf 702645109048705048) (lf 7453367414664683094076) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 9150593966940080570422) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007727) (lf 945846088077295652) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 1116992774085738550) (lf 7969759133148945661972) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 9150548914451132366872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990885) (lf 1117005970708299854) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 846777891391242296) (lf 3490077) (lf 3490077))) (node (node (lf 10805813401) (lf 1135020368882270286) (lf 7969795170742057713700) (lf 10805813401)) (node (lf 8634058124478226456770) (lf 9298140883638609985564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 1117015860944175200) (lf 7181262891) (lf 7181262891)) (node (lf 3293521) (lf 1062960569982378058) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 129755190755420) (lf 1597573)) (node (lf 1876133) (lf 1117015865977405536) (lf 7748515306650433257508) (lf 1876133)) (node (lf 6241755149) (lf 1116994970222805038) (lf 6241755149) (lf 6241755149)) (node (lf 16980484331) (lf 107758515421192) (lf 16980484331) (lf 16980484331))) (node (node (lf 42333143965709) (lf 113260637044752) (lf 1044936275599491080) (lf 42333143965709)) (node (lf 1089973376620322978) (lf 1135009369000722448) (lf 8707908131370195288106) (lf 1089973376620322978)) (node (lf 729109) (lf 927853678659469364) (lf 729109) (lf 729109)) (node (lf 136905775456473) (lf 1004400583371014164) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838921751) (lf 123156241842222) (lf 7231970430594467725324) (lf 5838921751)) (node (lf 33539064422427) (lf 927825091356950552) (lf 8560262131081817030716) (lf 33539064422427)) (node (lf 68725987057755) (lf 9298140900131284402234) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 1004411579695415334) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 112161125400640) (lf 7305757411287486660628) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 963856087936040988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 9298086866831360507980) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 1044940129527726140) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1062926485121237000) (lf 1409392645)) (node (lf 1908921) (lf 963853888912556048) (lf 972867685640241188) (lf 1908921)) (node (lf 1695823) (lf 113257214492718) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 129755190755336) (lf 7584194665) (lf 7584194665))) (node (node (lf 3154255887) (lf 837759151089598488) (lf 111056849027080) (lf 3154255887)) (node (lf 4094107701) (lf 927853678659469328) (lf 891810588928819250) (lf 4094107701)) (node (lf 9076798002144061571270) (lf 1135024762163740724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255266907) (lf 972858889748545556) (lf 8255266907) (lf 8255266907))) (node (node (lf 84626873552489231146975240) (lf 117658683621428) (lf 972854491500707852) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 927825091357048856) (lf 1062957271447470148) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 963883575726948416) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1004410480452206634) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 119860190535770) (lf 945837291782946836) (lf 778263)) (node (lf 7896134315035445444742) (lf 1008892084880932892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040927463) (lf 8043744299713359953998) (lf 16040927463) (lf 16040927463)) (node (lf 3522875) (lf 122608700588100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 828752495148040200) (lf 2617434119)) (node (lf 15906201765) (lf 1116978477548142608) (lf 7453331373773036159014) (lf 15906201765)) (node (lf 7584096333) (lf 100059853537332) (lf 7584096333) (lf 7584096333)) (node (lf 8389550133) (lf 860288693293219852) (lf 8389550133) (lf 8389550133))) (node (node (lf 3422773267) (lf 107212585173016) (lf 8707529812508821061644) (lf 3422773267)) (node (lf 65424633159703) (lf 1135024762163740688) (lf 882806688208945208) (lf 65424633159703)) (node (lf 123709622509769) (lf 1116992771199598646) (lf 123709622509769) (lf 123709622509769)) (node (lf 68726792364093) (lf 860288694903832612) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972878685320454294) (lf 837769597188259894) (lf 8560027921910960783380) (lf 972878685320454294)) (node (lf 16980091037) (lf 8265060162915189489688) (lf 972892974407680082) (lf 16980091037)) (node (lf 140752589668568) (lf 1135043453861691456) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244301) (lf 882803389875388466) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 112163273179212) (lf 6567806592340562624548) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 9150503880653881835548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 9298140915524447191126) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211591) (lf 1062958376529264710) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 136350381572163) (lf 1062942977795899400) (lf 1138699)) (node (lf 11142112669538808283150) (lf 113254932578320) (lf 8707691958588081111082) (lf 11142112669538808283150)) (node (lf 981902380672499858) (lf 112155286831156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 105012756447244) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329093) (lf 981891931620196380) (lf 7748380185467472363532) (lf 1946329093)) (node (lf 66524279136309) (lf 8043483061248158040088) (lf 8560172059089269456956) (lf 66524279136309)) (node (lf 1794139) (lf 109963645550650) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 90166329573412) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 102265520652346) (lf 6789203541226405904404) (lf 12550627467)) (node (lf 581699) (lf 1008889886931681304) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 117661166862422) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1004418177973239864) (lf 3522847) (lf 3522847))) (node (node (lf 1335331) (lf 117658683834454) (lf 6936804524210208047140) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1116978477548830748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 14966030399) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 115455097012306) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 1062972121699680338) (lf 90117)) (node (lf 1351843) (lf 1135024766928781398) (lf 8560118002699601379364) (lf 1351843)) (node (lf 5167996941) (lf 4295393326) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 122605478772744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 107212852920336) (lf 972875381952888840) (lf 9597722763)) (node (lf 32439284441139) (lf 136347495333904) (lf 882798991627550762) (lf 32439284441139)) (node (lf 5973368901) (lf 7516717108) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 1062954524816015372) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 1134996726765027356) (lf 7231925394598193938444) (lf 702645114753925252)) (node (lf 66524816023605) (lf 83566373748760) (lf 8560181066288524214332) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 1116994970222854202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1062939679261450276) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 927848738104918074) (lf 8707664924895688933396) (lf 51129237020685)) (node (lf 1663171) (lf 109961632137244) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1117012567778066522) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 882810542942093372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3195235) (lf 666609712007053320) (lf 1204363)) (node (lf 12282290311) (lf 138549404860528) (lf 7748524313849688014884) (lf 12282290311)) (node (lf 59929625468941) (lf 136347495432238) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484301) (lf 111063492804616) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797112474035109892) (lf 119859854393360) (lf 103360267517960) (lf 9887797112474035109892)) (node (lf 31339638579237) (lf 7516717072) (lf 8707691962986127622194) (lf 31339638579237)) (node (lf 12544200349672228290580) (lf 1117004865827602484) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 136904835801273) (lf 1004410478975811604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282159251) (lf 100066497314868) (lf 8560136003903971360780) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1134990677303001112) (lf 7969903274725300846660) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 119860189937728) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067521) (lf 105014501277734) (lf 8658067521) (lf 8658067521))) (node (node (lf 846764701413228692) (lf 10939662400) (lf 8707709960891962720276) (lf 846764701413228692)) (node (lf 12027664488512300269574) (lf 7527091322972686172188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 9298122895628379537484) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 891820484734795844) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 828743699054886920) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1134990677302771728) (lf 8707908128071660404772) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 1135024762163740718) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 942131) (lf 1004384090159480844) (lf 942131) (lf 942131))) (node (node (lf 13892706443) (lf 918823944382414872) (lf 1062964968028782600) (lf 13892706443)) (node (lf 4094074917) (lf 1117004865827602448) (lf 1044932977064902706) (lf 4094074917)) (node (lf 1777753) (lf 123152819290164) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 1044940126843371540) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094462613) (lf 123156241842228) (lf 6125057704176870785044) (lf 101715094462613)) (node (lf 33539064504349) (lf 1134990677303099416) (lf 8560235114981610897478) (lf 33539064504349)) (node (lf 778331) (lf 1135020364117164096) (lf 778331) (lf 778331)) (node (lf 3252619) (lf 972870984376451114) (lf 3252619) (lf 3252619))) (node (node (lf 1319055) (lf 136352864952440) (lf 1044916484390486036) (lf 1319055)) (node (lf 128106595147973) (lf 963880281889751068) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8265123242996786741326) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1062972120760156228) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 945846087204503560) (lf 13355901063)) (node (lf 1941669) (lf 13422149648) (lf 7969885243834116915238) (lf 1941669)) (node (lf 1513262256589733904) (lf 1116992771199516724) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 991285) (lf 1004410478438940684) (lf 991285) (lf 991285))) (node (node (lf 14161191059) (lf 89620667023388) (lf 6936714439023520940044) (lf 14161191059)) (node (lf 135802102669491) (lf 1117015860944044048) (lf 909828285973217336) (lf 135802102669491)) (node (lf 136903762043033) (lf 1117002670965456950) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153060609606910140) (lf 1004410480049553444) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3959660571) (lf 109964250497078) (lf 6936723450620822208532) (lf 3959660571)) (node (lf 516151) (lf 8265069170114444247064) (lf 8707908156658962727000) (lf 516151)) (node (lf 843877) (lf 112163608723532) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 105015306584114) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 963883580894396494) (lf 765702102780821540) (lf 6509830173)) (node (lf 129206509478091) (lf 927827292662120476) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638241481) (lf 1135024762163953750) (lf 15638241481) (lf 15638241481)) (node (lf 3195211) (lf 972888583004946506) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 1044953873624399960) (lf 155659)) (node (lf 1351717) (lf 119859854573658) (lf 7453331372673524531236) (lf 1351717)) (node (lf 59929625469003) (lf 7516618798) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 105014500835336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 102265520603152) (lf 846777889042399240) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 100063074762768) (lf 7748542331546732412970) (lf 92487031301390908245950482)) (node (lf 680005) (lf 113263120072756) (lf 680005) (lf 680005)) (node (lf 16577650871) (lf 738671709124853780) (lf 16577650871) (lf 16577650871))) (node (node (lf 85772108734596) (lf 102265520603182) (lf 6936804511016068513804) (lf 85772108734596)) (node (lf 16711622839) (lf 83570400280600) (lf 8560199080687033729084) (lf 16711622839)) (node (lf 1126021967331868874) (lf 1117002671233892410) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056431) (lf 860288695038050342) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 7453313349478921994260) (lf 85837127537679366701088780)) (node (lf 11953940561512599404548) (lf 1134992876326207516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1135030264822464608) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 909830485197799484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3178857) (lf 846753699786227720) (lf 1597587)) (node (lf 12416508069) (lf 702645106632753168) (lf 7748542328248197529636) (lf 12416508069)) (node (lf 130305886822541) (lf 13422690350) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 118760074313736) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472331) (lf 136350381572112) (lf 972885277557686280) (lf 13758472331)) (node (lf 33538661834773) (lf 113263120072720) (lf 7969840214434912895026) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 113257214492724) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1121531562716496056) (lf 909832138022010900) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14429905047) (lf 107214866432052) (lf 882782498953134092) (lf 14429905047)) (node (lf 103916399648923) (lf 8264961083723387158552) (lf 945863680062013508) (lf 103916399648923)) (node (lf 8389402717) (lf 138551887888448) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 1062972118746890278) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 138549404860480) (lf 8560172037099036901396) (lf 270363)) (node (lf 127007486189767) (lf 8264979100320919928860) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 9298140910026889052236) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1004413780731969604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 945837291111350280) (lf 13221666949)) (node (lf 1053944578863022218) (lf 85766202163216) (lf 7231925408891845099558) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 123152819290158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004393985764278284) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 963859940656201752) (lf 6567707499954620760076) (lf 1140973577)) (node (lf 1499191) (lf 1008919572671741968) (lf 7969840217733447778360) (lf 1499191)) (node (lf 66526963769431) (lf 138546787516468) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 1062930883168428052) (lf 16846250203) (lf 16846250203))) (node (node (lf 119307817394325) (lf 10939662388) (lf 6936714443421567451156) (lf 119307817394325)) (node (lf 68723839311925) (lf 981894680130830360) (lf 8707908146763358076998) (lf 68723839311925)) (node (lf 1827035) (lf 1008926169741606976) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 1044928579018416170) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 927853686511222860) (lf 6936723459416915230756) (lf 1269903)) (node (lf 127556839325892) (lf 1117002669220626460) (lf 127556839325892) (lf 127556839325892)) (node (lf 9076870068535266164902) (lf 9150593980134220103758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 1004418178912763974) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271621) (lf 89620398759960) (lf 1062939679260966920) (lf 13745036271621)) (node (lf 12684927117) (lf 136347495284752) (lf 1044926379995136038) (lf 12684927117)) (node (lf 6107586579) (lf 918836583665713204) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 909832137485139980) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 7748371178268217606156) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1135043453861691408) (lf 8560262128882793775160) (lf 9076653869361651925158)) (node (lf 136903761928345) (lf 7896134305132256542774) (lf 136903761928345) (lf 136903761928345)) (node (lf 1056887) (lf 909832139095752740) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 6567806583544469602324) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 8043744270026546003992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 981897981886939214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1062954527366152242) (lf 3522841) (lf 3522841))) (node (node (lf 4362346513) (lf 113262784806990) (lf 6936777502612443775012) (lf 4362346513)) (node (lf 129207314800843) (lf 9150548916650155622428) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 1117012562409291866) (lf 7315742795) (lf 7315742795)) (node (lf 3211601) (lf 1044946177043005514) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 127556167467100) (lf 1138821)) (node (lf 10773348927598900822020) (lf 123156241973344) (lf 8560136017098110894116) (lf 10773348927598900822020)) (node (lf 7315497029) (lf 109963645501486) (lf 7315497029) (lf 7315497029)) (node (lf 13429788193594314408012) (lf 105015708942344) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624500363) (lf 13423370256) (lf 945857082320945160) (lf 13624500363)) (node (lf 133602945163411) (lf 1008908577555300368) (lf 8707809052178392956970) (lf 133602945163411)) (node (lf 761945) (lf 13422690356) (lf 761945) (lf 761945)) (node (lf 8120901689) (lf 860280997248581652) (lf 8120901689) (lf 8120901689))) (node (node (lf 3691175955) (lf 112163272884270) (lf 7969822179145682452492) (lf 3691175955)) (node (lf 1531963) (lf 83567179104280) (lf 8560235109484052758588) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8265069188806141919290) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 882810541465698342) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 8560117993903508357140) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 109961632186396) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 8265069198701746569292) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 105015977672764) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 972854491231649800) (lf 1409359877)) (node (lf 15637880999) (lf 109961363521552) (lf 945846087875969060) (lf 15637880999)) (node (lf 129756131049612) (lf 112157702848558) (lf 129756131049612) (lf 129756131049612)) (node (lf 131407344877774) (lf 14966030344) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13758603405) (lf 89620398587928) (lf 108857825738760) (lf 13758603405)) (node (lf 3557187605) (lf 13422690320) (lf 7969876243231931924530) (lf 3557187605)) (node (lf 135804250415315) (lf 1008923970718318644) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 1004418175557320724) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 13423370292) (lf 8707773006888699510796) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 9297996766251510611992) (lf 8560262135479863541828) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 112157702848576) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 1004406082405629994) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 112163609403468) (lf 7748542319452104507412) (lf 221199)) (node (lf 127008023109831) (lf 109961632284700) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1117004865827897420) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 972885278027612228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 747687700647411720) (lf 1543577607)) (node (lf 1941675) (lf 981870486713761808) (lf 828753597075750950) (lf 1941675)) (node (lf 7584096335) (lf 138546787516462) (lf 7584096335) (lf 7584096335)) (node (lf 1126035163082014898) (lf 860285394758287372) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422724115) (lf 83570400190488) (lf 7969660049559096819724) (lf 3422724115)) (node (lf 30239992635415) (lf 1008923970718318608) (lf 7453367412465659838520) (lf 30239992635415)) (node (lf 6510288921) (lf 927841584031465526) (lf 6510288921) (lf 6510288921)) (node (lf 8389501021) (lf 860280998322323492) (lf 8389501021) (lf 8389501021))) (node (node (lf 972865490711134356) (lf 138549404860468) (lf 7748371182666264117268) (lf 972865490711134356)) (node (lf 12685107357) (lf 1135017067461705752) (lf 1044946171204436042) (lf 12685107357)) (node (lf 6510321753) (lf 1135030259721961536) (lf 6510321753) (lf 6510321753)) (node (lf 3326217) (lf 860288695843356722) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 1008918477656555596) (lf 747687704271306788) (lf 1564823)) (node (lf 1663051) (lf 8043699236229295472668) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 9298276019115222040654) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293509) (lf 108858027245638) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188963496369373188) (lf 112161125400643) (lf 846770192460890120) (lf 1188963496369373188)) (node (lf 1062952877562298508) (lf 4295393296) (lf 6936804527508742930474) (lf 1062952877562298508)) (node (lf 133605092909203) (lf 1116994970222805044) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 1004418175020449804) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 8707601870102859120652) (lf 29139004497941)) (node (lf 1515577) (lf 900805697581842456) (lf 7748515319844572790844) (lf 1515577)) (node (lf 1117012018962432152) (lf 9298167919530025418806) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007711) (lf 972882533879054372) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 1116999922186387510) (lf 765693306687799316) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 9298122867041077215256) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876163) (lf 1135020369217814606) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 882810542673657912) (lf 3522845) (lf 3522845))) (node (node (lf 15100813469) (lf 981902379597906006) (lf 801730899799851044) (lf 15100813469)) (node (lf 8043708269824413548682) (lf 1008892085954936860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960235) (lf 1135030259722092640) (lf 16040960235) (lf 16040960235)) (node (lf 3342673) (lf 1062972121162809418) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 129749620613212) (lf 1138823)) (node (lf 1368103) (lf 1135030262339436640) (lf 7969876235535350530084) (lf 1368103)) (node (lf 7315496973) (lf 1135009369000722478) (lf 7315496973) (lf 7315496973)) (node (lf 15906726093) (lf 122608700391432) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887580933094851559428) (lf 113262784528400) (lf 1062950674377408520) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 13422297104) (lf 6936804531906789441586) (lf 1089971177395601554)) (node (lf 761925) (lf 963882476215304244) (lf 761925) (lf 761925)) (node (lf 136905775325369) (lf 860288693830090772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893331) (lf 10939662382) (lf 7453331359479384997900) (lf 10268893331)) (node (lf 32439015923739) (lf 963853888912785432) (lf 1044938474623041596) (lf 32439015923739)) (node (lf 53332555816989) (lf 9298167921729048674362) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 945860936248999974) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638229) (lf 112163272884288) (lf 7453331363877431509012) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 1008892084880834588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827461) (lf 8043744298613848326220) (lf 827461) (lf 827461)) (node (lf 3440943) (lf 1044938474623066172) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 738671705165299720) (lf 2483134469)) (node (lf 127555698213028) (lf 981868287690473488) (lf 8560262117887677497380) (lf 127555698213028)) (node (lf 5302214727) (lf 1117005965339246638) (lf 5302214727) (lf 5302214727)) (node (lf 8657969261) (lf 129749620613128) (lf 8657969261) (lf 8657969261))) (node (node (lf 5301739535) (lf 89620398735384) (lf 1044946171204288520) (lf 5301739535)) (node (lf 31339638464533) (lf 963882476215304208) (lf 8560181060790966075442) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1008926169741606964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266875) (lf 1004421474092253204) (lf 8255266875) (lf 8255266875))) (node (node (lf 84628054144109948558278664) (lf 117660831105076) (lf 8560262104693537964044) (lf 84628054144109948558278664)) (node (lf 1548349) (lf 963853888912883736) (lf 8707908145663846449220) (lf 1548349)) (node (lf 68725718491165) (lf 981897974504865856) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 891817740988891178) (lf 3187075) (lf 3187075))) (node (node (lf 778255) (lf 123158725419104) (lf 8560235087493820203028) (lf 778255)) (node (lf 8486430125394151096454) (lf 85769423683612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 8265105228598277226574) (lf 16577798375) (lf 16577798375)) (node (lf 3277117) (lf 1044942878508122180) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 846766893925957640) (lf 4765048839)) (node (lf 12684976269) (lf 1134992876326060048) (lf 846767995585265702) (lf 12684976269)) (node (lf 6510190609) (lf 109963377033268) (lf 6510190609) (lf 6510190609)) (node (lf 1024121) (lf 860290892316508172) (lf 1024121) (lf 1024121))) (node (node (lf 5570453523) (lf 1116982327987077144) (lf 6125057699778824273932) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 1008926169741606928) (lf 8560172056890246201400) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 1135007169977516086) (lf 136904298930391) (lf 136904298930391)) (node (lf 114852675792889672121417788) (lf 860290893927120932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972878685320454292) (lf 878304194132918326) (lf 8707601874500905631764) (lf 972878685320454292)) (node (lf 138551150198940) (lf 918817894384107544) (lf 8707836095766389784658) (lf 138551150198940)) (node (lf 123709958062240) (lf 927853686846767180) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293453) (lf 891817741525762098) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1117004868713644108) (lf 6789167521225479897124) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 9298077833243826683932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 1008923971792142422) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 1062958370959122502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885787659) (lf 89620398407696) (lf 828760191729549320) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 117653515960336) (lf 7453331375972059414570) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 113254932676660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 76972190040076) (lf 16712130803) (lf 16712130803))) (node (node (lf 3557007381) (lf 1008895937198424092) (lf 8560036924712169029644) (lf 3557007381)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 8707746011679214305340) (lf 35737953558553)) (node (lf 51133398278219) (lf 918836583665762362) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 122606553104420) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 109963646361658) (lf 6936777493816350752788) (lf 14698111115)) (node (lf 614467) (lf 9150593950447406153752) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1117010368754810966) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 1044940129259290680) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 117660831318102) (lf 7231952429390097743908) (lf 303139)) (node (lf 1679437) (lf 1134992876326748188) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 105012755791880) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 122609640112210) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 118760074346584) (lf 548869)) (node (lf 1368227) (lf 1008926174237950042) (lf 8707691955289546227748) (lf 1368227)) (node (lf 51132458688581) (lf 13422198830) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 105014366601224) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 10939121680) (lf 97862709297160) (lf 10403029131)) (node (lf 32439284424723) (lf 138546787024912) (lf 7748524317148222898218) (lf 32439284424723)) (node (lf 729171) (lf 136347495432244) (lf 729171) (lf 729171)) (node (lf 16577880247) (lf 1062926485121916940) (lf 16577880247) (lf 16577880247))) (node (node (lf 85772108734610) (lf 1135014318951071772) (lf 7969795157547918180364) (lf 85772108734610)) (node (lf 66524279119897) (lf 83567179055128) (lf 8707755018878469062716) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 1135009369000771642) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 1062972118612672548) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 6936804515414115024916) (lf 51131384569877)) (node (lf 1728707) (lf 1008892084880785436) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1135026966287581274) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 882808887433527356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3228003) (lf 738667307118723080) (lf 1335435)) (node (lf 15503646887) (lf 138551552344176) (lf 891802892347424804) (lf 15503646887)) (node (lf 130305886871749) (lf 138546787123246) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 111057050353672) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887797112474236461060) (lf 123156241842192) (lf 1044938474622779400) (lf 9887797112474236461060)) (node (lf 31339638579221) (lf 136347495432208) (lf 7231970451485188653106) (lf 31339638579221)) (node (lf 1761367) (lf 1135019264605519924) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 891817739512496148) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429642899) (lf 100060054863924) (lf 8707709956493916209164) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 819738699360550936) (lf 909834883042984004) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 123158724870208) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 122606687322150) (lf 8658034801) (lf 8658034801))) (node (node (lf 846764701413228684) (lf 13087146048) (lf 7748515297854340235284) (lf 846764701413228684)) (node (lf 12027736546106338197510) (lf 837755296893321244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 8265123241897275113548) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 1004411581708681284) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 846758097832804360) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 85764994203664) (lf 6936741474914936373286) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 1008926169741606958) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 860277698176778252) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 918841536568459288) (lf 129749620588552) (lf 13892706439)) (node (lf 4094074901) (lf 1135019264605519888) (lf 7231970454783723536440) (lf 4094074901)) (node (lf 6510288983) (lf 1117015860944044084) (lf 6510288983) (lf 6510288983)) (node (lf 16980598971) (lf 1044916484390510612) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307280507029) (lf 123151745310772) (lf 6272631656766815633428) (lf 119307280507029)) (node (lf 68723570860085) (lf 918844285347528728) (lf 8707809067571555745862) (lf 68723570860085)) (node (lf 778327) (lf 981902372551442496) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 93464864456746) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 136352865214584) (lf 1062930883168403476) (lf 1564833)) (node (lf 128107668906183) (lf 981894680399265820) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 9150566958536455831630) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 909835989198389318) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 972867685371379720) (lf 13356032135)) (node (lf 1548429) (lf 112155286683664) (lf 891803991859052582) (lf 1548429)) (node (lf 1513271052682756112) (lf 1135007169977434164) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 8389435445) (lf 891817738975625228) (lf 8389435445) (lf 8389435445))) (node (node (lf 12013723795) (lf 89620667072540) (lf 7231862344203410636812) (lf 12013723795)) (node (lf 100617327796375) (lf 1135030259721961488) (lf 7969939296925250109496) (lf 100617327796375)) (node (lf 136904298930377) (lf 1135017069474971702) (lf 136904298930377) (lf 136904298930377)) (node (lf 139105000063164) (lf 891817740586237988) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 6107144219) (lf 918834390481076278) (lf 7231871355800711905300) (lf 6107144219)) (node (lf 516143) (lf 927825093638864920) (lf 1062977062656868444) (lf 516143)) (node (lf 876645) (lf 1117004871196672076) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 97862910967858) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 1008919577168183374) (lf 8560054952304818077732) (lf 2214797329)) (node (lf 113813212455051) (lf 9150512887853136592924) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712016073) (lf 1008926170815397978) (lf 16712016073) (lf 16712016073)) (node (lf 3244363) (lf 972888576562495562) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 1044953867785855064) (lf 548883)) (node (lf 1315079680977813508) (lf 1117012565295038554) (lf 7748479277853414228004) (lf 1315079680977813508)) (node (lf 51132458688525) (lf 136347495333934) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 122606686879752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624270987) (lf 10939269136) (lf 882806686598234120) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 1116992771199516688) (lf 909820589391822890) (lf 92487031319405306755432466)) (node (lf 5570600981) (lf 117661166649396) (lf 5570600981) (lf 5570600981)) (node (lf 2039929) (lf 1004392886789505044) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 10939269166) (lf 7231952416195958210572) (lf 1237015)) (node (lf 136901614297241) (lf 1116976278525034520) (lf 8707773033276978577468) (lf 136901614297241)) (node (lf 999919527894007962) (lf 1135017069743407162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056415) (lf 1004403883113906214) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 7748461254658811691028) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 819740897712701468) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 136352864600176) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 945859282216828988) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 882782497342062600) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 83566373568528) (lf 909817290856939556) (lf 15637733541)) (node (lf 129756131049668) (lf 136352864600110) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449927727) (lf 118753631862792) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246853) (lf 136352529055760) (lf 107758314094600) (lf 10537246853)) (node (lf 4094074931) (lf 117661166649360) (lf 846774592655032370) (lf 4094074931)) (node (lf 103367511432038939215151126) (lf 1117005965339246644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302006923448) (lf 909808494965243924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7896026202252887867526) (lf 10939269172) (lf 8560172032700990390284) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 819738702581776408) (lf 8560235113882099269700) (lf 138001394393267)) (node (lf 6510321693) (lf 927853678659469376) (lf 6510321693) (lf 6510321693)) (node (lf 8657969217) (lf 860285396771553322) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 138551552344128) (lf 7453376399873705295892) (lf 270359)) (node (lf 113812943986823) (lf 837755300114546716) (lf 113812943986823) (lf 113812943986823)) (node (lf 1062977070777794724) (lf 1008918474234003532) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3424567) (lf 945863686705791044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 81370034634760) (lf 13221798021)) (node (lf 1400997) (lf 109961631989776) (lf 8707664934791293583398) (lf 1400997)) (node (lf 6510207053) (lf 1117015860944044078) (lf 6510207053) (lf 6510207053)) (node (lf 16846315731) (lf 860280996711710732) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957193) (lf 963877532842246168) (lf 6789068428839538032652) (lf 1140957193)) (node (lf 31339772796967) (lf 113257214492688) (lf 846777891189915704) (lf 31339772796967)) (node (lf 53332287348761) (lf 1135043453861691444) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250171) (lf 1062972117538930708) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007061) (lf 7516741684) (lf 7231862348601457147924) (lf 119309428007061)) (node (lf 68723839311901) (lf 1008916277895102488) (lf 945866978596896842) (lf 68723839311901)) (node (lf 1827031) (lf 1135026961187029056) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 1062954526829281322) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 963882483530252364) (lf 7231871364596804927524) (lf 1564827)) (node (lf 1044953874296258756) (lf 1135017067730141212) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 9298167932724164952142) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 972886383981690950) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9739988966106397196292) (lf 89620667195420) (lf 846767993437601800) (lf 9739988966106397196292)) (node (lf 15906349221) (lf 138546786975760) (lf 6789203553321033809962) (lf 15906349221)) (node (lf 102158438020456222074355730) (lf 963872580610506804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 909804096918732812) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 89620667170844) (lf 7969732107153134878732) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 702645108243398680) (lf 8707836081472738623544) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 8265069186607118663734) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056863) (lf 909817291058266148) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 6789167512429386874900) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 8265105198911463276568) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 1008919579651211342) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1062947375842844722) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 1117005968225271886) (lf 7231925407792333471780) (lf 6509830161)) (node (lf 120410416439435) (lf 8265123215508996046876) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1135026961187209306) (lf 7315742763) (lf 7315742763)) (node (lf 3244369) (lf 1044946171204460618) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 127550328922204) (lf 1204357)) (node (lf 10773348927598900822020) (lf 123158389456992) (lf 8707709969688055742500) (lf 10773348927598900822020)) (node (lf 5167947789) (lf 1008908577555300398) (lf 5167947789) (lf 5167947789)) (node (lf 13429788191944845590604) (lf 105015977410568) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7453250302387237781643) (lf 112161125400592) (lf 972878680487821320) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 102262098051088) (lf 972870984175124522) (lf 133603213598867)) (node (lf 729157) (lf 136352864600116) (lf 729157) (lf 729157)) (node (lf 66527500640313) (lf 1004396185324437524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175943) (lf 117658683621422) (lf 828739303424589836) (lf 3691175943)) (node (lf 33539064487979) (lf 109961363750936) (lf 8707809062073997606972) (lf 33539064487979)) (node (lf 6510321755) (lf 927843785336537146) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 1004410480183771174) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 8707691946493453205524) (lf 86322065875085)) (node (lf 1026932878649893058) (lf 918820090991247388) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 893029) (lf 927853680941187148) (lf 893029) (lf 893029)) (node (lf 3326251) (lf 103360469106748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 76971988058120) (lf 2483101701)) (node (lf 1515685) (lf 918817891967762448) (lf 8560235096289913225252) (lf 1515685)) (node (lf 1062962225558880396) (lf 1117004865827602478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211053) (lf 127556167467016) (lf 7584211053) (lf 7584211053))) (node (node (lf 918820095354028164) (lf 819744752580083736) (lf 1044943972181000200) (lf 918820095354028164)) (node (lf 33538930286629) (lf 136352864600080) (lf 882803389674061874) (lf 33538930286629)) (node (lf 119311441748119) (lf 117655261069364) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 972858889278578708) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 112161125400628) (lf 945832893736435724) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 109961363849240) (lf 8707836088069808390212) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 1117004865827602496) (lf 8389369933) (lf 8389369933)) (node (lf 17249018081) (lf 882810541734133802) (lf 17249018081) (lf 17249018081))) (node (node (lf 778267) (lf 113263120769102) (lf 8707773011286746021908) (lf 778267)) (node (lf 118211393151111) (lf 918820090991345692) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 1135019264605814860) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 107764958068804) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 765702099425329160) (lf 2617319431)) (node (lf 12684976293) (lf 1008892084880637968) (lf 7231970444888118886438) (lf 12684976293)) (node (lf 6510206993) (lf 1135043453861691438) (lf 6510206993) (lf 6510206993)) (node (lf 991347) (lf 801717705861644300) (lf 991347) (lf 991347))) (node (node (lf 5570207763) (lf 89620399128600) (lf 666609716838957068) (lf 5570207763)) (node (lf 65424633258023) (lf 117655261069328) (lf 7748515317645549535288) (lf 65424633258023)) (node (lf 8120901657) (lf 1008906378532094006) (lf 8120901657) (lf 8120901657)) (node (lf 8389500989) (lf 1004396186398179364) (lf 8389500989) (lf 8389500989))) (node (node (lf 7969822190145161576596) (lf 138546787147828) (lf 7969732111551181389844) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 7600977376260437671960) (lf 1062960569982353482) (lf 16980091067)) (node (lf 106390194929471084095537184) (lf 136347495825472) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178765) (lf 846774592856358962) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 1008918479804039244) (lf 8560036937906308562980) (lf 1826967)) (node (lf 50033081294923) (lf 8265060165114212745244) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098150) (lf 8265123247394833252438) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3342661) (lf 122608834805830) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188963496839159814) (lf 123156241842243) (lf 945849385739436040) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 13422198800) (lf 7453313361573549899818) (lf 25841409253391)) (node (lf 133605361344659) (lf 1135009369000722484) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986798679) (lf 972882532268441612) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946361877) (lf 963877533110681628) (lf 6567788564747913576460) (lf 1946361877)) (node (lf 35737953558581) (lf 7526974227183351070744) (lf 7969876248729490063420) (lf 35737953558581)) (node (lf 9150593986187843141784) (lf 1116992771199991862) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007679) (lf 972867685841567780) (lf 1007679) (lf 1007679))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 8560054943508725055508) (lf 12550627475)) (node (lf 1597507) (lf 8265123213309972791320) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 981902379933450326) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 891817741928415288) (lf 3359007) (lf 3359007))) (node (node (lf 15100813465) (lf 1008923975214694486) (lf 8560090981101837107236) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 9150593952646429409308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 1135043453861691504) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 972892981051457618) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 129757338239068) (lf 1204359)) (node (lf 30239724199943) (lf 1135030264486920288) (lf 882795693092667428) (lf 30239724199943)) (node (lf 59929625468997) (lf 112155286831150) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 108864469516296) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000833945388945089052676) (lf 117658683621392) (lf 882808885621522440) (lf 81000833945388945089052676)) (node (lf 1089973376418857106) (lf 112155286831120) (lf 7231952437086679138354) (lf 1089973376418857106)) (node (lf 6241689621) (lf 981896874993221684) (lf 6241689621) (lf 6241689621)) (node (lf 141303956185305) (lf 860290892853379092) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268893319) (lf 136350381572142) (lf 7748479264659274694668) (lf 10268893319)) (node (lf 67623924949035) (lf 1008889885857579032) (lf 1062952873400959036) (lf 67623924949035)) (node (lf 6241869901) (lf 1116994970223247418) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 1004418176765280294) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 113260637044800) (lf 7969840197942238478356) (lf 103914386137229)) (node (lf 1026932878448541828) (lf 85769423585308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827429) (lf 8265105227498765598796) (lf 827429) (lf 827429)) (node (lf 3457327) (lf 1062954528037240892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 747678904554258440) (lf 4630618117)) (node (lf 1400875) (lf 1008889885857349648) (lf 8707836070477622345764) (lf 1400875)) (node (lf 131405532717255) (lf 1135020364117164078) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 129757338238984) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 107212584779800) (lf 1062960569982205960) (lf 3154239499)) (node (lf 3825639461) (lf 981896874993221648) (lf 8707755013380910923826) (lf 3825639461)) (node (lf 9076798002144061571222) (lf 119854284357684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 105013293318164) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 119857706909748) (lf 1044912086343974924) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 1008889885857677336) (lf 7748542346939895201862) (lf 35738222026805)) (node (lf 105181121531399715726917660) (lf 1008919572671742016) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3195139) (lf 909832139498405930) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 123158725681248) (lf 8707809040083765051412) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 1116978477548437532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 963883577471844430) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1044942872669577284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 882795691481792520) (lf 11208351879)) (node (lf 15906201741) (lf 3490037776) (lf 8560136018197622521894) (lf 15906201741)) (node (lf 7583932433) (lf 918834384642424884) (lf 7583932433) (lf 7583932433)) (node (lf 8389599285) (lf 1004406080392364044) (lf 8389599285) (lf 8389599285))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 6272631652368769122316) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1117012562409111568) (lf 8707746009480191049784) (lf 93696104730989123407757334)) (node (lf 123709622509721) (lf 963880283634581558) (lf 123709622509721) (lf 123709622509721)) (node (lf 140754468946156) (lf 846766896274964516) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1269787) (lf 100066497396790) (lf 6272640663966070390804) (lf 1269787)) (node (lf 1564735) (lf 9150503878454858579992) (lf 1044950569250947154) (lf 1564735)) (node (lf 1153045214564909216) (lf 963882483865796684) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326221) (lf 909832140035276850) (lf 3326221) (lf 3326221))) (node (node (lf 2214830105) (lf 1117004870861127756) (lf 6936741473815424745508) (lf 2214830105)) (node (lf 99740291233316286277107722) (lf 7896134290838605381660) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257865) (lf 9150593984532266614870) (lf 15638257865) (lf 15638257865)) (node (lf 3293511) (lf 1062972120894373958) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033271307) (lf 107212584452112) (lf 846774590507466760) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 119852807651344) (lf 846770194608521258) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 117653516058676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 122604942491660) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 6789167508031340363788) (lf 86321931657363)) (node (lf 66524816023607) (lf 702645112269930520) (lf 7453376421863937851452) (lf 66524816023607)) (node (lf 67626206978131) (lf 927843783054721082) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138689183988937637950) (lf 1044940127917113380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 918836589504331834) (lf 7231925398996240449556) (lf 14698373275)) (node (lf 680003) (lf 9298167903037351002136) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1135024767264325718) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1062954527768805432) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 1117010366271782998) (lf 7305739405685070168100) (lf 319523)) (node (lf 5167996997) (lf 9298275991627431346204) (lf 5167996997) (lf 5167996997)) (node (lf 16040943787) (lf 76972189384712) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 1044950569250971730) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 118753631895640) (lf 90119)) (node (lf 1400995) (lf 1008926176385433690) (lf 7231970443788607258660) (lf 1400995)) (node (lf 59928551710789) (lf 112155286732846) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 90166329114632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 10939170832) (lf 1044932977064558600) (lf 11476770955)) (node (lf 63225878470707) (lf 100059853537296) (lf 891806190882308138) (lf 63225878470707)) (node (lf 5973368853) (lf 138546787123252) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 1062972117002059788) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 10939170862) (lf 801717705660317708) (lf 83572884127876)) (node (lf 66524816023577) (lf 109961363701784) (lf 7969903270327254335548) (lf 66524816023577)) (node (lf 138003407855819) (lf 918844287629230138) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 860280998456541222) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 7231952420594004721684) (lf 51131384569869)) (node (lf 1613893) (lf 85769423536156) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 123158725001312) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 1004410481660166204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3309923) (lf 801717702841434120) (lf 1597579)) (node (lf 1035927981061849222) (lf 1135043456478969976) (lf 8560181053094384680996) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 112163608428590) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 115461539381256) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 123158389325840) (lf 1062952873400696840) (lf 10537246859)) (node (lf 3825639475) (lf 138546787123216) (lf 7305757427780161077298) (lf 3825639475)) (node (lf 65426915254343) (lf 963883575726948404) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410315186360) (lf 891794096455729172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 102265520603188) (lf 7453367388276404027404) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 900819991233216536) (lf 8707773037675025088580) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 13422690368) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 1044940128051331110) (lf 8658034785) (lf 8658034785))) (node (node (lf 846763051944411276) (lf 136350381572160) (lf 7969876226739257507860) (lf 846763051944411276)) (node (lf 12027736550504384708614) (lf 900822190524940316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 981896876469731404) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 909834889686761540) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 882786895388639240) (lf 13221601413)) (node (lf 12550758539) (lf 85765396856848) (lf 6789203551122010554406) (lf 12550758539)) (node (lf 1071978770998050958) (lf 119854284357678) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 738667311078342668) (lf 7718199347) (lf 7718199347))) (node (node (lf 113259295359110) (lf 927831143637172248) (lf 6051198665889813790732) (lf 113259295359110)) (node (lf 3557072917) (lf 963883575726948368) (lf 7305757431078695960632) (lf 3557072917)) (node (lf 8120901719) (lf 1135030259721961524) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 1044957719029415956) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428007063) (lf 123158389325876) (lf 6567779561946705330196) (lf 119309428007063)) (node (lf 68723570860061) (lf 927851484602286104) (lf 1044943972181180486) (lf 68723570860061)) (node (lf 778319) (lf 1008923970718318656) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 122606955757610) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 138551888207996) (lf 8707908119275567382548) (lf 1826977)) (node (lf 128107668906181) (lf 1008916278163537948) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 9298140911126400680014) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 909835982755938374) (lf 3506497) (lf 3506497)))) (node (node (node (lf 891803995751956615) (lf 3539327) (lf 90166127788040) (lf 891803995751956615)) (node (lf 1941693) (lf 123151745138704) (lf 8707755006783841157158) (lf 1941693)) (node (lf 1728595) (lf 102258876825652) (lf 1728595) (lf 1728595)) (node (lf 1024053) (lf 891789698409218060) (lf 1024053) (lf 1024053))) (node (node (lf 14161207443) (lf 107212853116956) (lf 7305649320498383061004) (lf 14161207443)) (node (lf 135801968418983) (lf 136347495825424) (lf 945857082992246840) (lf 135801968418983)) (node (lf 123709622395033) (lf 7896125297933001785398) (lf 123709622395033) (lf 123709622395033)) (node (lf 140754468831420) (lf 891802892548751396) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 3959644179) (lf 927841589735833654) (lf 7305658332095684329492) (lf 3959644179)) (node (lf 1564859) (lf 9150512885654113337368) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 1135019269706186828) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 1044940128856637490) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 1008919579315667022) (lf 8707628904894762926116) (lf 4362346521)) (node (lf 129207314784459) (lf 8043744272225569259548) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117020816129425608) (lf 9150593986731289870426) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293515) (lf 111057050501194) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 1062968272133914712) (lf 77978150488493595035746308)) (node (lf 1315106070263537698) (lf 1135026963804553306) (lf 7969840206738331500580) (lf 1315106070263537698)) (node (lf 59928551710733) (lf 138546787024942) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408036) (lf 105014769303560) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 13086752784) (lf 891813885987192840) (lf 11476885643)) (node (lf 92487031319406406267060242) (lf 1135007169977434128) (lf 8707773023381373927466) (lf 92487031319406406267060242)) (node (lf 679957) (lf 119860189937716) (lf 679957) (lf 679957)) (node (lf 8121032793) (lf 860278798225293332) (lf 8121032793) (lf 8121032793))) (node (node (lf 3691192343) (lf 13423370286) (lf 7453313345080875483148) (lf 3691192343)) (node (lf 16711622809) (lf 1134990677302951960) (lf 7969939299124273365052) (lf 16711622809)) (node (lf 1126021967331868826) (lf 7896125300132025040954) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056383) (lf 860290894061338662) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 102265521045562) (lf 7969822183543728963604) (lf 85837127663781805736280076)) (node (lf 112713432342661) (lf 837755296490618908) (lf 112713432342661) (lf 112713432342661)) (node (lf 860261) (lf 138551887888496) (lf 860261) (lf 860261)) (node (lf 3162411) (lf 972882535489667132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3228009) (lf 891789696731021320) (lf 1089541)) (node (lf 1515687) (lf 819738698689216528) (lf 8707773020082839044132) (lf 1515687)) (node (lf 112713499443340) (lf 138551887888430) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943823) (lf 12818546696) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 138549404860432) (lf 1062957271447273480) (lf 112710479093893)) (node (lf 29140480991253) (lf 119860189937680) (lf 8560136024794692288562) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 1135020364117164084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058409375531192) (lf 1004413777510744084) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1253401) (lf 4496818228) (lf 8707745985290935238668) (lf 1253401)) (node (lf 102816351084699) (lf 9150404799263056248856) (lf 8707809066472044118084) (lf 102816351084699)) (node (lf 68725987057741) (lf 963882476215304256) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657838145) (lf 860288695306485802) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 112163608428579) (lf 7748524305053594992660) (lf 778273)) (node (lf 127008023060679) (lf 9150422815860589019164) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 945863680263340100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882795696851353733) (lf 3449251) (lf 1044916484389896200) (lf 882795696851353733)) (node (lf 1548459) (lf 918820090991050768) (lf 6936804525309719674918) (lf 1548459)) (node (lf 7583948877) (lf 1135030259721961518) (lf 7583948877) (lf 7583948877)) (node (lf 16846315699) (lf 765688908842614796) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 1008895936929988632) (lf 6936642381429482881036) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 1117005965339246608) (lf 8560136028093227171896) (lf 31339772698647)) (node (lf 66526426882073) (lf 109963377115190) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 860278799299035172) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428072601) (lf 13087146036) (lf 7305649324896429572116) (lf 119309428072601)) (node (lf 68723570810909) (lf 109961364242456) (lf 8560235117180634153034) (lf 68723570810909)) (node (lf 1827023) (lf 123152819290176) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 1062942977796333610) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 981896879892283468) (lf 7305658340891777351716) (lf 1826971)) (node (lf 127557845983430) (lf 7600977378459460927516) (lf 127557845983430) (lf 127557845983430)) (node (lf 13282196226605860044900) (lf 1117005965339525198) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 972886377539240006) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9739988966106397196292) (lf 100066497421366) (lf 1044926379994693640) (lf 9739988966106397196292)) (node (lf 15906152589) (lf 100059182432272) (lf 6936777505910978658346) (lf 15906152589)) (node (lf 133605361377491) (lf 1008908577555300404) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1004413776973873164) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 918823944650850332) (lf 738667310877016076) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 6862891440528599253016) (lf 1062950674377703480) (lf 9076653869361651826838)) (node (lf 1008925627905540248) (lf 9150512902146787754038) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007735) (lf 945860936114782244) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 100066497790006) (lf 6936741465019331723284) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 963853890657894424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 113263120351310) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 860290895269298232) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1135020366734786638) (lf 7305712384087305895972) (lf 6510092321)) (node (lf 129207314768011) (lf 981870488190664732) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266859) (lf 9298276025712291807322) (lf 8255266859) (lf 8255266859)) (node (lf 3260753) (lf 1062960575552520266) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 127558314950748) (lf 1335429)) (node (lf 1351813) (lf 1117015863829921888) (lf 7453367401470543560740) (lf 1351813)) (node (lf 7315628109) (lf 102262098051118) (lf 7315628109) (lf 7315628109)) (node (lf 13429788193594314358860) (lf 107764957872136) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1155085) (lf 112163272884240) (lf 101161244229640) (lf 1155085)) (node (lf 837769598262853778) (lf 1116994970222805008) (lf 1044928579018391594) (lf 837769598262853778)) (node (lf 5973254165) (lf 138551887888436) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955258445145505848) (lf 860285395295158292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659591) (lf 119857706909742) (lf 8707691942095406694412) (lf 5838659591)) (node (lf 67624059232307) (lf 918817891967991832) (lf 972880879779774524) (lf 67624059232307)) (node (lf 53332555817037) (lf 8265105217603160948794) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 891817740720455718) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 13423108160) (lf 7231970434992514236436) (lf 103914386186389)) (node (lf 918844288368394372) (lf 927827290380206108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 9150512914241415659596) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 122608163717180) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 1044912086343319560) (lf 4630585349)) (node (lf 1908901) (lf 927825091356721168) (lf 8707809048879858073636) (lf 1908901)) (node (lf 129756131000460) (lf 1008919572671741998) (lf 129756131000460) (lf 129756131000460)) (node (lf 70926084186217) (lf 127550328922120) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 878301993096364056) (lf 1062958370958917640) (lf 1171471)) (node (lf 33538930286613) (lf 138551887888400) (lf 8560172053591711318066) (lf 33538930286613)) (node (lf 135804116066455) (lf 1117010363385823284) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 972882532805312532) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846089) (lf 112163272884276) (lf 8560235083095773691916) (lf 48932092846089)) (node (lf 9224227824150619963546) (lf 918817891968090136) (lf 1044942872669552708) (lf 9224227824150619963546)) (node (lf 6241755165) (lf 1135019264605519936) (lf 6241755165) (lf 6241755165)) (node (lf 141304157634784) (lf 882798991828877354) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 188431) (lf 117661167542358) (lf 7969939277134040809492) (lf 188431)) (node (lf 8486466157489772093634) (lf 927827290380304412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 9298276018015710412876) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 107758515617860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 801730896981164040) (lf 4764803079)) (node (lf 11476967565) (lf 85769423388688) (lf 7305757421183091310630) (lf 11476967565)) (node (lf 7583948817) (lf 837769590141796404) (lf 7583948817) (lf 7583948817)) (node (lf 1024115) (lf 1004400582834143244) (lf 1024115) (lf 1024115))) (node (node (lf 3422740499) (lf 83570400452632) (lf 8559955859918876213260) (lf 3422740499)) (node (lf 65424633258007) (lf 1117010363385823248) (lf 7969876246530466807864) (lf 65424633258007)) (node (lf 66526963769369) (lf 100063074844726) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389369917) (lf 860285396368900132) (lf 8389369917) (lf 8389369917))) (node (node (lf 972878684850667668) (lf 138551552344116) (lf 738671708923527188) (lf 972878684850667668)) (node (lf 139100906021021) (lf 7896125281440327368728) (lf 8707908148962381332554) (lf 139100906021021)) (node (lf 141302345441441) (lf 138546787516480) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 882810542271004722) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 112161125695564) (lf 8707610890496253411364) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 918820093407363100) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1621361844068098148) (lf 9150566962934502342742) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162439) (lf 1044943978019749958) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496839159812) (lf 10939662403) (lf 1044928579017981960) (lf 1188963496839159812)) (node (lf 61026049810471) (lf 112155286732816) (lf 7969822195638356869162) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 13422297140) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 972854491702034444) (lf 7986798647) (lf 7986798647))) (node (node (lf 3556974613) (lf 981874339434151964) (lf 6936723446222775697420) (lf 3556974613)) (node (lf 31339772813337) (lf 7600761203478323494936) (lf 882808887232200764) (lf 31339772813337)) (node (lf 1117015867454455960) (lf 9298276005921082507318) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 974959) (lf 105014367060004) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 1135014320695902262) (lf 8707628896098669903892) (lf 14698111123)) (node (lf 565315) (lf 9298140881439586730008) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1008923977697722454) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1004411580903374904) (lf 3490079) (lf 3490079))) (node (node (lf 123156108116120) (lf 1008923977362178134) (lf 8707664933691781955620) (lf 123156108116120)) (node (lf 8634058123378647646346) (lf 9298167905236374257692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 107764958093380) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 1004421478253002834) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1062977068226936936) (lf 1335431)) (node (lf 56628540203047) (lf 136350381572208) (lf 8560172045895129923620) (lf 56628540203047)) (node (lf 51132458639373) (lf 123151745286190) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 108858027065352) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797105876965343236) (lf 117660831105040) (lf 945859281344233480) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 113254932676624) (lf 828760194145517618) (lf 8929061901273685835922)) (node (lf 761877) (lf 1008918473160097844) (lf 761877) (lf 761877)) (node (lf 141303956185273) (lf 882810540257738772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282175639) (lf 138549404860462) (lf 7969840193544191967244) (lf 12282175639)) (node (lf 67623924883483) (lf 83570400329752) (lf 8707908141265799938108) (lf 67623924883483)) (node (lf 8389369947) (lf 1135009369001164858) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 972882534013272102) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 119857706909760) (lf 846758099980615700) (lf 6936696433977169445004)) (node (lf 1630279) (lf 1116978477548339228) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 963882477960216652) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 1062952873400983612) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 765693303332175880) (lf 2483200005)) (node (lf 32438747488267) (lf 83570400100368) (lf 1044925280483508260) (lf 32438747488267)) (node (lf 113813078204559) (lf 1008923970718318638) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 860268902083624972) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 109962102767640) (lf 115454895603720) (lf 3154239495)) (node (lf 3825639445) (lf 1008918473160097808) (lf 909824987438334002) (lf 3825639445)) (node (lf 9076798002144061472918) (lf 1117012562409111604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 81370236551188) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252196339615170568) (lf 119859854393396) (lf 1062926485121892364) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 83570400428056) (lf 909835982554611782) (lf 35738222026781)) (node (lf 1826911) (lf 113257214492736) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1004418177033715754) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 13423108208) (lf 972858889547218964) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1134992876326354972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 9150548944137946316878) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1062957277017636932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 891802890870751240) (lf 13355835527)) (node (lf 1548453) (lf 102258474074128) (lf 8707709970787567370278) (lf 1548453)) (node (lf 7584096273) (lf 1008906378532012084) (lf 7584096273) (lf 7584096273)) (node (lf 991333) (lf 882810539720867852) (lf 991333) (lf 991333))) (node (node (lf 10403094675) (lf 1134996726496591896) (lf 6567779557548658819084) (lf 10403094675)) (node (lf 101717107957927) (lf 1135026961187029008) (lf 7969885253729721565240) (lf 101717107957927)) (node (lf 136903762043081) (lf 1008916279908368438) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153060609606910140) (lf 882810541331480612) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1946378259) (lf 107214598045750) (lf 6567788569145960087572) (lf 1946378259)) (node (lf 532543) (lf 7896134288639582126104) (lf 1062964968028864594) (lf 532543)) (node (lf 140752589668512) (lf 981896882375311436) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408145) (lf 945860937054306354) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 1135019267223158860) (lf 7231889378995314442276) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 8043708243428550230044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 9298167937122211463254) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342663) (lf 945866978798223434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885902347) (lf 89620666875920) (lf 882803388063301640) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 123151745187856) (lf 8560136020396645777450) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 119852807749684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1044940126306500620) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 89620667564060) (lf 6789203536828359393292) (lf 86321931657349)) (node (lf 66524279136281) (lf 9150287705672744402968) (lf 7748524327043827548220) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 1008908577555349562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105595) (lf 1044925280483532836) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 918841538850160698) (lf 7305712375291212873748) (lf 1286173)) (node (lf 1614019) (lf 1116976278525575192) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1008926176720978010) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1062950674377728056) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 1117010368419266646) (lf 7969822192339821985828) (lf 352291)) (node (lf 6241755211) (lf 100059182432302) (lf 6241755211) (lf 6241755211)) (node (lf 16846250187) (lf 105013292728328) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 1044957723190165586) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123c99554818e4e1514a3f84691006201442f885b102a1feca1881ad09591dce39384d10a5a51d40f1881f031a1f2c3b9546d83de51b2a3fc16b0d7a11a4281547d8d8a0ccaa3dc4d1098e351aa3cc54d0a9213b25b6c4d509a2131c5b6547786d2047c174484d909e2132a3ac54103c614b42aa54738e021c2436e447b8ca211eaa38c16f014e067aa37c54d0d0e0ebc25f447b81da11eaa36c5410e5e15549fa8370a8d7059423485008abb152427381f50e66157219ac367066951a60df81c902a11e563de8794a8cf071c0ea8150873b01341ce546581c611f2a31c54b0a9a11da2e1c5c70b861c6a145c201051551860f88150a8bf0e14071847aa8bb1b1419a545b870a11eaa2cc5b100ae174ca2bc07328ab20c43a8c8130ea1514e05c827ca8a316d432282d50ad608843a48828866f0d9c19b544f86ce1b1419b544d82e20692a25c5910ba551260ff807b048944ce26784cd1b11102e899840b2256101c89f440ba266102c202912e8817102c899d13322621074893544788321054201932498c717b40ff807b284e09143c7875496232c94588944718b20c1c631544785f60bfc6424b11964a2c8458882fd1625511638486ff0d59510e09084bc8fcf0dec2f887e7287951062068409267150fe0df81c902a550f60ff808104891f4e40987d2a87706fc0e48158a87307cca1bc70d0dfe157a85fd0bf091642b281cc41d083e40e2a1ac49f091e42faa19c0fb031950c62688554a85f18ac1b280b904f550b6391836e8dcf02cc05386e700ba00b2a15c3770826165c1c55429882a033455f542780f64fb2a12c5950daa1852a11c5990bda07fc03d93e7048650863c7877aa83f501c398871aa83b0e042a7854d077d1e8642a87a082b716742ca922082af055c0e0815aa83703b423f42db86c60b6aa0cc037071601bca0bc7430f9d4fa61af93e8a82b00dc1c54293805a4e5414982eca82702241f9541182e605bc1f9540f88be114c55c540d8f7e1e5e42f8796a817205c3b7c85b0edd50260908158a80f1b0435f85888bf717ec319540581120fd2a01c6c30dc550060b28504a7ff02241fb53fd86b21b929fac7c71037207440d53e983de0dca9eac6bd02d60c8a9e6c04b073106a632880ed0535069e0d381bf035120e62b593e90c29084e2c98212905b08443a6c0710e8f1df43a1c8570e991cfe3a1873f25d6168c96b85a125da104c39f92eb0f061d1c3e985a325ae16941bb91ff0086162c1c547438e7e4bac2d192d70b4a4f348ff46af83f61dec41582130cc6174a355c6af0e021aaa39fd0950e7e00dc01a93d525ad1cfe2c593f525ae16ac2d391ff25da084431c858b0efa1dfc39f8743105a20e42e885d70ace4fee32d860ea7f3084430993f7a7ae1dfa3fcd3a50c191d963fc885f0ec94fd624d92e8a7e708449f8c77f0e861d649f653ef8da6108c30a53ed8062106c066809ea7d709a488953e9906a2154410420f83f6083a9f3c1fb007608529f2c5eb0c214f8e0fd93e1858608529efc5ed0c214f7612f92caa7b70e2c30a93d98fa24f5e4258838a7ab16ac8ff53d38c7217429e6c04327994f463e98747279f1e0c10853cd8b1608423f0c68b02560bb239dc7e10e761dec10853cb8fc221543e653c98fa21d0c41c93c78c7218429e2c64f0d9e0a729e1c59d058e08529e0c68b025612f29dfc047073121463b4881d10a1042e361850e820b042c00a81048ac315242b053b58802001234cc6990d3a1c6a30bc3832769184e30b85650c254ef62f5840b0c294ed6300809307e90e6e1bf83c707354ec63668332a74b159c2e8536f81be03740ec4787a76a1e1a3c6c5b127624eaa1cbc37f072d1b9e0ca8199014e076406e878c8dcb1b9437f86e68f1b081405a802d032a06649b74005800a000c9d244478a9e111a3a4c7490f194eee3c587dd90261f729dcc8550fc14ede1bf839c8faf1cec3eb53b590aa20aa3c7c8550f1d4ece0118108a7631f742e9874710614ebe3ec87e2a75b04840ec53ab800a00049d4c5b107494e9e39f882c8fb31cfc3ec53a58bd60f6a3d1c37f07351e263c488570f451f9e1ed87e70f254e8e30a87e110aa20d29d0c8570f114e7e07081088fcf1d1c3f3539d90aa1e1a3d2c7a50f23212c3c8539b8b66174a9ccc0e302111d864228760a72f0494094802ca72b049c091802c8237047408d802c99b31b0c0b9850e9683152c1f0844686e30d7c1b84b2f81c20a6a592cb2f16820c1417c8b2496832cbc66c82f716812cbe18182f506022cba9c9c4d309a22dc62628b70a5c707040e481a4a5a74b4c96c840925c54b4e206841f25a54e465ae8daf099a36829c7c1f1271b047c0ac538b82de05cc1fb538988424bc29c3c1c3039606929c2c2c324014df69be9125083e4c729bec421083a4482108c1fb04214dee10285790522089a9bcd37b26fa4de29c1d1010562438a9bdc2b926f54e0623489cca6ff1c1c37f817106694df615382bd23d54de69bc937b855a0b0c8f45379a3f20ac494d5377a59e18e496853759ac2117c55453739b0e116c559537180ba4dbe03081d8a6db0c2408f8156a6d74dac26884c71ba94dae6f384c51bad4da60239368892301140844483890612448dc403980724dac0188035218d4dae01c903b0076408a01cc033007200fc8125369884e0e729b3c1ef06dd) (ReplayFast.packedGroup 6 0x5022a50ca8329a6530c0f9855f190a0d7c3998ccd0dfe156c664833b08ae07ac64a8cad294e528426c87bf164232dc2a2811129860d4c63994bf0e8a02e460654bf82ba05aca5f54ed8e665322a75c1732979534e66494eb1989530e6648a83298653b46628733173e0cec0ef845d08ae32546518cad0ab2157426184d91642321465b94a901ea04443e187c70ece1dc409d80cd031205940b18cbf18e61b0ca6954efa74e20daa76ccc929d7117c54154e9808e0e5aa73c7850fa953960e88150a9c71af41ea8504a9c307d42b054dfa72a0bbaa61cccd173e0cec1338265190a2a0c66494a90f8e1ef422e8457194632b4a618432a9bb1b3c28953a98cf20464257462d8d6a058c1b085330e42078c2a08815102e1ebc3b78849064a0c8c0c6818f0db64ea403d85ed0c86034c04c8611106a1e3c3d0882104860a2c33b862d1049536e08f82eca9b30f4c21954d7808a02d2a6ac6c902ea0a5419c476d90061db2a69c3e102fa1442422c3d307c2211465f54d1838607440a954cf823e0bbaa66c5a70729532e3918370a99307cc2af54c782e61442a62c5c90779530e1e983e1197e53060b285270d661412a5fccbf297b0f8428854bba94a52e69fb8614a96f0f9404a54b587c252ce0be86cf0a2152c61d48444a95f03d40c654ad8752112438884bea95704ec3b5880ca9530784a53c72d06e152063978370a817502c0c7547f84ce099421b48478f92211aa35c1f509ce15823b4c7690f8d514e0b286b328a311a428154418d66140aa18c1d102b11e563ca8778a85b044409e5419801e1ddaa0ac1bd104d50061e184bea7df0ea425f48458d6621129f1c7210a66125a9edc0ed0ca20a729e1c011003a04229d4c5950db51b9e02286e68d5f166c357429386d20a4a1bbc37727b54d9e336948090cf07f4a28486586ee5062431c035105921862a1946a90bf1c9ca18485b8b2a4fba42cc54328fd215e20794408fcf02043f3485586ca514a427c35f2859212e1bb9414908b150ca00481d86f24ea2409c03f2785202e2ce93e2842707ec109420d83f608321b9c35f06e509ee1b2827a848b07fc122424383fe090a1efc37b07bd0e861bc83a0874f0de41d342dd86c60b72110c1fd044109f61b2827c84f30d9413c43db86f60f6a13fc36504fd08560fd8214851f0804147428d84020a323e5c35f26cd0dbe1af836e86db0d7c1b6436b86be0daa1c5c37707150e8e1bc83a2874b0de41d2446d86fa11b2280c5430a0114162a1850489ff150c27f47758f961dd23e4c7cb0f911ee63e587b88ed71f2c3b541bd903a06f23b8c81d0ee11ef640e880a8ec720743b14769903a1da23c2c7bd0f091d763de875c8ea71ef43a9400f9026003a3f8c8130fe11d6e409875a8f3b21143ce47f7909e1fda3d4c84f0f511ff642787fc9093216c42c480590b620123d8c85b0f61209642f88248e8b217c3a2480390be200a3d7c85f0f5d1eae42f87aa90832104424480f9082203a3ddc8410f751fb642587ec8fcb212c3f2475990961d623f5c8570fd5208642a88208e73215439c47f590aa1fd237ec8630df9217643386fc9053218437e482790ca1bf2412c85d0df915ae412856a9047208c2b54821904215aa3bcc8290ad51dde413856a837b1ddc0de47758ef206f23a2c7750379003e3a2800e8e831d04007473d8e7a003a39cc739001d4f860fd859527c1155602593b6864f0d84193432186c20c82191c36106450c961b083248a07150c28144a98a8a12a2256c545095912ae2a284aa895f151425743d986f60f621eec37b07b90f5e1bd83d6892f15042aa4483892e120aa48c1ef292151f61b3947c8217152c085439d86fe0e72a21c54d288551761b3945ca8cb0e14a3253e98e5e4fa2a1ec5f1287950461c19410a8270e0ca09541b8ca2506a9ffc38327fd52962cc93e6a78b08249e253d586c24f52a02c38328094f361bf93cca77f0dfc9df439b8b460e6a9d8c3672761112e2a7844aa6d30e0c9b4439986fe0e62285c54b0a150e561bf839487f30e0c1fc43f387060fca1f8c38307e12cbe1048b2e888b153c22244438a9e110a224c54f08910bae1b482ea85df0da417742f186d20bc223bc38508ed0ce61b3833886670d9c199433186ce0cc2113c205044d0a5e10482968537082414d447f870a11fa23cc38508f10ef61c083bc8983153426044bf8a9a12fa25ec54d09790ba61b482e885db0da4176429f84120a7a14cc20905310a76104829c8497081c12543bf87020efa1ddc38107750ede1c083b687730e041dc43f587060fd21fbc38307ed11f61c2847c8973153425c44bb8a9a12ea289c54b0a25143e2a5850e8a1b152c28645118a9614429c5c3832715156e2a4855a8ab315242ac455f8a92157aa4ac3812929524e1869492a8c70e14a3153c18a9a4f020d4c20903511f861b487e0a94704f440c8767909e1d9aa50c4c309ce3314a4fc52b28d952760cb81d88fff20743ff47ad909e1eb2a4dc6cf197d52660b8819e8b8f171c2df86a6a92f07d42738158a92b01942e483bea9270da4340811f05d952462a0872f0aa9503e22c940ea91f1cbc269852d01ea51d4a059484a917522c2428499092a4692a46c33f290d522ea45848f0916469aa45d1b709424ca2a44c6c30dc111ee1c2847aa90f14b4a36548583c20cfc0b1818ca907)) (q (ReplayFast.packedGroup 6 0x56f63ad80a2ab7716c41d055b9819a01c2ad7c0810be20f72ad0c42b276d567e1e383949e4f0f1c791c5a307293c7e1b383691e1f03b4328829e9e1317dc3124f078b460f1c9df4ecf808e4eda1cdc04b0735382e1068f13013d2e3e215839884d709ac5c78ecf1c1600c4ad0426bab5e2e3c767959f04d60da41b3951d1e121c3c38386051e3e3c3c36f82ad0daa321c5d08e49867e31d2135cb8f1d9e567c1b483672a3a3c247938f07171e3b3c0bf85ed2b7209ac7248f2300f6108c42d9501014556e6302870f06ce1c1c78786df2b6f0ab436a831518e9569603d80a2ab4309847244f298bda5122793cb8f049a3b3a78fcb8f04be3b3a5c7d5a11e120ac45c74f138eb21dfa785c447077d2e3e7858239171e3c4c24d8f229e2f116422e8a7e971f382c5c78f292b4a3c9c2c98f0b0e0e07141b4803504261e0c3be8751274e3a3c3468311025e01cc02b8f1707823c7c2b0863909a2330a747c6390bad2e3e747804b008e2e3a747ce0b0b4e1c3c38381c5039a4edc21584251e4639242af8511019a29fc28a8a7c971f2e3c1338f0e971f3a3c72495a11e120d9c0e281cd067606040cf8b8f062a094c78355b5833e0604ad9cb91171e0d045d055b18d1a0c42ad2d5a50f46012cad755a58b4e5692ad7ce8f093e3c8aad6c5b100ae0e9aad2cf291e4e18e46494f0b841656947858f13047656760e981c52b3a0f1c0ac559d8b46074c0e2959c9e1756940e981c51e16054278dc5b128953c2e10595a52b4e382ca99812f1e363c2aad5c4b128bd3c6eac1848b00a2015c78d8f1709620f142de83bcab4f074c0e28158ab4b3c2cad295a6ab53038c08355a586d22c442f295a4ab4f082c11d55a586d2568e62d8b1505f631daad0c36706d206a4a8e8f1b091e3a3aacfc2631e5156763d1804b02a155a62679568ab370d8435a8824ab33566463b834118d156661a2834b19f1565e1a081190cf20a0c17a82db109e1eac3df55958f922172ac9d5932b2a35b422b8ab0ab2b117c2298aaaab272acc6b784551b0d564623984c0ab1f11a41ea851d269953f632794fcab1b1ad436d558b807e0832ac4c1c90a25561e0908152ab0b02340418430ab0700d42ce82bd2b0301cc3a38214aaff17341e5557d82fa1b3c287557b8e6a1aa2abcc7352ad555de0fa95758e66157aab9c1630d6a0c8aab8c355289d55be39986232adb0d54371556b83e61582ab4c1110cda12b23d8c7b11051559e3c28778a817078c0b2851b2816125a899cb4d226635daab2c4d116a1558e0c2818721a5558609584c0aabf1464580555daaba35ec26b8b48aabb132c2668b5082db05b40cf555b8816215c992842126a9556626b9390aaaf03ac07381d8aaab14bc298851717e1554e087811119cd5546aa88ae3089a2b3aaa8c45b08a2372aaa7c36702e20762aa6c171066d552e55a8d8d08ae35c2aa4c52b2a8f134ca365507a6f6541aaa2d5451be22b9c22a8dceaa8b551422f84571b9555165718453159d52de06194b6a9870464a61554388be3622aa0c19b26dd54fea8e9378aa7b012c083550586ae5412a40c1ef290154eea9d8ae315ce1164561545d82e25172a9cd4ed2a7254d4a9dd53b08b6117c6d9553b9be211746d75539a9da2b8c57384592a6a2b0aa9bc2f5151954d61ac87998c461b92193d42f0f320c9aa99c14d047554c60f9944caa5f07aca17872d0f2e1efc1b9543382ca1484a195527aa4e05dc14b552d80aa0882a95c1d105e1549e0d49527053154a607981dd0319549e327850e8247048c174552581660d4ca26552385d21a1414e552185064f52a8fc283064554760708296aa3704ac25f5519824212faa7ac38507061432a61c67905b50fa61f4817b0a2152f61f0949aa943046433c9414a9371bfc38194398a2233360e5844699931dc43db47998f621e62662c21b10a932fe0a68104996f04849f74cad83961442651d3a71045325604f8c858eba1f52639d3a70f9d2a0e38786e292a3134ca4848459506254466488452942117422f8ca3198a07cca768ccd190a0d0463980b3289925466648a83108a52844a8845d08be115c6518cc5192a32b40f994ed2872157c2ad8ccd0e3a13646428cb703d60dc43e387bd29d632fc35984690a3e4c4428188592836057419a8c72981b1b341248336973f467425092f496431d9c3e18372908b2a0c4229519150632146648b9f2942254422f8457198a325465687330abe15642ae81bf09b22c840828cb701ea303465f852108d2467c8dc833f283651746394c0d8d8652f2422ca83199a54645418cc9173e32140f094cb0f8e1dc43de8457195a303404b8539069a0784422818f29ea0594a61949b18e530365cf853908ae32b41fd8b9f190a0784a6587bf0f2e1f1c3de8723069a5284422930908663034302942f29e21ad43f35519994611746645517875a1112a8ac1730349544e3fe8818aa23136423b550f900a205aa86c371031e542e3b887c68a0b1f9c282550982da05bc01654c382ba0594a61550785ca0a6aa82c171289d540e38087090dc554063ae883ea9ff1a0c38d54fd8c961c6aa7dc5d329f34e9c3be54f78d9a0cdaa7ac163067e063aa65c34d299518b61a3862ca75b15349d654f38e4653c61b886db10921f02a69c0ff01fa00b2a50ccc92942328c22e8a82a987144465f54bf89ba) (q (ReplayFast.packedGroup 6 0x3bacb00c5eb2bff16342d886390ba253bc30855f9abf257f41298ed2abfb08a413555f984d608a4afc481d88762072afdcdfb00ae3992afcd5f320162ae41fd826b2ba23bf47728edf1c8a109403d8eeb087617c41ed87e30fb2207402b8e04abef0fec213842b1dd63c042f5843b01022074afad3af07b557ce805826b2be608a477e55f38b222ae41fd826b2ba20e2c3e793a70faa1d4c3e687d704523b947028f5f80ae16c47af55d5807e57546ff55f18da60ddaae5c6d92b953bbe18a8f34957309ac1188ab89d4b010c7524ed78afe092a06ac0d301aa3b5c78f8eeeabdf01ec03e8f351e7a3e9aaf4c2bd04292ae61358229157138ae01b87d50f9e1d4c9d3807305fe512a55ccab91c56579eaf385930b223b7aaf3cfbb0b3e3bf2715cab91c5609aa7e6c5770c493f2621d83a49eeb214409e4f1b879613ca752c0371c0938ae7a98e2b1dbe3bf41b48f1b108a1a3c3488ef31db20c440a684a11d1138ae7a995d10e0e0da438a8e2b1fae3e840218f750d1a1a9435382150efa4e9ca25848b094216bc7e48ea5044e038c0a68011020d3dd6ae88369108a1a3c3488fcd1eea0c440a684a11d4938aeaf38e2b1e3657a402182150f061d4409795ef1c6957a61b48b1106223dea78dc7070e2a08bc3534e2babd238ac34680431e360852715c04306d20c44422812f042a1e0c3a895ef0d1e1284715814d1bfd57be02b8072abd316c402187070e2a1a9c42295e900ae08543bd87830efa1f5c3e993a7074a0e2c22785d0abd31a4470955e79f76385c2d88369006a015c10a87830efa1d449d380730ba604bc3468b1106223dca7a9d5e72bd23d4caf655b1825e56c2af6c49b1ded57ae008801d020d3d4eaf382b1057a08bc7a955e99dbe0ac47ab4f1b8efa4e9c78d55e786ce0da414c82970af2579600e8226810f021c12555e180f6027aac5c7830fa60e2aaacd3d107153d9e108877b0f061df43eb8751274e3d7e40e807108ae17427adc78504211d2e01a85b100ae0da43a5877b105601cc10985d3025e0c1434683111ef93cf61b38f2d8c02024c1254ab984d657441b38369157215b42c5856f0ae216ac2d185a7044e014400d801d04960a7caac836706d20a7c1258f3d1eb63b5c7b38f2d1ed60de42d881fb006a17b4108877b0fae20841d386411ebd3cf61b3824b0e32075caf08f3d1dfa407c7a48035056217b4224821507ea1dec7f593b90876020420083da9e7b0de4321820106ce092c2d895e50fae2084ac5881d1e9a10e42f583f51e7957963bd882b0ba2579431c8f00abcb00d41588212ab1716c41bc958aabc30d9c125871903ae3f5c7728fd91e7618e401a82b10bda112410983f50efe3f149eb95d788021842ac5c7d7104220742f885ed08720fd47f755599c72387471a8e051c1e38442f683790b6207ec32182b110421dec1074ca39946174a713d4f90ba1339e2f68820957309ac55c8ce70e2a57440e984c3097e0da49db8011002a012c1138dff0af2516c2438e26a7234e446ce955916ad402e118826a99cf2ae413583691c56339c2df83c7044e00441cc4ce784d6074c0e2900b157209acac5822f0e0e1c5471a8e130d4e574470e81d70e3211241b38369164a0e749db8e050022004c0178047044e084c6fd85770ef60fd412593b91c46383c21d807d157b17c41ed4ab9ab1609ac6738abd1571575601a80331d113d7600a93b6957357440e983670e32075c38381c506d21c5422485612baa4f349df839902a600440098015005e013411385770af216fc12583f5053e575c7ae822f0d5a4e4455c8fccabab5744af05391894a4e4426584cf16b12af613595d10e32075c1b48449157a4edc0088013044e15dc1fa4abd84d657440eb8719072a11241e38ce7094a562c3878367039a0da41ce93b70022004c00a802f0096011c11385770af2092c14f945b2baa144c7ae8ab91f9203342348abc99cf09ac67381d3038a402e9db804b045e0542673cce72b1609acae883670e32075c1b4839d276e0e540088013002a00bc0258047078e089c22485770af20fd4125829f2baa3d7480584df045e2c440eb871908923dd455cc0cd08762ae2805c0cd1575339e135836919ce16fc1138d0f80224eda673d58b0e2a09acae881d3097e343c5ab8ce720163f342d88057074e1f7c3c2839d276e3bcc017804b042603dc75b4ce784d6343c1b3836919ce4edc0088015044e15e414f4d0f83a607142aa815299cf0da4ac5871504d657440e984bf19ce0d9c6878b5702664edc0258e970506326aac5d58b04d5578e2c994fb0425578611883ceabbf133c26b8ad2abbb2b5c52084cd15c51d1e3a38210abb71f6439e55d9945e0bf451855d786ce092c73f8e3f1cca394c6fd8e452baa0abc02b83f5042610e43bd87d710393d7e252945b1ebd562eae883670e32075c1b48449073a4edc1ca801100260054017804b008e089c2bb85790bba092c1fa829f2baa100c7aeceab1f8a3cf47118eeb1eba0de40ff807b00ae0abc06995d32b15575673f8e3f1cca394c7358dfb1c8a39341bc8201055e034c02b80810426574e0078782aba30da4ae7c5c900ca089aae6c5f727fd572e2cc821527ee4ef2ae4c01b0169571e308883f0f0a083aae2c77b0f061dfc9dc875b27ae0f6c04f84570c21570ea85818cab8304dc03955bf8f06) (ReplayFast.packedGroup 6 0x3ca2ae2c07d0bd65712a10c5bd07754f3e3ad93cea78f39941d351778d86142a79dc59304211fd62fb83f488db18041fb43918b1a3faca7c82108017011c026804b005e005400980110b4e0e4c1c885a3091e002a1d3c41b278d0ca620d86391ac50b7e03e840f013d002e2b8858b0016471c8ac904f21ae5084a5287830ea21d6c79d90d680170df400590512076408c3208329294a1dfc3be93d7274e575a005c5710ade162c2b695d105be0e9c2b7858b22ee45441fb83f509f210e4320856d08da575c41a800b107911b621c882b1062002e3eb87f50eb657dc8a783bd094a002c23655d78b16106c31c86130cb6175a9f9c1730a2545de10887830eb620b44d7c00727d911ae27b867f09dd0e9e8ad91b50c8208441fb83f50ef61e0c27c84390fae1fd43a895f723620ef4252846d019a002403842df874e456c32082110ef61e8423585670be245dc16f91830562036c146831304950b7e8ad82110efa4e9c3bd939d05be57cc165829a85bf174c8b48691232a0b7c113446b84221dec9dc81fb0c8201f41be88210b6246c41dd843908060f6a1d3d3f3074e4ee441a903c874f103c2f5807d06fa1e541ee843908d211ac1dd914f0b62015c1d389af2bb54fce03e93f2aba3122486a503d8bd618e4aeb479580fa17acae8432983f615c42c582b105860af4820904520860a6c14e82df06260ca481e903f0b6617b43ca8f28abef16c402b83a484d716c413555f38b6654b2af6c5b10ba5574620783daa8430ac4161918123420a74189832922ea17b410894212891002e00593ecab9b10841c555618d165582a86c03b006a40b20bcc24702f20cc27c9c0db05520a347c982149ec74e843be4e3f8b3e010c10a4087810e38fc7b14f938f421dea7b1c2651cbd38fe04382651c7d3cf62038e829d570784a864e9b8b3e010c1084087810e3e0c74e849d1f25021e0438e5f1c7f128471f4e9784b607f41b3821f043a1de439c85e900f2092a043d58b1d62021c7588f570552096c1b3836904a23cd418a8c57059a3dcc13482391f7e57347dd4e93826601ca40ec00b0519021e0438e97093a3d8a043c2a91d3612842cf80431d263cf440e80871d563b242f48407042a1dfc9eb94249d370aa412d836706d20c5462b82cd09423a6c11c82691d863b24ae6c63918e1214e3e488529a33346468d851b1761562eaf68edea7ef2ae423e4b8d86ce0da462b8c59067e2e329f8c2351cb13ac67e48fc509423ac27ecc5790ae2179a758cf1f09163ac27e4cfc51d3e3c7c2478fac9f8b0d9c1b4951c810f0d9c0434f5384b6086c11d4ab9802a008c05a485b8852573240ec3670bf2021a3a5c5b30efa4e9c9e9473b8bda216a2b2d3f70c2109ae02b8fc884b7096c2b285930e7609ac108877d274e3fac7a98ab9103a109c215874b1c7109ae7a98ab9103a109c215873b04b615942c983fb04d657447ec8fc50c7217ac805c6111ccb3d6c41f481d903a1cec12d85650b2608443be93a71cca3fae2d893d29ccb096c39d85650b2609ac10887830eb61d4440e95d11c3a399479dd3ed019a001c038481d903a1cec12d85650b2609acae88e831fb23fac71c4e4d8f061d44adc481d9ea62ae413582531c9a109439d825b0aca164c1fd95d104ce08443bd87830fae1d6c79d8e652bf620747354f3babc256940668e2f030e3852726c73b04b615942c9826b2ba2393479d8e0f1fd7015c416c0cd10593f5e03894550ba11d2e2b2825b0b2609acae88fd90e963fbc2d8805708761f5c1d24fa18eea2004ab44f678d2a174a7a9c73b1ea6385c2b2826b2ba23e842d8825b0b26015c7b34f538e76096c2b285930422096c2b2859315720fecac5473b84b6010c01d80351bf6385c55c842b04b600d401d80430aca2ae413595d11c2e37ec70e8e39084e34547114565a01609ac12d820b157238d401a856527e21cec80f842b1ea51cee8058e350aca4fc439d8fbb2be61f543c295f704b51cee80593ab0aca4fc413595d11fae38d412d803515720fec2138feb087657e47a480810e760f6aafcc2510ac91cee39d825aa7e3096c105900b1572579c2cc842b203d15968058e351cfe4fc480f95f90aca57f2afcd00b27e2407c12d8e35006a082c55c826b2bf2094c7a485f11fd610947a9cf531f760854a7395f2abfb402c13595d11fae015c12d820b15720fec2b195e7084a3fac21d807d2bea0e92afcd00b27e2407c73f825b1c6a00d4108900b04d657447eb8ab907f61dec3c193b90fa657cc7dd84251fd610ec03e83daabe7096c01a8ab907f60e2a9f8d00b1cfe38d4af98feb00fa4fc412d85992bef00d410855f3a016096c73f85991c6a00d479e8f49042201ec9f853af8eb64fb29d5c5ed0bd63d2479e8fea84b757e4afe825a9a2b10ec9da93af2755096eb0195f30002402c55c826b2ba20d9c38c81d71dfa3b947528edf2bee109c76984491dd6096c31c843b01663b6c68a8d3f067e2f8ab01d5f3157257f4afc8ea52c1157e6af995fd1c8a00c470255f3957209acaf995f92c0608a4b04cedf08563c02b01c26b045257e4af9900b15720fec13595d11dfa3b9476f84272c0557e613582292bf1581e7268f3d1cd558162d885d0abf357e47808ab907f6402c77e826b2ba23b94b028ed32bff17b4aff5605a0163bf413595d11dca2ae41fd8f3d2c07)))) (q (q (ReplayFast.packedGroup 6 0x383407881550b6216cc7908e8d026a1c4c2e687050d5a1a542a48b7b0a9a2dc2710c54d0a9e3c74a4a8fca9c1b16cc2d88e8d1c1a3a64b0b85630b5e17343488ea301a209b47258e291d2a00d409782151d1e1e0c72687512b42388478a848b1f953a8e38287130b9a1a9c2a4854d01e2519c2784e999d32519c74a4e9983aa1c4c17685b30b62158c2d785cd01e209b47148e95025e383401a82150f061d447108f1900e601441134e21a83a01440394e0d8a9a153c71094951c193a3e2b182150efa4e9c7474e958b9a1c142a4854d0e261a9c2784e8d8a9a153c7bb94951e19392e2a6854f1c95397601a80551caf1d1c0394e4381c201140834e298a9a153c7144e098796525411d4b8f8ea61f7a42dc3fd1fd1101601a80552b01080613680d11d8e390c74682011d9a164cad08ea300864f442a5885b1d5e0e2c2028ec08ad7169c0238b8e84033b1c1368e8d0b260344721854b0a9e395c1008eaf282638f41fd8ea31d82010caf8420184da3a340fd8ec70b26395c1008e0906f6208c9d384010c7215ac2e74e578bd617b4757961b1d29394602387a29c7b152c2a784272825386e9e4838a8ad715ac9eb865b0c1938262a6854b0c82190c75995fb1d31380e2d888389a330f043d14ce783fe1634673426d8e1a1c14131961d04c6034413682611cfa3a1c36c825f1cb909b613680d10e1a07542a481c7039e1c4c2a58261049a097c73e83371ca2069472e8d19062a395ca8e82352c251cee18083a7827a1da41b7437da7a62fea136c0d104c2390a068cec70a96153c068961b1c7a0df4afc85f707f610941fc80791c360e9c76a8f471e7209b47958f330faa1d7439d43a7874e098c70443a7abf210941fd80971d8e15240e381cf0a9e0e9c3ae87d51e563b8c7dc826d019a3e1c0d2818714a32954528845314ad0e9e06683a68e77061c05143a7abf20fecaf0437d874e0344b0d8e9506fa3b0439d883d0eb6509c70143a786fa0e9c0684c7398e6512a1d3c70d0e0a1b741d343f189123e5a1d3d6031d8e586c1f885ed0b1a18e41d38837274e17442eb96370da6198c66543f19e7e12247a3437d9d8e163c76380d11d9a580c801961b1ea239342a5854f1da20fc42f496191f8600f41be87cd082a0e2a1bec1ff06f93b467d283fb1d8e03447668e3d1e0a580c801961b1ea207fc0248e4d0a96153c774882b10621d6c1be85e91da13ba672685d3046a1a447c04ed1ab4a0fe40bf93b29c7b3b1c7fd90171c7939362a6854f0b6616c47684e3d807638f47748e4d1e754fe6011810086fb0df43208820a78f01544315017a02e17b401d8ec70b264f1a9e9cded0a3637ca80bc0d11ff6586c01d8f511d8e4f4c7a390170b2618e49fc85490a96149c2998de4a7a7108c7a350178076164c2a5854f04221e0c3bf875b27ae028c03c83f90bd20e9a7fdc0d12bf20fec01d8ec70b26405c3ea838b1ff5405e01d8ea91d8d3fee2a580d10a9e17dc1fc80792bf2109401d8ec70b263ee49e783fb0076028c0c382671f0d3f8616193e69fbb03840804fd18876589a642cc8501453ec62c693d29f4b00c471e4f2b8b220e2a774c54d0a9e015c02a8ed19fba52547954ebb8b66174270dc03d0062386a754c5931eb53a4632085f1104138a62d985b11da252547744da783de1cbc1b993f529212b2602a803107161f543a995b881a32b247608eaf01a2126c75142018a9a153c2d985b11d22525475440d19d8e03442498eba81a3034475984fb0a9608047f08e028403152c2a783c11d52405c70140d186fe01f41bd854d0a96506c74c946308f208042bc80d1003a50747018ea9006210ec02b873d0fb257da564c5490a96153c6d38fa52c063ec47e88ffb078251e47e58e29087603345658515159151e62448da69ff71c142a4854d0e2651e4b1c84ee9fa3580c2498fd09fc303345574fd189123fda7d8d60309123f827d2cda70936580c2448fb09e2b15342a785b30b623c54a4a8fa49e4315342a78f21292a3f426d3d6031ff63fa4b118da71ffe122c7dc4da7ac063fec763854d0a96407420786391b4e11a46cf5623812e588c2195639829a1a9ab11d6031ff63fa4b1c8fb90096169c3d1848520120f04b115639812e0e1c21756378a9a153c2d985b12c6b3c94a4a8fd4ac6715242a585210a5a3692b18c39f079d588e71996231fa958be29584551b8d58b601d8210a7cf164c9f3562b862a50f2b14c0e10539588e066843b2c45589e02d85b70749568602385a72b4158963a087958fca1e52b11c54d0a96153c5638469159158860248106a02f033421d8ac89d8f3b1c80b4fff8b4e1552763cfff093e3b1a7ffd60309123ffab0fc33906b5587612f86e2ac37152c2a780930c020fe2b0cc54b0a9e0fcc1f880130ade4edab0bc54d0a9657eab0ac0e1020d2be657c961516ea14cc5bb56158a36149c5be561384520bbab08c7590e9d583e04f87590e811ec635e87b12a415836229845f158d0db6396836cac171d1c03b560981c611fab01c54d0a9657f60718478abf70e14a0d4e69858e0852725ce69292a392aafcc54b0a9e17dc1f855df8e6655aaaafc6cf02fa0cda598c34d068e2cc2a78c7230d6653c2a62c06529892be657c955f15f5577618482eeabb731cc2e855d7abbe5772820d04105620acc81d5041a0820b1c82b55d18626) (ReplayFast.packedGroup 6 0x5ab602b8862a4c7015c02a9262ad5707bc0f181e915e159be2a2966ea5670ac495956a9869e3562b53cc83069a332ab52cb49098e2d42b51c5fd04955646ac88c82ad43355c5dd83471a0155768c282b3253544ceaae913299bb04440878cdcad3f049c1494bb1867a0d241a58bb0ad3b2cf40ee8bb8874f04441d3569b860e0c0c58a56998606338ab4bc5a10b7114ee29d85271b4959e60f083492cf2542c0c44bfd86920d2c5fe56958cb6321a5d7c349067a2ebab49d693173a0cfc638569386920cf45d6569186920d2c5c556898e321c2c38b87032d110216042808303b15a3e074832b052d5a3602f83baad170a0ca61551989c25462b44c5c3044d5a1e2c3847cad0b2bec07d8b1cad07134c6c456818256596c178567f860e1354427567d870a55f4508566b83820bb27bacf750d2d1dce07a877292bf14b4b3548bd917a0bfc4af567b869250cab3cc1e106920dba9fac30327e918ce2bc857f0c6559de2a393d30d7a20a2aeec1dd2bba0dba427c0f503ce0d3429c884f2bbb1f0c3e387670ee25772b3ac301108959ce0e084bcace3043ca51566f8cda566ab36c20504120baab35c1dd092e206440b87670ede5776aee813cacd315147c386b31053201441445b98b72179ab31c0350e9a3832751c6311d454c3609596632ac14496986912525f5599e18083a690a321444665665a5da4b5c2109112874f079c1d356638ca20bc2b30d65b2ac10e9e0798349074d597e0228102acbb0e141c084b8acb708241c286510b11528e26981e901ea528ca3a565982e611f2b2bc173034159566c896538cc6325ab28c6631949593e3338844ac9b1eb416d564b81ea05021b1c54306c5592609582f0ac83046425651ef8a2247ba8fac0f501ee2e723d8c7030e2259021b1c3630f613c168fa8f04ac8f015cad68b8f971e01c28fac2b3058e47d2843d0690562421ab22c7210a56125ab21c4690959590627286a4ac7f0724178563d80e21cf63a1873cac770cec3704db39b9e37c42268db2ac731da446651efa8ca510a782cf0522b13c3678691eeac6f52541e540a580ae0294b025633865e0762b05c0352c15588e1d48632a7eb0d249fa561d82fa05d423e561b806a383402b874cac2f04ac177561389b61ab2aacc0432ab157ee0e084bea6c707042b0513ba6c644ec2109332a79f20143e0419380764f3caf0419180764f3c050413981e604e20a0c1910356064a09fc141035a04faaf8c1630ee557760d8818ca2130ac4884416182c2003aaedcdf116fe13346f055d999562a0422a8cc2abab2d1469083071ac9571e54382f914e55716ae295d905fe0c1453755c5951a211417b8a40ab7356e44228c6105fe2c7aadcd5b9060a0be459655b999ea0bdc5bf5591967e0c146aa5581856645128f7d14f056647baa29d45324421054879550daa1a2dfc2698df0aae705f419c5417a82e01daab7c41d21c9559602a94668f0f1e1c2e84ae189ca139c1884acd959a2b842268ac0aa3734fc22a8d4eaa2b0dbc4298696aa1b13542688b78aa0f134cab254e38d662092a65c03320b952fe09e81b1031151e69b78100a7eb52449fa87ca814b515403840a1814a000c0505467806e01c4a31d4171095446e88d84072231514e209841b21c944962049124a89706a425e541dabb60e2a373c2050dcd1d1e01a8746a8371664ae34f938c8e3e4aa05c4012b890a4e2c2829286ef165c1bb4f778d063dda78ac1eb1e294d9e03095069e43132c9b34ea98b723c825b6cb6d1d513fae2c68feaa07b163481e53d382d6538a7c3c52128a52186290886090bf150442f4f198b3e3e1a093c1271e314f4629b9632a793047caee5393808654328c0c6832b2145fe1a39572a02f1b14ab75003841657527fdc1e129953f2e0f995149f4b07d4a5f481383f6204a3e5c72f0f9533662a58cd89f0f010c1c54f818b22212a7bbc5870b0a4e5c01683b1097d3d769b7810892a314544a84f5187ca030c2224f478d16546a79fc5b90b761c6a79cc1730a1d3cce0f9855a8773018c1dc4f2b839207040d04f218be616842c44f1d80be076278cc22305dd3c561b5940d10a93c3615882c722fd3c1615882c723011d1e3a3806c9dd353f414e48cd83ce04f2465c8cb119a1622771c1e103d6079c5154ed593fa133450b4ecd9d9a3b4607d80f516253b3657880f717213b06234852123713ace19e833f17353abe19e833f17313aa69c98b7b272613246ee4ea38c5e162274cc3e1297a3a562af81bf03861444747c70b088d3a36381870b0db939a639886a49c9b11e4725c5711eb90e762d5839c9c531c9ca054e278ae200543d147dd8fba1e0a710c5ab009a3462706c0351e752dc6754883287e3389c10a422b807e39a2100ce0d16e216c42d985cd1e420fc410085b10b663c8411584a11e290fc62d885b307e108ae2d885b304560fc67468b710b9a0af415f8e4c84570fc42d78e9516e216c42d982c7045638a21f8cb710b6216cc2e6820181a209b41008e4b1c52580c7108cbf058606741f84b718b6216cc2d78e0d1e423a3c78a8e951e3208bc5b84e958a9a153c1e083b6845708ac78c4e8f894216c42d985cd0402580c2458e209c9b09b47144e0d8b6216cc2e68485093239347104b718b6216cc7068f2116e23884240963696e317345b88e4dac0608025b8c1d5038e)) (q (ReplayFast.packedGroup 6 0x5e6e3a987f2ab77151c2a295baaf3301f41ec57978c721182bcac05707455e4e3c7807f048a059c39c5791ab2e0dc40f3806c8d2b1a542eb578f803a088c14b578d806201c2bc5c7df0f0a3832715c5b300aa1f34715939d2a595e262718074af0f1b542ca860eaf0b117c22b8ca888db024c236577f80ca5dfabc1c1f50ab55e0633f86a6aef71c0c2245371a6e2089a8bed77b058e0ac48be5107a1de0ac4883577f8b920eeabbec687097d5dee8a682b323d95de6a7e82989453593cb2a4957ac9e28a43318956ac9f196cb2757778c9a192438d577589124862919c48b24655dce24d84a122ad5dc61418cc8aedf1b1419c576d8b42179a3b2c0f5099204f43b284acaed71dbc3e0836aaed319f433d8588aecf18ac42a5765964204f2bb1c6df2dbb1864b6e52e5a5ca122c96b5761861a533abafc67f2ebb0ea49f7975b83a21122bacc1110e520dcc3e187670ffa23342479568aeaf13643b4c3a9079d177e3b495588bb317642ef9406aeab1cc436e5581a18e0acc86f51d9ab02476203bc6132a02028203ac67f097d000603b800100e95d4e39a84e50ab15d46023974f8b461e8aba6c5f707f15d2e79f85e6ae875664ba15749a87e0682ba3c433085e5d062d387a2ae7b16ac3d156e789ce156ab29cc9314ea322e22b8c8a998b07cc662855a99c70c249c74cc5aa6a3314671559783d60dc2671c4e709d236442739652998b139c26e8cc503e654942af871d2e7a1974acc9741180933160f995250abe1c0438e84e709ba13a442296e71a5236346168ab51af6342c0f5862b2b2e0dc467187bf27921e5c66257459e265692ba0d74118d23234315966f0f7d5d0e695833d1a195d0663b8a7503d6529ab9fc11f02a15cf6649865d1b1d5ce6b9c8442ae7716f42f35739877a017c223573780960e5a42bc7c30f7e1eb43d7885705b55cd611782f0ae6707d427496bb8e6a1582ae9c1fb00aa574c10652dd87024b7267ecbb719fa0d1c6a14bfb86822feab51d6a32d755cc6296851517dd4d9e07293669e43145479057178b3e5c5ab70c1e52dc15ac639296b0ae5f1b0c288530d8d164c32109c0350425585e2cc962ca98f1b0ca63545d8d16585a8c0c12523010d5e1ab945cae1f5c3c6c484c51af54b762e085889dab3b54209841b22193b5696e8415222d233e01d8e0a899f133c76a88da899f5cbc46784cf13e95cbe26b84cb11955c3e268970ead035a049e0572d87523d1ab95c41521c55ca624584a122a55c9e2628b6e9a272f8419f8d12ae4b098c36f5723aac213c293ac5eb0bda49d23a6c59300ae1d32aeec0f52bb95c8608884aa957b020455e51b98932124c24291b8ae3f48cc2479156ae3b015402b91ceae37461c245918cae3316cc7d854e79c7e539c78c57178b2e164492157158b2616642cf933aa103128424792d48c8319043219080ae274ee41ee5711a432123c8a6570f898e35dab86c0550e8d5c2e27b84ed02421302b84cd7709922d32594c2fd16515b668aa813123fd1d3601a874d0429505e21e85faa6b7046c0ac5335909600dca0b532fa6b64cd4242932ea6b71254245935aa4cf015c02a92668ca31944b6c4e0b80f6382ab83c03f208d5c162cc8214ae0716740c956ef90563faab4ed6ef2d395c0622c8d24adff1384a0456ab82a2055c09084ec99a70bfc669569dad565a72b52d55708f125ceb5284d5099235ea45bc8b712e55bf68dc848b235155962cf9564ad07164c0c95507aa0e5a0c5a655598e5a0dca45ec59f2ab122de45b830711795bee0f3813aadf304cc8c256f78b66578a423c72d0c7a211ca5356f58cda12a2b79c38106fe0f32b78c38106fe0f22b77d6ab03ce078457d56a3ad460d041a68baaad47346c19f8bf6ac471acc0b285270a0525ce4b988dcaab71704b114cc986864f546649432a64f2a4455347178392074404a811a8bfb1c6438b85fd04965a8c04581d890af06c4191440b8816556c42b8423083e4c9ab76c34519f55bae553834f14e55ba69ed956080b7016c1104d0186963402b72c0990a4a4482a57c539295d0e9e26783a695235b94525834715212efe1a18345177d29261a4833d14915b9e1a583451a055b961a0834d14915b8e2288dc8adc3079c0ee8a4aadbf17cc3124cdb990e0be466d42afa30a4a6c15791f8a7eb14b49fa478b82e20d4c19a416182c21e2a680c3451a015b7630f8588adb75b6c5514cb789c232dab6dc4591539598631783a92cc15b1eb638b34adb303b423e55c7ab8e5b5eb6b8aa5060a28c2b6bc30106062902ae3c84514e60c1c5165537aa6e571c5525537aa6e0c0c17e8a6eaa6f54dc42255fbabf61582b6ac66f05fa5452b69c45f08b634cab68d6d106960d3452356d194b60d2454256cf837e157ab66c3b500cd52fe0ee80f3297d5a0e26a9682abaf04bcaeb56cb802e009405a56c9875a019aae4c0112b915b1e1828c76ad8b17b41bb56c383820bba4d4c45f156d22de45e82fd116d25ce4d482fb12e55b061a18d02ad7f0d0c67c56bd8e5a0dbab51c08f2d455aee5dc8cff068e354ab5cc0e302054c1e88f930708124bd2b5bc341174d576eaed96b92d6e2de2b5cc4d7099e376ab5bc4cb16dd5ad625883caad67456c15991f6ad2731f4633885918fd2eeeb498c831a020d0c5dd56b18e4e1ca46a756af8562460aa8ac7292a29) (q (ReplayFast.packedGroup 6 0x17442b382652f0e3e521d0c6390a8e150423087f30fd61fc43c2883710620e8410947f98c72151c2a084170da61da623087eb0fe220dc41887f88a7b06ec03c87690a791ec633f86a48ed301e434784c3037608ac31c809d0b4615b42a385450a8220443d88d871bb61da46e447b1808e53a41e7883d0f625aec39a81c303e61a9405a95c90cfe0224785483d8a8e15146e797571bc120462a385430a820e342138d6f1b0e3604a4d85588a7b027411586390a7a56ec3eb96ee8a7b151c2a185411c5a387c1e0853c901f1fc441885d68a7b35bc6c38d811d3253a2115c5ab0b4e3c0c04e85710b161b6c808880f1c7614f411582131d960b0c0ce8f9e8a7b14f480d480f8b56169c781858b1022203c765849f203520462d585a71e06162c1e08e3b1fb600d4add8f5b0fbd203e023854329d20fec213901b1fe238ec01a880f025e05347bf8691057a57a4ac195e30ef6001c2b39712901f5ae424490008fdf007408146db8926406a29ec77b0fae56ec7ed849f0926122476590112b56400204ec5a70a7a18e474285ab1e0600ec408817f1c7620f406685470a82118c3f987530eba5e34003809c8a7b20442d385ab0b16151c2a0853d1c0e11843f487f10fae20c4add86db1fb60f04808868f0bad1b6e2a3854108c21fbc407817f0db638da703ceff1c0d14f629e8d631caa3bfe20d84171cf539562d38e07907a3a1229ec81102fe169c2d5858b0a8e150c2a083fb08c21fcc3f78785101e38dc36d8e85203614f433393e68db7150c2a086db1c0e39ea71bc5430a823c0c77c8e078da614f2408c5a70b5615c42a385430a8220447818e470c72106c23087e90fde1f5c40795bb1dce3be424486d30a7a3bc40c184932f523a2a408c5a70ae2162c4088e850c72381c00a804b001639046fe8e71058e516c109877b0efa1f5c9d395bb0bae399c34784b11ced381e74286390a8e15047038e37072e0fec23087f30f0a084c6fe4e379bfa00d4b82877b0efa1f5c9d395bb0bae399c34783c11ced381e1638e41056204240708e549023169c2c586db102220f620c901a9023169c2c586db0a8e150440887830fe2118c0668e3a9023162c36d85a727ce0b1c1588ecb10223db241dc43f2d191b6e2a385410c72106c23087f30fd61fc43c28837106252941d0c6110c26159c32e85ce80f306ec2d180791d02168c2d385ab1dfe1b6c81083a1294a204c1588ec51ed22046025939e8743168c2d390210836151c2a087830fe20e8423146dba042106c80a817f0076150c2a086d30a7a20443ae87852b4a4f847a5824f1f3516a63c296168743033471b40798376168c2d390210b1601e41fd8427202a3fb4369979d277220d49de40798376168c2d390210b1601e40bf83a1202a150c2a086d30a7a203c41d82510c2a17b47a543a1882e405203cc1bb008e168c2d390210a8e150c05a807901123fb42f5840107be4ee441a942504ca3e6a0ddc1bb0a8e15047db85a91f7a16847e084171c0e39841d0883d0fe23f7c23143a18b423f0420b86d309123ebc2c585470a8a150430a85671fbe118c3f487d707423e8c24986db1f653f7e0668e189c0f06ec2d48fbd0b423f047db84170da6162c7038fa92f3a17ac9d14e07837638640dd8fb70b523ef42d08fc1082e1694770858b006a381c7db86d328fe09447c28f3727c23cc62f694b89c0f06ec7db85a91f7a16847e086d3082e15bc2a28541280a09943728d671b62368c26c83a907911d860228ea08db70f14bd245a9837616a40dd8fb7082e3f0420c86da8b533edc2d484931f6516a67db85a90ebf12247d746f38fba56ea357c2691f8116a62b88fb70d5e3f0424f8ea10ae256ac7d185a91dc256ec3ef878504d239847f082671f091b6e1348e608d5f151c2a08639091211847d787e90fae56ec7d1849f09263a84ad58fb28377381c0dd86af0082126c2b8901b1d7e0f6424a87e9200e1f5cadd8fd3091656ac7fc46af8376162c357838b2856104480d46af8f9e1fac1ec84298936406a1ecc5470a82104cbcb41bb8b5206ec2088ef907b21254803848b1ff215c4ad584a11d7d0f660218fd30b6256ec3eb86ae837716a42b885470a86125421487cd0faa1f5c9dc87852b7606ecbca83d90102122c36d88131c7e5e9c161827104ba3cc236dc2690db510a678c849b1df106ee0dd849b1fa506ee24a875f0ec210a40dd848b04d239c2214c2691ced06ee233858b092a16a42b885470a825eb442587d50f9e1e143f584631fbe10a4379849b03753f7e72397a70f8b0b1c1094761892a15c47f2848b1fbe56ac2508eac8ebf162c2a38541007a0e2c3e787eb08c60334bd646f3ab56128474546db8ae2151c2a08e470b523a14209863908c21fa43eb95bb0942125424597a68377162c021838b0faa1e1430286f3035e06ec376861f1c1a38fc06782c30ebe1d8442487c50db60dc469b57958a8e150cbcc4e07af5616842d297951c0d5e9e7388e411cce56ac73b4f4f84a23d3a703c58b1c0e00dc425942b2f4d381e71d8e07008650aabcad7952f5b126c71857958f9a1f5c2b885470a8a122c24a849b0942401c7fc8ebf2b565e547e957ab89364052bd3c4112f4d5ea6ad58ef4af4f406c2d09014af4b15c42b684b1077a0074a2d57a387f60e52bd0c0cd2f195e7e00993b6af3b151c2a185eb07ad) (ReplayFast.packedGroup 6 0x34bc6dc883d00f215141ca8e551c8e35742a185451af613cc39a855f03e635d45568bc307da026429b8e7b29ae3afa756c5371f6d35eeb998d7a9c8f1a3432d84f303ea157c3998d7c9a5f20f426183a10a8a13942738e471a5e36845ab83071c0e352a745c5350c16189480d4e4789ce139426183a10a8a381c7238ad708ba3782723c5450cc62c6c2a28d4b060e31f2703c49f1caa0f1c80a4db989860e8437c85470a8606bc2a285411b7236ec69c8ead1b7e35a42738b5f0cb60c1c6e095150e661b0cb1d483d874201e42a385450a8220f41f08e471b76381c7458dbf09ca38ea745c3a11c0e405441e83e10a8a391c2a38d3909863a2a703c83d07c2151472385470a8236ec69c84c307423ab46df8e0709ce0f1c5af8e551ccd381e2a385451c8e20f41f08ead1b7e15046dd80790a7e21447034ead8a8a15042a38dbb09ca35a2745c5450a82151c6dd865b093e3704abb8b5f1ccf0c1c6a54e479c8e20f41f08e6709b61364aa54e6d8916123c7db839b1d7d1fa61c187e89ccf151c2a0883d07c2391c214c4291b951fa6283846f0fd1391e41e83e1074201e47238e6709b238ea733c5470a82399a723c83d07c2151c2a08e471ccf198c6544e558942127c7db4e47907a0f8426c8d238a7e01e434688510a8e346632d8d7290a355d439986c3038a5d2a41ec4c30a86214468c883d09b213745a583a10a861fe46c18d2329da0c1c5e280f51a9539061d985e69a971be40d781b90dda3dd241ec5430a8234646f3885109860e8441e84e116ea15042a18de510a7352c37c81af0dda0c1c34b88532ab138ee80a849b093e38967de8ec51c3f012c3d14d198a82214426f85431a3121462a285431a8a130c1d08e1f1bae150c2a085451baa1be40dc86ed0cb63764abb94ed16d62f9c07a830710a21a5a70fc5430a8215146ea84e51ae938666df8e078cb63702700c5450a8235da6fecad90cb62b5a6e3c5430a8a35d268cc4db1afd2b1e2dc85e70b7a112241ec5430a8235fa407c1bb1afd1fe66c2865b1b051fa679f85888fb3005c01481028ed3004c9fc46db8b761a0c2c4442989be35b21efc3071a790f666e2865b1b8d0e8621486db07be01e41ec83c107420fec20b841b277e39ea1d0c3d9074210a436d83c107be163c03c87a31c6201343fc43a188521b6c1e083df0b1e01e43b483a1093e1e8c025804d1d151da621486db078201e424f87a3009638021ecc3df07b23edc1ef84170da618e42c785470a821da2214c3df07b218e42a3854108523edc7d184172b763b84230442987be18e403c85470a821f6423087e90fd61f5c41b95bb08523f4a3ecc3fb082e106c9db80471cf51b6e1ef86390b1e151c2a086db0d1e1f6440784608ff30e8477c47d987be0f6420b8fb707be106c20b8e7b07f601e476746db8db6391c80346db87be0f647d9863900f2151c2a0804b276e0fec23087eb106e401c214c6d30c250f662c7841307b21fac3e7849b109638c21efc6db07be10a47e043df84d21b6c1ef83fb158e1f6441e87f8958f346436d83df07f637f47db84891f5e127c75080e31cc2151c2a285411fbe118c3f487d72b763e8c258847907c22b1a6fec58f093639ec01e838b0f9e1fac7364d198db61f8e3f18fb30936401a3f1c49509263eda3ecce611f525e543f187eb1caa386236dc3df07f61b6c71d842b084a1f6473b8fe52f2a1f8c3f58e551c591f6603c87d90fd21f5c9dc8d192f2a39ec24f8dfc9a3315147f38e25093e56b47568fc7009634623ecc0791cda127c70387e30fb237f472a8e0100961e8c1e095bb1c3d37f62a28dfd1c8256b40258d191ccd39b673d8e551c61381e7038e552f2a389272ac5470a82395271dc6db20220f7c03c8e3b1d0a011c21387a31fe20f047ed95bb0fb61f947734e3b80f21b6c8088e3b07be0fec2a38541019a118c3f487d72b763f6c1e087a32036012c24f8eca8db70f7c73686da9dcf08ac7a74e6d87f610ac21285470a82124c73d8fe72f2a1f8c3f58463019a38c2703ce071cd9366e751844308920224062802c8de71cd42ac43df87be366c7ff83df1b361bcc75cce471ce13a9e71684991c0139c675f8499200d391e249849f1d711bce03c93b7073a5334ad08fff005e0f043798ea7093e39c2379ce411bfa399c72386f30f8939c6a6683c11ffe0e747384ee18fda1f6a753c5451c023a9c06696469ce33f4c77c95bb0fbe1e144098ebe9cab03342314d9b87be01e480d849f276e012c76543df87be10a46cd84150822393e1348e7a9b37366c021803d04c609a47234d9b8b1e125441e87f90bee01e4245838b0f9a1f543eb87852b761894134826304ce393c73b8e711b36399a727ce4f1caa366c7788fe11f19366e2588d9a9cab3bd47f08f909c9f3b9c7f08f889b37150c2a285411b36367471bc6c31c171ccc370483d84d2163c1fe883d1c16212c6fe4e0b8f9a4ee4703c22b04a6393a41ec03d2f2a4f2c1c547f984d239b42c78415007a0e2c3ea826304ce1e147768fe11f150f7e1ef8fc08a7b00ec40543df84d2398470c8031019a098c13382531dc23e1479b82c31c1610647db422b8a8e150c04085f107bd06ee2a385430a8a15046ea83a91b850276399855880f306ec2d5858b00f2027411587f90a79204602380b48ff318e43fc8ef91c1a1dfc3be93d7274e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c9db87e507f60f5a3b0c3a104ba403424990148db7144c0e484bb078640342428ffc82ef05dc01643e78aae151c2a089e713ca15146dd81bb00ea09741d0807907ce40341e7848507620ebc1f78ffc87cf01e42ab85470a82279c4f285451b7606ec03a825d0db611bc2ee858907de0f9c68746db80f201d40dd855707864da42a3854113ce27942a28dbb04ba12ec25c81210cfe1b6c5b18acb1b960f9c2aa84d51d4e033473b43ef88e211bc2c483ef005a1a7e0258eb88aaf09743f1453f8aae40320ddc5470a8235b403a825d00f215040dd83851c0211bc4dd8ea307b20ecc138858907d650e21eccea3088611241f581d12efa16220ddce0100ea09740d781bb0e221c2c21e9589097906ee12e81af07660e0403a80790a8206ec4dd827083770e8403c876104ba06bc0dd84b70a7e074c38d807503a2111c1f0812107660e049e080790a820f645a68cdf1ac2179c6c3941f0d3e5c046c58f0905f620f21ecc541137506ee12e81af07660e0403a80790a8212f438486830376111c1f589bb0b1106ee0e5843f0a2501d612e85470a8615142a081bb00ea37546e1880f035f12ec25c81d10e22112203ac25d0a8615143e080751bb20f646eb8735035e35d21ecc5450a861f0403a865b1bb101d63e081bb04ba0e8403c8075109e0f641d483b30bce1d82427d6bb0cfe59ca3f4d50b06dd1f0612e809c837709742a185450376213c3e0809d1bb11f0612e81bb0a8a150c42787e9035e1cd432d8dd6835f15142a18d452ad62f9c1a681af0ede1f047fd41af8a861514a358b6b036a06bca57484f84ba06ec3f483a100ea0ea442786f307b1213e12e809d037501d62a38543109e07040e181f503e612fc03a8711089234ec6e28b6117be03d426a8e66909f5aec2b087010e061ccc25f975b07b120f63058f7e8ff3026475547e9837609742a185590e6a1ccc3fc4557892a3ef20ddc5410a8635fc2a0854304ba01e40dd8da51bca117456d41bb8a82150c2a38dc3037615146ea8a05070a3d442ab9397071e0f222abd77d27de1c44341844307c6162212ec3a10a8615142a084c30aae09746ea8de51afe138426f8b7510a6379a3b0cffd0916123c71245b98886111438883df83a2130212ec25d07be1b2c2dc83a1078a0f04bd58fbc8b730f7c12e85570ec21fa41c280790a8238044dd85b88fd315142a08443096235da3b0c3df04ba10a2365c443088a1c2c65644298a1614343858ccc87bf151c2a085570a8a36ec1ef8dcd0cb610a2363d40b29491abe0be94dc87bf155c12e83a100f215042a394c717c21b0c2a28dbb09861be40d794b30a1614440e683df09c2138c71d8dcb1a7a344cb6a951519da0bcca2e82250bcd0f7e2a285410a8e36ec2618b6301ea1abc26f8dcb07be352a357c5450a82151c6dd846f09661b0c4f389e50a7e38ec27b869d0dba3aa438d45b988de3a8a2abc25d0b721abc27286c70ec2155c36547618d5e1cd436394c909ca5ccc2dc825d09860e8403c85470a8a1d840df81c1038614442868e3b0e121c2c23d86a3088e0bb45af8bdd1a7233ac17d884e8ec31abc3afc7350abd1b1e35784e50b72371a357c5b909860e842a185450d5e139c3638dd716d6196c6ec94ed17ce03d46a583071a891b1e2dc825d0a8a155c3b08e990ebe1b1a3b0c5470a8a38622abc7330aad1d7e357825d0ebe1d847d484111fcd1d861fe83ff1f6d1d7e12e83a100f20f1c9db80471d02100c7f646cb8a8a35f2363cda10cb6368a357c5b90a8615146ba825d0d5e526c74a46af8b72151c2a28d688b7309741d0807909b2136c35785b91c761b1c1ec8d232a951b1e72084428b7301e41d084d909b616e471d43d98a8e150c1ec46af8a7e55d471d81c310a21abc2dc84468d5f151c2a18d6a8aaf5b3cb9745098a12593c6db45098cb659421f6cd191ae109c636386cb0b110976261883d04ba09c426c84dd09b61abc1f68079072a0e0c1d085470a8614fc72a85090cb6198c2ab8b4b168e2d4c45f83eb0e661b0c36e86db0abe5a5c0e2871a8aaf352c1838c768a1313641ca84db0a8e150c6c18d7107d614242af87331b1a3a2c6c845098a8e136c26c8d710a86360c1f589c30a7e07142ab81f30fd22f2c2848eac8d5f01e41ca8e550d5e1bb65ae8663162d1abe1d081af03721bb43578d352cea5d92357c6631a960c1c63c43ed80f20e8471d4271874209c480a83ed09363ef21f6c3a104e2405441e8079276e127c0258ec484e320f403c959f00f20e0c12e883d04e20fb43578541107a126c73d94291c611abe2a385411b26150c6d289d30a1212c4238846f1b36395424d80451d7d1426245849b1ff10fb6138825d107a0e0c03c8fb707da39843af85470a82364c2a18da513a612c4238846f1b3639543b043ed907a09c42a08fdf157d09c641e82710822105c20c83ed1e0e1aba1f6ce611d0a0f1ca664271907a01e4acf8fb708261054727901a84bb20f41d080790a8615142a08db907da36746ea83eb1a5e381c6bd83c71c8e39b47db8ff90826105423d8509203639ec12e8f451eca15142a086252ede09c468b83151f29391e2a085450822105c20c85370a6a12247508fc11cc22fa46ef8faf04ba0674a82847b1e6e3e1468b83151eb135ee1d08079202a104420c8fbd26d23a02697c3ed1c012f0e22e8dda87db) (ReplayFast.packedGroup 6 0x333612f8f8e995b15fc23e4c95893640125ffc28325352f9e2a694fe97bf15c431244b7896e0efa5e1d36f020e04240a2949c96eb17ac200861496d7127c24c923896c307140e9815296bb1c8c0b285271d552d2e3778322968f1a0435646b98a06140435c83da862f166418b4b21a1025c6a502c6512ac123164cd89990059230e46288c3005924be497967516b924be1818307162d04fe09f892983ce2c82492c3fb06fe0a2c205485b8832105c89748538bee0fda428c5db0bc2162241ec65b13c11fee969910d07fa443a363c207040609ca322c42f2e9a10da31bc4130ff515a607596872a110d762cf859325b50c6601d82151e26026a18bc03b0d8d0a2e2c085730c490a262bb856f0bcd088634082ec81af01342d583988013214c76f825b03fa37dc1b3835d06d220f400480d71f060aa46008c5718ce24a416682d505a608747b982392bce385c5388c71041e00d40f580b92ab218aca97872d0ef61f1c3df81bd104a17bcbc940d78012214c76f824f04ca099c79a8e5f1f7e0036794878f0ef6585a004c83d10a63b7c1b3800d1cbe00ec00482a91f06093c1338f351f7e1664b0b87830efe1d6c9eb822106b61b4406b863a8443099c7df824f1e6a214c76f803b02fe569406bc4231f690036128826510a1002641e88531dbe0d9c00483151e6a3cb412982511f4e3efc72f85eb081e1664a5295ef29761e0c1a395bc801300341b4835d04b637dc4298edf107a00247b981fd1f06093c13282671e6a397c7df831d2bde5294a11877b0f0609dc3a880d705aa087439c892f04723eec70b894d0c6e5654bc840d790a63b7c1328e5f2bde096c1b4892510b500361b4835d04b637dc4298edf107a00247b981fd001a0a141448bff01ae3e0c127826504ce3cd472f8fbf04821664a52877b104216cc11c8fba81af20f41b4828518b21c3c383833b062a0d0479a8c6504a61b7a004c2cd041a2ffc62c877b273a1e845378c6103d602e4315872d06320a2c004816701ae08840de87750b6a1f1c42e83172b2d0c6605c81eb0ad21adc32282210dfa209442e80590f7e1e743ba9597063209ea41ec36706d23d5c787951d107a3eb242dd5d31c2d214e7e48f5704b608d47b982cd06ce0da412f88531f060a8462b485384be0934428ceef1f0520f62478e9e905b16642b296168ff71054208913e8fc7079c0f58a3c8c7717b430a44a78b660b342e9882b273a1e841108009051505ee0bd8e3284db5404ad2417b82f63bec253826d1d8e071c0e7826304be098480e8f97034a39f431c8181019a295a31ac1ff00f61ce2253c17b046e3bea100c04d2e7905ee0bd8ec70b261fec100863904d240720bdc82d1f7205ec7ea84a71c6505ee2a6854f078605ea253c82d1f721fec71e8fe90a9215342a7843b094e36ecb068dbc894f1fec4168fb91c7a3fa421d85490a9e129c6e48d6f078e131480444a78ff620b47dc8e3d1fd210ec428901d1bf21c3438285490a96153c31d863510a61f8c6b68dc3078e099405990090dc62f8425396691b991f8e41e845f278e1f8a429c82d1f721fec428901d1c7a3fa421d84010a92153ca078d9290a320b47dc95a10ff520f64168fb90ff61664ad0901c840308042e888330f0a3834719482d8ff622f42a5854f07f6504c42d47fb8ff638ca408c0cd0325203e64a884a8ff7167473e87fb100b00ec41647fb8a9a153c02a80572c691f8e1188f248f83169c784476d884e20423b0c5931c1a53e4af646db82e607cc0d1469f8a3e21622f4c52128661db442c453f900a1fea23ad02705624092214c0b3086d05ee2de83b682ef05ec0bb43ef84620f2a1f6c12103e2054a1f3c4f709e20ea41efc3df089106be1d481ae87470f84216422b82fa1abc23d822a874355f41ad425d82fa08ae3678334837707142af40798cfe137c9f7407584ba06ec2ac822b037601d412e83a100f21c0437f965d07465e0c799855b037e0704288850f28de12fc1d887e307de0f0c3ec869e874706ec1d187330e6a151c1f643d98e061c04bae43a380f20e8412e807504561c0c0dd87351d320e8c22183a907660e542f3853e845706ec03a85470a8a08ac1ec87351b7e378474c8da108ba2b5a1ecc25d0ab206ea115c1bb04ba156432d81bb00ea151c2a287331b823a641158da287470f9c3f1422b8d1a196c6fe845d1bc506ee12e81bb04560f641d483a1074614fc2a285410bca37743318cb287b309741d183c903750e8e214807904ba01d411583e707460dfc0dd83a10bd21a7c1e18443088a1c441ec81d1018603149f7822b06fe06ec03a80790a8a15044fa8ea31bb611d4016845d071e367234fd00d09323b122f4c3e706fe15142a0804b01c64edc36583a9075a27d4016827107d1155e1d48cb70e22110a1ecc5450a82229456983a908de0f62214c07904ba01d4115842907cf0f8434f93b687470dfc11581bb00ea097403c85450a8215e42be83ab0c620f6422183e11b3a2f0c569422b83761d842ee855703761d841e185470a8201e41d0825d00ea15146dd89e513ce0f9c2a182710db611bc2c485e90f823f3c7168fe500ae0e8c3ed87e507ae08ac2008f430bf240423e0c4931c62151c2a080790742097403a81bb0a8a36ec4f289e70aae0f9c24982710db611bc2c485e90ec20f0c2a18fe71fa639c402b83a30096)) (q (ReplayFast.packedGroup 6 0x28644f588a7142a282c79085b913f5229e22c88a6944311645034a19889e113450a49eb93ce27ac22c89ca93ff44ac245913493e70e041c18385236610ec8d748ad86fe0e0c45689dd885a09a421748ad9442277422e88ac938b0e0c1c2958e89070e041c2866d090526f68a282b122d526de1a583030f9524c608888cc91bb15142a189f2918306fc6e244d787020e14088810f1261120e33789308903130c26b84c3090226dc75488dd090626f450e448391ba130c24089b71d52230447e802b003239dc5038521090526f62618481136e3aa4460802b003239d4241c109090526de24084c32f0623747778ee691bb13147734487ac9a1eca241c37f070a120c8d484872655230626188c11dc2130cabc84c3098a3a144de48c18902237426288c1098e28642ae895691bb1204261837f070a3bcc4fb89b70aba331476f8a028903130c2c285730b0215ec76588dd119627dc240957913fd120646e88f50b0215ec2b98585119600ac1bf8019070a040c07a8483235212048d248c1898e27123d2c34d16b9135e1c0838509760704b2e870106fe15841e484c30f4a39b426b88c093ff13544ff4647892a36fa06dc64701b53bd60e481549de713444ff4ecb8aa216142b985810af63b2c26988ca9de3189c2214d23861e348a777c4c714313bb60fa8d60924b0e0c49248dd91ba132446048dd898e23742618e8489af26f426b89c49dcf130cb7889b69dc33a144db4edf93f60a2c4e6860b265d3b2e26284c911a1229e22e88a691bb132446e4ec7913e117c4fd4ec5ab86565a75fd36309753ae64c386af13e539c60f0816503191e961c083851ce10a3634082ea81b7036c18a828d0f4a50f2756c17106613a9e15a8e3e9d2307ec2cc85eb2ace0852716cd7b25ad2ec67168bb092c70fec499c027003202d2487c0350b32402a449c227047521c67158f8086eb5bc41bf89331d4e3ab4855921b070a0dfc994838326460e04990887106ea223c4e08893121e258c99987611c1a164c2d883030ef63a44a97496386fe08e4118896325ad3ab6b788ead070a3a9c75bc48b24613ab6b7888bd13823aae22e88929d531cd4a704ea792660dfc1c08383046e08d4114826104c6223c4b192ed2cca4bac970960125bd258e18082f5060623044b18d0f13893a86a3180729d3f1c2437f86a89d2f0bdc02dc5b700b53a561bf8385291526b62c89458926325dcab08a02911f24c44d6837f0706223c745c62308593a06059842e934b048474049318cce24c24cdc53303c61c842628f872a1e125a447c99b134a1174447446b89de11ac2604e858bca5bca740c381070a137425d4e7d88aa117c4f54e7ba3e60a9c9004e7787060e148bb4e758a7214ac47e4e71824212ea736c67f2cb9399e1c083851ccb048427084ba9cc3139404e4e5f839207040d14e55a6b2122c9984435816610d2727c1f50abd392618397589c8f05cca7a4e418a6a14745084e3d858647c271dc64d08ed38cea749737034138c60f8954e9c5b0d341544bb185522ec47244e2583e2595a70cc53917a9385e16182c5055a451a703c353293138061a0958c9bfb10842048fee9bf337e4874803d242d37e601d8043224d17ce2f985f50e3537de1d7868b2d01294e22f8a529b8f188430d858885cb0b94b194d1fa3ea2bf407d8b1e97f72dac8aa4badad422fec5d6834d1a3d2fee19f8bfa81db03b49e04b2d965a371c17d82f71905379e2698dda9bbb04946cd4dd9ae2a5c5c910858d243d375e661845b15013726348923a9b8f2c7c17a8b3e973f2e7c24c8495232d34161a78d049b8b1bfc19b4dbf890a4b52596cc61165a0c0466b4dbd892646a26ddd3a71d7536e620a803d071536de1df857707f1366e33f84bc9b0701f404f4d7b88264bb26bbc381075e049425e84730b1135d62c885b3283920763479202848b0c5440e82449ae311545b24d6da7b61f82005c39700160e52253c643054e129a6b5c68b2c9131ce6398f809ad3092436683389ac31ccc2b04d4b8b663d9a6a2c0552b8134eebbb847c9a730ac416182c722f534be25092f69a4713ac0ab4d1383ea047c18481589a1f1a04bb04ced898e1a5a666c33f29512556b7487e084af095c7c7895519992e96732863a92ab33b48078ba51de6255401d8d0f1e8201ec68987830eb6346620d80a29a272e947798ced2c2e403a687c257049e3e3a676c25704ce3e3a4aac2571f1e33b412b8f8f12aa33361328e7492ab2e94779859906ce095c7c7817f06b6255480286d1084616a630a85a9107d2e9612b8ccc92ab0d9c2f685eb1e823cb47f142a9ab662ec45df8ba484af095c75b836706d20b146898ef3007e167469182150ef61e14154900f0daa123c63a895518ca303c7fa8f1f1ec2034c32183151a310aa612b8eb7058a348c68782a89a470cec38787070dc1344e19d870f0e0e5c9412b8eb7058a0984154c2571d6e0cec1b381c5039a56d473a425786ce0da4a8e8f61055a0aa4779833b0e1e1c1c0e281cd200a1b8436b8c75190e0c5419f8f411742095c0d24ca38166069264ac5b319450aa61b383692a3a3d841548c950012012c19d870f0e0e07140e68d131fea038c0848561200a1b840d286d7198e14a40598ca49a333a5c7a04d1389124012687cc952b420022206c07d030e10340514ced84ce403a675c36706b5) (q (ReplayFast.packedGroup 6 0x117448844a58412080c8bc82b1229112065a582da835b05f40d6444b81ea03dc5ca44359b5e365c2298db2880f133449843d59b162f1c2938d7e871316cc2c985d2870b1c4438186a487070d2c5ed4381849e0ce21bfc495090a4caa1bac5210a7214b46f44357868e321a145c1e303c2077c55041ad8412081c3678338827b11742278a36822f1684312410383ce177c46640b7ae3a519a00cc48106ea0064081811709ca02dc09e89fb13a904f645380b6822f02dc75589b282070e0c1bf89dc816f0e0400c837f016e270205dc679142902de2f283ca80571c2c37040278d020bba010c721092d006605b88ad0032198c47340198176255c1ab8027025e00842c2802b00320e041c2810705365c8c74a40bb804e06b40f488ad12ae02ec24081031cee262c28a885f10321d9c08b813d01ee24aa08bc027115a0c1c4474103804e02ec08781110a1502de4568027111e0c1c45681ad0e4e009c097802109020dfc1c0838528ea206442694a3021a0dd427b84f1098219acabf8696804f255c05b843512ae39dc01080270206145429688f8820723f42908a06804f22b401381ad09021c9c42f947503da220a013c0270206255c73b88ad08d2045a013c02701760a2c7338389080d0a2e010802707aa0a2a1c4c0271cce227c47a8165071203ec49d43898042009c14581ed102e1dbc05b895706fe0e0c0c580970c4610c2081c0270042040c145838907ab21f422f88d88713008401381030516399c763428b91a2399c4fb4103820606b601088ad0cc6251a081c8ad12ae39dc08181178cc624fa081c81909021ff4456866d095a06c440a88030a020f54250865f0e4e045c0d6810d094a205c3b7884d004e0e24145810319d90a2e01084f105e60a2c01580190212112a2a3c0371d41112e1c08383070a27cc825815110ca070c0668445031623ca1eac8ad0e4e12043fe866d095a043425484a5109a1fdc013802106fe0e041c183852652128c27880f10876040c34b82f302a2070c2228e7d1135040e1bf83812afd02de14588ad0cc624da010c381070a00844ab8733004e136475f402792ae0a2c4f589b28043255c14589eb29da112c05b89cb004223244d94021851623c40158021004e0064461810301ea27ca05bc95713d60f5414594ed11e2059422589cd1cee2374456802b0042009c00c8381070611144898897016e0d940ef89b31192230c0888fa088970a2c9c083d4880f0e0c1c28eb887ab0a2c05d8383070a25fc35789d0871312041ba428b915a0a2c331894e85170fec456837f07060e24145840b0cb609441328381070a0f5420380bb132a59f42348a032ac21614015844b02e20a6c198444b87060dfc4b1840a87ab0fec41485350a8e24121c4c3890ae6099c13485810a3a112c1ea45818d8a39dc37087331441112e1c4857304ce094ca2781bf03960724234957507020e0c1c2845913ee1304388844b089e279a2b9c38907f60dfc1c1840b004e0064128950501690e2673b80bb06fe0e0c4c5838908160994372440786fe0e0c1c2934d2656101c9af43898a3a02ec2c2802b07020e14133826904c60f542348389130e558414f43d586fe0e0c1c2934d2656102489a43898a3a02ec1bf838308d2261c1ea92bf264a4c249168df907123e4a1eac38107060e141ea85b91305142e1c08385130e55844ad44d7a5ee122c98844838e121b821b0ca150a7e1a7a05dc83d017615cc482836113c20dfc1c18e8086c315cc1c0838509ae55845018545017624142c088ad09060d841c185470c52284442c87bd144a1c9428588271de227c2314c5730176391c48245479c8e3902285c3610e4a228a26bc57301762414723857312ee02ec48288ad0a8e2874508850b1242135c2a1858109060d8424088270ffe2854501837509b227222a3c5731422150c05d89050b0222b424183610e4e14547908a030c52151c40a462990be07a44708e67139116061c183850d621af49f98a108177223c4568573107a02ec50e81e309021c9c45b8497102a207c3e485810d620e0c1c286bd1422144c40b876f067e523c3e5948511c20bcc07894688b031c9c2a0848306c2151e412892109af18ac51240bb915a15cc41e84d70176142e3928a2489af0e0c1c286b10d7a142c50840bb915a0d842b987f9107a22dc241838107060e1405d89f11d32248451285b911ba28443158581140502ee2b9883d144a15cc41e88b10a8e22b42b9883d09060d84314816303be02eca0a84d711c22724464c4e72de122de1c183850a4214b45088a1d29ea142c0df9436907b196c45648298a6e14e44f047f98ae622b441e87f90ae624923fcc17f12651cf639e80728ae739dc2b945819052216221ac37f0706188c21a457b83ce55622b9c7f913b21ccc1c0838329da27ac2af888f038607d42228a0b0ae623cc22888828ae7223c19f8525115a12042c285730b0215ec45b89a51196271446449a58e522692505c8ad0e5212040158021004e006447888c30a420cfc4d2c3072bb922de447833f03c222b4394816b07020e14ab089a5116e0dbc3e387710f7a06349e980f51191228e31496768ff327644568a0b0e4a53b447c89eb13a214dc0b1888f11460cfc3fc49d993d6276250ac4692c8127ae1bf83831d1527664f589d513b227ee22f889693d722b41c08383070a) (ReplayFast.packedGroup 6 0x81492281f9047249fc83985b30b2600d43bb8823001e4e84142952c81b3082410381ab05e608e406c89ab144622bc39681eb06e601d422b845f138e27bc50d975702d2264c199833110ca1ac40ae88a312e905a606c81ab0472288c45789ab048618ac39681eb08ae27bc22f8a1b138e5d5c500845d13be3a64507807501720d940b586bd294219c4184897481b306ac16880d903d6079c43d830f0b690366104820701b21ac435986b5066626244c7888b08ba115c22f897d13023a644c640d985a21c8c0d582f306e608e406c8309061e05a416a857d0b6b221c32e88aa85ab090c31582d48afb0b543df872304860d9403a8825113e19bc33c857d13f905a64b8865d12450366168872303560bcc1b987bf0472090c06c81690c5216d43158671848602e417983730f8e0d94338807508ae0c2c0de88b512c2259c086811100f225a22dac5b512dd19c612180b90f7e1f1c1b28209040a01d422b845f104a06f4335810d05e225c44b0896712da19b4bab89688c53090c1048205115222243158d6b10ca221444e888b2cde22aa0b4c2d10e4606ac179837301b21f1c0b4867110f621a43df87af0f8e1dc416881ab047218a44438899111606b42ef88a110fe1bee29395288ce30dcc3df824306ca01d444f882485bb01d40de416984860d9437d862b1152235405c810f037903663df87af0f861eb416881ab04720bcc12182090406081c0d8815d0662036437b862b131e21dc1a0816702d216d44b782dd113209dc8ee889720e516d644282d5943e19744a540d98412081c0ae8331036a06cc3df879705a21c8c0d5823904860d9413e827b104a16d416a88290cf219b4338862901b20a3c18d907d2a5a3d8c447428f92b222144c840d98412080c82d91eb2a5a1e2418d80d9051d223e01a820d0cca0842414c7bf0f2e06cc121827b0412081c0ae8331113a261441489f885ab1efc3cb81b3048609ec03f827d0412081c0ae83310f5e080c1028d6b05aa21a444588890682059c18d889923d6225c83e42d5841208146b587bf0f2e06cc121827d06ca1c8c0da88250b6a081c0ae83310f5e080c2be896f131e21dc33782d5068247ac83e92af113200d4af1457d8f7e1e5c0d9824304f60824103815d0662115c22f857d105225ecbab898090530d0418d907d255e033431c910104d24ac22bec209040a35ac103815d0662080c4dd89e5131a25b41d48341063619bc95391eb20fa1d8495742d18cce24b20d5c2090406229c45b81ab0486082410282070e4618a444788871272252c0f595970a8a18ac3e387bf0f2e15f40ae82d106620bac41489268afb090c44380b906ca082410288b30afa06f2447c20904064de20d5c209040a081c6b588ad118622c40ae83310356254c4ba8993067a223a0d5c209040a35ac45688c3116206ac10187230c520dc43df937905a31e5c104820702ba0cc41218365110e248c4a58927285e18ac35a831b104a2154168929a918708241018205116e18a47aa8f111ee23b7416682a3124522de104820326f2254a458c8ad041208146b5824306ca081c4588953144622bc4ba862b0e5a07ac17a95590f8e1efc44f88b7104a0cf43588333132522c64568209040a35ac1018629116207847fd87c70f7e1e5c9bc88b2916f090c1b28209040a081c17a929b249e49cc1698275037922ce12183650412221c491894b017218ac0de827d05a60b3c94d48b1915a18a43918209040a35ac121820326f2221c491894b11ca565c31585df0f7e227cacd89268c530d2c31448ad8412080c453d3791259228e3df824306ca18ac3968825113e19e444e489f8f7e1e5c3e38365017207ac42a82d985b206f23afc1f30ebd226e22e89988b070c8c2c183249133090c104820303f20814103828324de47ac92492af064641f4120821d1c1a00d4bc9877a912f00d4ae9488f85ea2ffa314c6290bbe0d2c1a688e4910b0824102830b0519220e3f28abc90fb11644774867807a5692432c209040a081c19983310e1258fa2c1c24110cd15f608682e8899f08241028d6b0b0e15d42c1857d28ee0a34267483d82425e22414c66b2b35161610182050b09209e18e82d305aa50523ffc4d12c891e4e3c988a48ff3117c22b89e48f9723ec19f898c8f532234445833f10fd1e4e22988988e4307acaac46c79ad613ca34fd45b0215197e27295788c5324b44a98341124d17be1a095968a1714fc42c43618cf20d82203c6b529e5090e31482430a16238a190d21105624ab2121c90701f62434483834903c2246c396865f06de1efc3d787c70ee21f0c3d486290d5e242c0b19485080e59e419182c906421ac42f7803b00f61a7c12189190f2614c43ad845f2bc11abe104820706aa51f2203c90d120e0d240f0891b0e5a197c1b787c70ee218a41048205290a0a0c484840712321ccc34f870905e204340e0811f0ac222cc2619666880f08241028d6b122a24341a481e112361cb432f836f0f861d9c3148531080e24444598623023e51cc178469f921a241c1a481e112361cb432f836f0f8e1dc4a42869f0c521ccc13386dc8d3f18a448d86e50c46244422c8525123238dc48b465f921a0814180830305ea22cc48e8d0f121118a648f8667120d177e104820706a63ab22c2c30f0b03179411d450b92360d6428585738c4602cc363450b910a)))) (q (q (ReplayFast.packedGroup 6 0x116c5094115801e15cc06c40cf89ba577a060c00f040e036410180bf08be11744e980b30c4609ca05fc00f29da0362007c00f10fe036447f845d0f3223ba05ec029002e0422007c00f110e02f410480290406005c08480fb22f60ac48a540bd801e082410380d928fa1ea2007c0bf017a03640078733018204540678209040a35ac12181df01720364103947d06ca161c014862b0e5a529c3df80750f2e50bc42a81690e8a05740b1869f131105a6121862b041208146b582cb06ca043417482f10cd620940b4820904060c748f58239255e41f4af98f631c1905a6104820701b251f44c28111117215744bd4115841208140608d6b048602fc05e81df017203640078733040e51f41b2854302ca0454315872d294e1f1c3df81bd021a0bc433588250d7a261408888b928d625ea08ac2430172082410281152b2e0dac39482f3051a287a08ac209040a35ac4fc854304860d943e381bd021a0444174830911a9030605f80bd001e082410380d928fa030408a8169131e25bc50f86bd0e520bf4337959710ae0a0c4a5416982ca150c27c824303be02e4104820701b251f41b28587005218ac39694a70f8e1efc0de879710aa05a44ac889f05a6209495684fd08fa4aa20b4c2430c56529c3df879710aa50bc3d7872d0a8602e406c873306ca1af49ea8825104e25c433689690ab213644b04115818202fc007811500ea090c0ef80bd294e1efc396862b01b2003c399836502d228344b5866f104a1ac422e86e30c46273a0b4c0d91c6e003a08ac0d90e66033ea448a088183036400780c10e66161c01485590abe139426d81bf0d3e26e2060c0c1048602fc05e81df01720364007873306ca150c0b280cf294e1f1c0de97330ab2139426d8cdd117d033e13480bd01b25b9431189d6818302fc00780d9019e03040b48a08818302fc08a816300ea03020b4c11502c6077c2a180c112de5dc44a5411581b2003c0678209040e51f44c789890a86059406040cf8e66500a060c1df017a090ca5387c7022a02e41b281bd0182033a08ad733001d033e121862b03be02f4a5387bf0f2e215405c827b0f921cb4104820701b251f43688365040607e445c88b510d6090444f821f104e21748f592b108ba1adc14540c1801e0364087811112d2136c04e40bf81b2268c05f82690dc902fe06c8203040e09cc311889a817b082410380d928fa02f44bc8349124d02f619f83431259003e00780bf1341003e05f89a3001e082410380d928fa02f205fc00f0412081c06c947d0f9602fc05e88fe817f082410380d928fa003c19f87cb131e02f622f87a8801f05a4067800f12de117c444400f819e003c104820701b251f44c78209040e0364a3e845f1115003e1218209040a02f49248283001e18ac4a5400f8412081405e92490506003c18e831b0486090406781890a820d9405f80c104fa04543cf879d037a0b5c37e40c1819e036412180b90182188c0d5899881830814121800f0182080c8e580d90da20094103827324be166411f8615106a20fc9dc8785157a38fc92c876d24a908fe1018207059e09ca05fc209040a02f49248285050e003c18e831b048608fc12080cf0a820d9410182070e5e520408987c70f7e02e405f8771104a19dc13a827324be09dc167c3fb2d9509de1028203239616640678189001e036436881f9107221b4168887284eb081410191cb01b207e4311826921ee00ec0d588732c1d06ae22c88a882275204a06827c817b003c121823f0482033c0c4854101b21b441b28209040607e413b8275043e06ac8f580bd0e5e52043df811305aa058c18f83fb0c4621b441292b10ce60a2e2cc8838822752043e38209040647ac121821d0312150406c836503f206f40878113059e4a6c145862304d2440411c803b255e41f42c98e0d0e8e1dec22d88730e710a2e104820323d64ac42cc820704e65b2c83e83fb0e8e117c48741ab848609d413b854106ca0c6c08a8826831307bc0f188ec822b1cbc39589a2819f05a44b6800f0486082410380d928fa263411f88fb0356058c43a824306ca07e44d088a50516284c66680b90f8e01d43b88763037a0624067810f022a044c019873c835703641018207012e09cc31189d3013222920b4c1ab114a06ac4d088fb02d2274c22e8a1282d308241028d6b13ea15140f0820701b251f44c681630486188c45280b902d21f1cacb836b0e520bcc1468a1682d303641218365041208140de810d02d10b56104820701b251f416a897d02c623ba16ac45b05a90c964bc816311d90b5616a816310fd0b56104820701b251f444542d1840a080c8e582092492036436881f9040e0fec311827324be025c2f68599031221a430a80d3007e4f5c3a041ab81b206ac31182d105aa266422d888c85ab221410482051ad651b416a84cf06124e4216ac885041208146b5946d08b2133c18495da85a303640d5862305a221f447f42d18a62275c22f889483571b9406c4169aa060bc2007c169001e268447d8243114a284ca17940d1999003e0b4800f017b223422f89a2801f003c43f845f11fd003e06c824304120814103833f02c6491493794810f7e1e5c3d783250de21aec35b827b017202fc05e88691152003c22c9273112a0b3431188892a060baa0b4c209040e0364a3e898d1116117c4c7400f840e080c8ee820924de) (q (ReplayFast.packedGroup 6 0x288c3d294c101321f9a014c8ff001e0cec10480290406081c00b8239061e2354080810f01e6410478289bd0ac620ac419878f0f0a3834b59958105923ca205ec025001e0d643d44059858e45e2012c28f06c6090c00782090406099c132811906260094374872d0e3e25744d5828306b20c9447680bd064e03ec8c190cb228e16542c040258232003c121826504ce18ac03f828f051a0d8c3bb8029003e009400b805912ba059c22e88c482cf0a0c189800f02ce0d64398832511da06d40ef899f0d7a06e20b3c2830626003c1ad89ab0d6a059c0dc816b0f3e267a0dcc2430172003c19d836506461ecc3db87b50f721eb43ce885503f206e437c82da83f30b6442e416783da07944d08cc51175016608c800f04860994133862b00fe0a3c146836301721ddc19d836503d60db478a87c70f7e1ebc0b381f9043a21bc4ba86b508ba25943cf896b0a8605ac0de959b00b219942c1421d801e04641b1828d051e01fc133833b06da1efc3d7816703f209943bb952108ba08743cf8667141d087633389de83f3003c19d83590e6223a4a9081b511ed059e146800f06760db43df87af0f8e1dc41b181eb0626099c147817f06b61cc40b381b5286625aa0b3c163001e0cec14183230d621b7208cc00f04ce01fc1468363067604641aa837f0e6225e41b68167131206d636186dc82cf1f1c3b881df001e0ceca194119848618ac03f828f051a0d8c05c800f06760d9410482070cce26ac4ba899303d61cb41b685df0f121f1c3df89030a86059444f81bd104a043c08c86b111be280419c830f09c650ea03fc28f051a198c1b1800f0676090c1b28a1f12e218ac03f8167132206b45068543134e1abc396836d144e1efc44f94e282cf0a3c3318971143e0a341b18777001e0cec1338265134e0db43df87af2a42283422e879f13b501fe1218663143e18ac1478971051a0d8c3bb800f067606c40da815d00fe269c396836d0f861efc3d681f913fa059c4c8828305b619ac65b89c283f3090c1b28209040e19e4412968b0d620ce44c8407f848618ac4b88879001e0cec13289a706220db4a978f150f86087c10e87ad00fe26440b3c1ad0bbe28340b2890080ff01fc0d882430412080c0fc828302ce090416d91e921fe19cc2ce803b28310a3e146866304860d8c05c87770872003c19d8365041208146b58885051e287c4fe89a70c5615140f5872d06da54bc3e387bf0a0a06f418f88250cd64f2437388da8a0b08141048d6b110a27f4086811105d20c2446d428f8596003c19d8243110a0a3c50f89a7035a177c357836d2a5e28344808a270f8e149c0b2845d0d661ef4282428d8cc6082410282f30b0a0a34a3b88db0602269a2c2c58505ee0c044ae45858cc61f2c3fc85850fc6265a3fcc8bb05ea22d23f1c2f512c11f2e4b882f5134d1f0633f86a88f57383401a877b0f061df49ce87510f274e9caf982cb0f2519be088873a8cc30ac495190ff0b03106c7989616894b0824101820724da0ac48ed4363841208143d5858111560d8c444947709490d8e33088a1115216044558725048618ac007833b0cde0d8c44586af0f8119862c088ab0f5608241018205035a222c33087ab0b0222ac252c87b060a129400783590f8319744574661825e51dc44482f90506491c8f486612e1a41ea2c0c7ab040608142c08890894b21fc014801710f6040407984a48f5722a4007833b05e622341b687c70ee2198c4558885061e222443d87ab111606b43578353114222bc43f86fb82ca1bea3d5c87b021e003c19d8283074e058c43f83590cce22ba3d3cd6b06211e7e1f084328eef1e7c3bb89a28f3f1e9c3cf877703d627a44df84551426003c19d848111aa1b9c4fc84d9013a1ea63338a228f4f1ddc4a5479f91521dde3bb879f11221e9c4579577013a55d4730887b098613640ed88ab111a392444e47a78cb65d4c455479f88ae26d43cf89ef0cb65d4c4f6479faaee0274aba8e61118e130c26c81db13da267472489e28f27174cad880728f1306b43578a0e8eef1fe43c9476d8236054a3b1c0631e3905f60be86cf2afa11ec19a47478ce206823a0c1f128d2067a39ec2b323d51ce6062802c8e57168c023842707860e6225cc4b91e8e1a0c14d471792aa5dfca2e46fd8e221c0c35346e781ee0c0426481112c720daa2ebc359034d175602595a88ac7175c2b185d48d7700cc749450b8a1602ea00cc0191b8d1ade00c96dc8ad300642b4469f8032214233bc0192ec509c600c827082ef00640bb4671803254222ecc0190bb118a600c97688bdf0064a6f45b580324d6a2c4c0190e2d15f600c8ea28ae70064a69455d80321b9a2a0c019283d13f600c940689f300649ca411b8032046a267c019272d00b600c802c896f00642c4448183ea5b9a1d3c7c30f7e1eb41d342c982c60a0c16487a70f560e9e3d7848086ff003c357835911d50c760148017020d0c6e085835a85af07ac1b942d58e4617ba169c49306fd0b463918e00859f137cbaf423f8e5208fa0c4c587031104562c381148527171425b428b89ce344a143c1ef0fc50a16044876c84ef136c4274275884a1f0211fc307074d06ae0ee94ae83131a14b4f41698c62598208ac6850525036619e8bbe81830314b6440bf83c259ea007c115001e22a444a80bf08b22292007c00f01b2030408a89d729da) (ReplayFast.packedGroup 6 0x35dc8c048b786721b2445b437d86fa14cc28c8bee8d531c4438186a88d9b1b24366869e81db03b43f048df8d920ce2301c7090c05237631486a487fb0ff489846038c0622ba367c6cf2ae5236e337945a91b30f9422348d59ada4f02468c0d10779232e01180c69193579414d48c78e120cb417642b3a3d20acc8a443ed89c20fb205ec1a9017923162508762843b320410e8b3c918717d436484b6917f2f9c34384b685ff2c7417f8c5e90ef21dc6a848bb94e628b417d8a6e8a8b151426984c91a8d087e28a821e917307a451848b78d9a12da45ac4ef0e625e022c1c58328b522ce0f881a09163464424792e6915f1a2434284b6863f575c18f48ad82ee14422e1d40f08b62b32096c5c30336065c09648ab8d361a842a648a9999e0be4694489d826e2272451c8a30d221a4c98c48a78c521a9a452c14502960762451d2cf0d1e4b2a253c6910b1e129a450c5cb09f9185e30b840a913f1a04353489d8262467244dd08b2df24b2a173c21b04b6177c17385f3096d226639886de912f4bbc24f9194912b072c448c1c30345223e38486ff0d4d04b609681d8911b16cc92b488b83e24eb2444c2c723090a5614a84b68a8318a42a04887a41610ec90448858b22507243fc4472b2521f602a85b31fad1bbe33881d88957038401644a9903220543fe8803095212ac37781b10a05217e262885f2a265bd243dc87b145a03ec515487b81ea03dc523487989fa1b7243bc2f919a921d617e884490e705dc287486f839a07140d0486d830a1b645d0486bab7e0832434cd4105f633ba432c02705de16ec2f3485d8076360a42bc7150e0e1aa231ad5e10c6a1d52195c32b065e09ca428d1b3058e48aa427c5df053517fe2ff83f8908f1b64309483984e21442414c54d0dba33aa413c5330a322f12411c1750059203e354867b05351fe604883f68ad305cc2b447e9838653923f1c369023e07623e5c1f527191ee6aaf86508e7b34e439e914a8f6f134c07b83010e5e0d244af47b580c201740ec47b3839650449c5862f08911ec62298a3c839f00dc20a81ce8f53163c9cd479fa8ee517423d47958046041a3c4c661032a0762092c4bd2886049408347778cfe138c3544763adfa122424d91a482730784180813887eb0c3c0ab43f387ea0fcc2ff850e8e1b0764338870c8e3719fc26f86ac826b1c6c09a81370266452209ad059026a40ea38dd6d920c9034606887628e270344bbc470d81a251e22f9c0d10be51c160688d3a8df3034471842e581a20b9235ac0d117851a6606886988d5f0344b52467381a23ba2042c0d1010919be06897768ccb03449b8466181a23d722efc0d129f9170e06895408b0b0344aa7458381a2555a2c0c0d10b851576068855c8a8303442a0454f81a24dba2a6c0d10e35076606881d88a97078419f87e9290915260f083492ed602fa2a2cb3d098a2cea146d5550519150e39a84db0f610f6e2b383da8a0b18e49ef44bb89a632ca21ad55108690c660c0831889733f4421d87950fb512963be93a72c090e0626884c719650dfeb8484c509a62d221bbc5dd096d0db62f28b6c86c7108445e4325819a0642191c6d506ed0c7e51e8a39099629020bdca2f05ea28c2068c0d102f5087617b8cd483ab0e041ad41cf819a203a0dcc1b91799071e132843281a31c1438680d1038e1b72068c0d10a92152c1ba81cf0a2a147c5fb41cf8a9615241ba8bf10a562fb20e3c62304390346068821d038e073c05981a081a30c941ac9603064a067407883630a3e0c7c2a4854d0646331c73980d103aa3de42498ff7029a1a8c27841d58a92354c0ea871305e60bd4679823105dd0d8e18f83250a92152c1ac8cbb0cce37a2193c1e70cdd0c7e18f8359064b08740e381cf19450c8e2a4854d0a96377c2348de8863f14542a5854f2c5e087e2958ade843b1c3410e87050dc2087a10ec21d06b2087a16dcd9308ae36b2164c92f1a6a2cdc1828c78843f087c2a4854b051f0a3c1648da485b313142698b568593147c6d8428f8a5614546d5428d84862f6c28c8bd28487146c2998daa843b087c2a5821d048314b428a8bd2843f087c1ff8240843f57e410f4241848210447d5424184821064ad08e6e8483105c1ff8ff2843f152c2a794132c32087c7e184231cc5087e20e841f1d0d08762a4854b27a22f5428e8bec84071344a3a41f988fa1afc37041bd8166069a0dcd6b7176506b65988aef06822bc20b5d6b3058e5aba0b3d0d9058e43ca08cc4c30232114ca8684c51b362dba08cc4c3098a13445af8d9b16cd043626a84d31b9502f625c8125097501fe3158846804b0094443802500fe090c05c8777001e0cec4a9835906aa24b4472892703d6252c315872d295211743e387bf0f9224d43cb862310aa099405e879f127902f635e810c80ff0094443807f004a1ddc1fd8243017210e4007833b129624b4315871f03d6529c3e387bf0f921ef43cb942f10aa02f41a989270d6a043449e8e9908be250a086c24306ca0824102854302d620940de81f90cd604341788922817b1b44007835b11ca0c4c0d687e7298224f203fc025126a11744a54029a1c20ac487f402586c6009405e88ff03be0a3c4b7807f051a198c3bb8439001e0cec10482031346099c132836b0f8e1efc3de87af0052129408c828322fe47a42ce86608233263c0d686af1412))) (q (ReplayFast.packedGroup 6 0x23fa599d191058e4802580cb0115df2ccc5778b3c96670c141808d5096634df488c92fb08464bda595c2ad058a45e2580c84519020c1c58e4aef86062dea56fc7090b952b4e96c94e724012b068fc94e7258929e6a2b85d094af02b405385ee810b021405a4a378c8e4b922b2c5990aca0852513ca27211528be1639042944f03348854a258cde11da50bca1715a6131c5714a23854e47b2510c2bd054e415a50fd2f509164c3a50ed29d056247ea50dc249096d286600883bc942f13442628ad687030e044224a15908a134426a8b1c94274b5c45e91fe94234b1445e91f891d7165c0e741ad835a23ac5a1833f1665283e5ad8a0d946a115c5aa43b7aefe0eda4f8c04b0cc127be4f889ee9417012c2da4a098b7a2342316c62d0525281e31c8562877322bc17743b7a8ba0edc1dc85c505dd018e175806305d128160df94f68fdf00443f74a03915e0baa500c55322ad27f601b8041208527eea59865093f3039414f49f780965d3a4fad205058e0ac48ca8b2f254527ce84b86d3213527c615e82b9241d222644491f893df47fc16192ca93db039414e49eb88861114388952a93d315f422149e7ad6237c247bc3750a5623da4f2d6ed1a6d278e6378341198d278619e834b1a21277e4ef8d2b069e2eca4dec9bd058e47624efc34b06922f32367cd1727aa375212ec6cf049e09721a2ccff068a354a4eed5992e86325a42dc5150a56361231bc63710b5276e22e96e290b7216c99c841b22552766b94971087e3164c2d983f0890b121424c915293af2a7422b8d2c925724ac4eb8ae508ae37324ebc45308be2b424eac4c509a62dca4e9cddf09922df24e8d10921e5273e918848f22a904662698118939b106c92049cb88b2113c65449c98fae589a4e3d0cf0806466a4e2d16f22c6466447a919a938703ec07b8af487070e0c63c8b95069a32924e0c639243d26fe16182ad23d926ee90d8485243126e624a848525e51cf670b873c87070e0c69b834f17690e0e1a4838285b30b646ce84c916b126d69788403223126ce0b2850093570eac1f184b692b707244ad49a78f62117c6b847d9801e06743ec427184e2143a301c7110c05269650284f093470a74319867292572ba46f984551ba10396072892a9343153c08348c585624a823b1c8c5093e1d8a4cfc735168d267638a87070d4d133653f8a2d099a29ea4ccc59329f6084247cc0e901ca23e414c49978e621a9a4caccad07f10b6e16d940f158211546ca4993932611742278a7893272a042288caa932332646508453193d263eaec978514f2114c53f438996e20e22226ccc3089a32aa4c6c3072ce91ec651f87b1146d12ee26484ba8bfb111422181c303a217f24c5c93708be114cb688a9e931328d45ad845f16b1261e1b486810be526166508a7708be327a4c1c56d1f990c7e18f845d2bb5260672c84211ef925fe87a841b249925f639886e0865f44e40c091be830f0cbc76b829e80ef1b640c3807692f725ecb938b7892f713246f349798a5a14ac5e642db85b62afa4bbc7090dfe1a924bac46d04ba3cb24b8c4490e221c2c329857c8323164c0c8496f869a33e249cc93929ce5dca4b6c1c5033d25ae5f18a5708aa2fca4b4c57d0891259e384870b0b952596283842e92c722bc2f749618afe2f7a4afd19d093e4c5a4aec2c329cd256e0e0819e86fb15441be45058b1a141218cc2c1063125660e1943092a7079c4a9476583ba1d92298c5990c75090e29882429223193c488429383c64f8a101c7270405018e031829292af00940164581843616024aac1df1d891cee0f3873a92a7131cbac476582221d924a7c4d513490b961b482e4929737dc7a345e9868617a24a3c1f12e91250e69a865b1a6d24fe29a8bf68c2f444c20192e0852b0fec30b417582ea0a5249cc939093236f249cd331093e469a49bc93712720d2c1a68b9a927b0b0c15691f291d3354c29a8d30840b23a410282e887ff1064208911887fb0ffc1fe493bad522ef249ccc81069e2ee249bcbf71aa60d246634513a8be144a2f7d66d0bdd24d61808b50915322a417a969892670c0c17c8cd0926336bc64f83031a61095612a961e843b08744988b1d05ea2caa498c2fb0602317a497d5a305ea0c04593492da5a2104c9624295801e0a5419b492b81d2076216fc2df2a024f92493d2d7279a463a492c925124e32041a18cfe924f3acc1a48c6e924b2ee47598baa92475b04422429584920a5419a435786ae319a490c0d91a09244e48990a2923f2ebc6a4491d899e12f248dc33f1a1924662958d36918b2314a418762920714a44814917972631dc1a68c96922b133c258806692274c6c90887612601240e295852d17b50ff6481944707f922fe45f854c92230cb414c490d865a19ca485c1e106e51b8e38586e29213128424792f28b03096c2c0490786f63a42373c1e70dcd24162c7887c9207511c895490182ee143247fc1c9012a13e247ec33702ea213c19943ff88320ffc208912691f709046d2852117a9090629482408d0f1a1c2e548f986ce0762413c0450cc10f561ea88270a5a2f3247bc51517e11e1e2d987872be523d62f88081087657d47e848f380ae015492b48f1993e369c63c48efa236103c9c448eda5a2442c21092c491d706b458048e9915e0bb2473c8af29b52396025974091c722bc17848e19eee) (q (ReplayFast.packedGroup 6 0x7e606d819184720f42073cd031a71036e11c822f04a6098c133826901ce069c0a6840d03221a3418586a111425324133825304d2098c756817f0a0e036c19081a701c607e44ee849b119d141e75681a702fe036c07181f913ba2c5463b8c912a92325a0c8c1a7029a4e1c0bf831109ee13cc1b481f31f9635ac2a7865119de041c01794ed03211036133826901ce069c0bf8239045e094c131840d0d1a0c2c35084e509be17ec45080db9a8e4e4c2ce82110f061df43e993a713fe32ac2e985af09fa036c161938307fe33aa06dcd470b3a4e4c10887830fa627fc5f9898f01b6261428383e1043e29fa27ec00f0c3e13f437048cfa40e0ac495248a1aa3a2cbc3dcc64f2a991d96007861f114117ee0d3800f01c607e4afe945f02e615e42b889610c9a069441c94eb038a17ec6a4440d834e05349c392e302fe0c441b4840d09b207cc7e586af0a9e041c01794ed0abe1c041788cef032325841fd8d470b3a084445e87830fa627fc6b98d1b195603340c8440d834e13c46b580e1127a041c679956100260ea4322974d07fa344a06dcd472726167410a87830eb61f4c06d8d1b19563e046b98cd12b4a103494040dba17e135c6a08f8101b5141e6a388bd119e0fa668d80cd1ae5039e1798cbf0a0e039c185830f07d2094c13182670ec624f4324873d1a9919ae1548bb10a72321a1f4c4e509be07dc129826304ce09a43b187b91a76119c696873d1a2e2ffc525845f1775039e2838cbf04a6098c13387631a5a24f439e884501ce0fa42738d4d0c93245c68b43e99a5e345c5d8969481cf099c1298cbf0ec624f4283826304d2013c11782f3062235ac1f4847708f2192407382f087d3099c1298763127a34b4007826304d219ac310861b12ca22bc1f4869b89f20bc2335cd6b0e7a1d8c233896128b6039c178866b0d36345c1ff85088d370aa45d881ad0eca31f2283ccbf047208bc133825304c609a430f86230c3223c42838763127a1cf4656873309ba23fc3704507997e013c00785070d421a6c4be870b0e1e13f436185cb0ec635de2588a248a0f32fc283876291431b8438588a091e31864311861f04c609a465f804f098608bc129826705e61d8c49e873d1aee141c2738d2f17e623c26bbc97d09be23fe3618e3a8a0f24f4007831106d222bc1788d6b0382074447f84f10d5e141c7054d73891244a26b8cab71b1e115c6b94d6d956e11746c74d43954e115c6a149ffa17e27fc0668db9278e4982467d0bf13fe4a0c06688ce9a8f351c24d97749acb0ccc19886ff037e15826acc0cd21c53526337945e9957126c6a440dba56a4a0c99580db26490b4e65582d29a9b325c29c8b929a931224996491b923634aa6a3d2332439350699b848b26b9346e24d8489215133ce9e28f389957124c24d8caa999f099c681825304c609a46678d2f1d5a07c40d2817319e6188c3dd8cc18a2a14ac6604cf399e6327428a8c9e999f124c66747bb8f760d161a2834b067a346a69dc26304ce041439e8d2e9a07124c24d92f4917f048425e8701117d278e9e08b6c8f77278c6404351a52a369c9608351062a196c68141f9a91207e21a8d139252a48e46d392c10a7a0c543c087bb06a134b6aaf86511a590b4e1698e549a734c5c24a92f69a5f34bc294852d0a562e543118ba09a5f2e6c29c8537198e188c64f4d2d86660cc4326961c9a2f34bc8cf4d1387960ea416d48fb91f6147429b8bec923314a448c4d1188be37b2686c51f1a0b2b6c6e184571bc933fe0b9850c99f32fdc28f8bec917f1c2438888be99e714a428e8cba99e306940b78572927b24f43284cef834e5134b14493daabe4f6a1d7c61b075e556c2ef8018864324f41904cedaabe549a3dcc7b90ec60414a26951c99d722f40c880cd21393376156905699b70b148ac4409a19e10248cd4cd58d1e43c202dd3bb00b53346ad280a300fa49ea666cccd199f0ab471e4ccda5560ac49074be192d6295422b8be08ff31c243888715117d17de2fb87f891f323e414d4cad9926322422c8c909957122499447b98f723c3a654cbf31309328e908914b0306438a611c3fb2a76285c22e845b098e376a601c3fb10a60ff25ffcc5f19662c745cd86790ec9133622f84c509a628e225dc97b099a12ec22f8b1c97e73c5c6eb4bf1888a263a4c5c92b131e262c1a7896a97df14bc28b8d4d060e37ba5f3c84516320c1c63d4b3ba4220aec8cf4b059806308c1828b048c232cec3084bdfa07242bc211902c96af2d5c3a04bdb811a15ca5e9c03700aa3a825e2ccdb1ab12f0e6908d65060632225dfcd890606349253cc0550b6629e25d5c9031c3236c243bc877108a320417e8c5e96f70afc153917a8117022c4524b7383ea5cfa5b8c4fd0dbd21de43b82f5060633c25b7c11b00cd2d7e45794ce96bb35943318c8896b70bf462e4b4b969638e25abc0ad014e046ca3048a98a5a369a057c8a9015d24ce69a893318f102be4228c5b05fa31da054c0af0152046a5aac0e10ce519fe33f961282f705ec45d4b4b8aca383a1b0cc5d18d6326c64e8361194924bead1892f166a0bdc667488d8b62223236bc6d50dae4bba094c12916952d4670a86d51c7115962f68564968f10848564935968e5a6c49a884496970314b664a4bada25bac525491793be245a5a3d6c71a512d0e04683f696774f641c54b3783a2) (ReplayFast.packedGroup 6 0x942d38443196e177c25b8de70b961c2434488fc996f099c13481a704c62ff474e8edb058e263a335c2670be6030c131873d108a196c70044b3845e12ca241c5f3019e036c1c7861b01861cdc13a825304c6099c13480250b4e19ac2c48483127a331465b84b71bde0eae1d58631088537be0d388bf1a720e026f3c309053132de1298267127a193c65b943f066d32de1338269034e0aa48dc898584ce09a40d38263262e38ec697448384ce098c01280cf0b4e1cf424183810ff232dc4c7448384ce09a40d382630e7a34bc2419139237e060457248dd84ce09a40d382630e7a34bc2418499233d19ae13382690be6069c06780db071e186c061827504a6098c01285a7062222bc59b822f04720f3c4a582f116da22fc1d5801905220aa48ce90a10cd6447a45fc98b1c76263a2f9c0cf01b60e3c30d80250b4e22fc0a680cf0b4e009406d861b071e099c13485f30e221c2c11c8cf1079e4b746f786528be7033c06d861b071e030c13a826704d217cc9c384470a9922fe188822f1bcd17ce067825304c6099c01285a7020a042407080df01c60cc445f82a909060e0424983208907098c1338ccd1a5e4c5a06dc0c30e6e094c1318267019e169cb6f862512c238c41718e3d01b60a62171c5f506ce4ec447e80db86d20b8c2f940c384ce009406785a70c3208bc11c848301861cc446e83c10ec9030e133802b090608e411786190c46098c01280cf130a3ffc1e087650dfe0b6c22484430396030c1fb850f01b6308e23d8e3c930b08e4311825304c6099c134953b05b60f3c1d48e37034e26146118e3f89a2131c6ce4985995238fc71d82412abe261271fd317058648e271ec73d195138ee8ce82c7241d38de3118e319ffe033a70cc447088a18c41de49fb93f64f6a6b0c4e51ac2111a70bd025058e408a700ca851996117c6634dcf8886111402e96889a0b34145f04acf959e11742288dce959f2b9c2278ace9bf3100c47a4c9993263262636cc6d1d5e31f2633cc6718fe31642858c7c9bef2e645768953172137ce8df848f26b137c62ce84049bdf0384083810902920c24a92829699e3012c2ea80e3029205343d18109079e06946788173076257f26f6c311278244ca6f3c8af12352b6e10f8ada9bcb00944b08f0913d20b6a4b3c967096d377e2ce859b0b1e487a6edcef703063a222a6cd39131d0cb6171832d0a9933ce679845908b62ba26ebc739089137561639196936b0b1416190c7082a4532204c409136937361b38296923b1da4b5c891c91b300b439c88d89b6736cc551431f863e4e426e5c1c30ac135066a081a692732114b2789389b8f37d422b8dd29b8b0ac483f4dc380025e6c2314dbf8386157a5becdb10a4a37a257dcafb069e2df21fecf0907f936f626884d5159517f679685fc9b67114c550489180be031a3d9c4490f6622426d6c9db023603025b7cb6f0059369651e8a3508b228fa57ec65b19952bee57d845f15f92df65be845f17012b965cd8a4708be2e7256dcae50a3e2b6a6cdc05724c9365e36393731563117422c8ab099e3003c67889469b2b21146c9c65b1509360e32e8db09ae7033499a48cba78619844658108879b139c1e64c999932328422b8a769adb245c4ee81f32a4935860e196ba9a9326e49834d41820e037c0d24d3d806e010481d49db83e215cc3b648fb98d231dc19f8b928483090447d44b389e21e9c25983108b870534b0a42db85b6170c4ed4d3b855234b43b147a78f4e13c24c2c925177611644c24bb18616089a0cfc1cb0386067a4b7cb691486115c5c048bf824a1c5445f492392462ef248dc795020e13e407082f0837306e448d8bb112dd2ff61b382a897630c4c1a381b8953f349c6c7834d179124ee5fe893a92435cac903435786660aa20fcc0c103f10aa61ab82a917622482229c45308be2a7a1abcbb106ae0aa2682c5330a4e3412566c4571a792b2e3d88b6308ae2de24edc9db1596113c566437d88be0df269cc92b0cba5512689c45f1b4e320a681cd4f08ba2a82679cae508ba37ca39cc0c30e7133be02e8448974f31e45da834319f5292619e8ba6930b26144928bbb08be292454e4ceb852251f2015c7030055334669083491781333e38185ca89071c0424146c7a6ea358a343c6c706210ece1d98686998b1fe425e4cad91423ab2648cc9314ea117c6484cab9ab2416a204c4a108112ffe0a181d8963735b46b345d38ba6324a4ffcd6b12cb24f49e04939990e32e44a98b2291e328b4539895314f51e5600987948cd7033443d46499ad612ce49e956088df4374066905486a3418406690e883f352dc01640e7819a381206dc61f08de12cc35b857d0b95033e13380db0472094c16980e71a5a033c4bb897d07a22772067c26904ce08bc0fc80db05a6094c49e8351034e08e4007831103e203fc0d283d102e619c4afe94650252564c0678cc512c10d469718d6b05e21c042fd41f983f2036c11c825304c6099c16980e71a5a24f45dd8351061e25dc082897d1c2e19ac324435184ce094c169893d01ce098c48b862306a2385c2e9ca7508ba32221a8c26704a60b4c49e8d2d05e604140a48d6106a106b608282d3173e34b449e8e17055206b4525866b127203d404c90d48a0f131c26a8b1a86a3099c073825304c609a4667892506420d442688844881b2adc6c5845f1b1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54fc9e0831e91371ebc08b94ed19524de416d82532a0a4f6ca9f8cd909e20ea44d247af822e09a40d346cf81fe07c4b14951d031205bc0d246c9975e248a312c2c91602116cae3447fada65b6a08bc47f022e17e6331953a8beb0ad46a344d789ae16069c292cc89af351c15a84d68a2708c41e8447f822e32a2204c8c3066d0ffe1d482da841b351c9c9820d0f061d4403983d59a3642fa12cc2a91a5a2c8208bc263022e096408284d9018616044b0802504a609a41ff85a7078209d44f4889b0d9e222452583d507050ffe08284d90a120ffc36489b511110ffe28481052b8e257c69d83ff1675045e131811684df2decaae41178b02045c137825312c20f442d38625276e005445f41178b02178c78485f50186144c12c82690462045c2fc840911361eba204c47f081214222fac51304b2160458885f5018625844c1823b119209ba44dc2c92b8e257c15f89208beb030c4b089830bc6045c2fa85f90462261c39e93b10552226c92791f91be2422a4c3c29b02ea0a62137c0c326f2094c4228d6504dd144e12c810488ff292c1c187fb0572257a137c2a91145096614584e703ea16044b080250186055c7d289592b4e0564a1d854f053651ac37f8335055211fc10c826f04b2085c784858888ff2564ad381570a9e258414d943b02b200949bc88451146178c08b8f090bf2144c23f82690b12012c6a48508930b012433045818b0202724b2c9650fc1141e2838df722264b2c0c0918e9243271c16191510806431a478c5dd044a08ea2c0c4e7020a030c129826311e21604490873d127a2c82490c58111e209a412984e701861364364458191e2139c08280c3004a160426c87330592571c4af826304d2094c30f861908ba1cf44c285dd096e33ac5dd82bd124126161e5823b292a172417384b7087a33ac5dd840892bf211422e88fc92972c141838b0292772e441838aec91fb320c1838b1e91e3098c06185810e660f1c11d822509f91606131858109ce136458881050186094c13486c90e7a06a459047658796573c11d46c9820a21144c288f1164234b45dd86c918d916062738b110186136430f86190e664edc1e083c70022004c00a823b0436089cb44825b0b02213c361937907ee110c367453b81ca0a5a1a8ce3b05860b148aa40d98a762df2061c025019e09a413380c301b207cc1a88425270e3ccc0de92e3034a012cba38671078208bc033435181b2099c13480cf1ffe069a06cc0c3019e169c06c8351084a188c3b287350de6157c3d184db0386004470c88ddaca6199c6b8476586a2188c06c8a288a8b4c9c5488a99067e296a1a8c0d905e3533406742e39276211206cc0c304a6098c1338269019e169c17982e307f61094311861b0902041417883c109ca1364117893911ba041452580d9058611bc1a887e708ae10ec68f914e85e3041437985590ab60c4438086ff037e0704117894b066e0bc4154893d0eca15142594765820a2114283895e85c7030c129826304ce09a406785a705e60b8c1e083c709ca136457084e7197e08bc3b282752dbe110c36788fd0706237646e89c48ecb009430c8733115e1d9246ec8dd10f5261642288f11bee19ac04c90cf08ba347a47ec663159d1b3e42289930cd719ac64d42e381865e0c3678961019e169c31296df04ea030c129826304ce23f439a89871ac20b8c14c85550e7a326247ec0cf0d9e030c129826304ce0bcc188822f0f5d23761638caa8f5f169c31289610aaa4edc4ff80150f5e22fe14e8a050ab51ebe39e89388d9f027406146c988ba19ae58b895318f117ce84f80cd2239172e22184450e0636fa1abc35708ba11446e8454ba242033485145458912124c98744838a42152a1eac45d08a237445f1834d1a7d0d5e6da84571b310cce4eb8d32827b04f450641199bd611a46f040dba33a123c98740c381b6033c2d3826704c6094c06183950c461e8c02581bd0616245c648873d096633b41ea40db819e169c06183950c4628a2061c26704d20d5c0d3825304ce033c2d38263018609d406d868d02321a8c1e08357066613ac117830b19da37941fd838f0906151452589370586036422a837d245a1f9c8f145459226271407b8af889070094697898f122611144f482a929aa1ce2199c0250e7a34bc489898f055227a4364833286af046406783c1018609d41338269197e4e1c222898f061b199c495411984a6099c1ab893d0906033c18681bd01b6030c13a826305e608e4185830f070a25dc6768545066e07240e58447117e263c4c5892b023234142594545ad3a099c1298ced127a0a0413182a9052e26146ee84bb0a8a25ecb5e87bf0f5e12cc2a98af909921b3a259d19f058e48421abc267061a120c0de80db0186094c11c897706ae2372186c0cf09060e3c06d825304ce12cc0708109020e0c3445044b3819e169c06d80c304ea098c133826909664e1c11c8cf1070a33fc223898f12560c8466685531a1912ce06d830f0209120e06d80cf0186169c31289610aaa4edc00a848306160a6a241c26704d2069c12993b10552237206dc0cf018609d4129826704d21cdc06d861b0be6069c24183c1078e12cc335822f0b961c2c47e82a9066e072c222898a91fb033c06d848304ce094c1e080c304ea17cc11783fb138a127c344d301261249f447a925a8b97033c13a825304ce) (ReplayFast.packedGroup 6 0xfa628a852b1a21083e6608cc70a3e32ea028c26304d2014434685e509ca13ac44786fd12fa083c1f483c104ea110c203898b12250fa6107826900a21794447897d09d61394131840704a604141f48d16880f04143d78d2e87d3041469d43af80f601f494642d18a52147429a8de8841f09a402885e5111e094caa692e3034e25f427584e504c600943ca82d10c42083c1c783c1084a08ec0fc8dcf030e263a107c26900a21794012826309861a3426f84e509d6223c4be82532a9a0b44310861b114e1c741fd81a70f2a4e1c37e8605085e125c1fc95fd089226ac31f823b0436083c26b8adb1a8e0b0c1d7420f9bbe351ca73820f07d22b6a107c20f080d125ea758e0885a325842ef420f841e1e0442082d103d20a1c58942d1892e205440b86690f2e200c424969305a23004638976714e1177e65487af2c524de2203ca7f163a07946638c8118de1eec20342438bbe21a20c3d53f0f5d036612180d8811f023c0c342598dfe0962282c41b0a0917ce1838952818b0314a8b43b38c620eca255c7350cfd082610484aa8b43004448a45078ae223821dcc0450f110c7e007867684b31c2c486420d91ee33e2028c11700a210941c7802504b2094c2c48263078e0f042d384e7018608ec10d825b041a0ee418f814b11950ee67a881f91b9d0c7e06187e90f5e2fc2106c25909ce045c061802503e22d5ca9281bd270e088ca8b83b880a3096427084e7022e0fec01286230c36188413180cf0e6e0144217820d04622d7c067831f1a5e2b4c572953710ee152c22f96a6863f4de40d48d47117a0b9e16182bd258908363b2823b0796239c478831f087a0b9a028c6230e6e033c310812f004a1d040f880ff25c617eca9281a5037a05bc02881f92a7e08321dcd53f131d096613180b083f3186c1dc8189044a00620b4cdbd2a89049e11d95cf079d02c608b80b1084a0e3c21585a7024e0fec01286230c36094c06181f9020a18f442281690ab2156c38086ff037e07040e18337012a0aa445183c3046212fc4b18b110a0d05a6061864502d107e60bf8f330c8a27bc12c91ff222607e497041ad8b420dda058c1270322045c311861b0c4209a412980b11e6606b2058c3fb004a1cdc2f980b10c8907e603e81f8816302c408292e3142a2db49bc89650ff2512a322ca150f5e58549bc463d8f5e3f749bc45f58f5e2cbc9bc45f393de096450945df860e334a2b4c3ad1bad14be4b58be108be29421d7c4890be50df6b98852d0a2a294a175d0d5091e44d20fcc03b10d506f633881a4824f045c0938425071e0f1c1e0842b0c4600941298263018608ec10d825b037a13642e581f92a7a041400e80dd03e64e1c38641f98f5e24e442295c711fa115c5f341bd8c42186c31184c3004a13c439b87f902d254f42ea80dd098105a60618623037a1ebc697825906fa4b32093c26304d2049c06781170c460fec302816909b204143ca93871f965324afe86450e3a1c0c22483c50476086c0fc8939108a571c29788fd0c5621543cb88430d2218f20fcc1f914220b0c6a341f9ab8e17d415e8caa82d3098c1298127019e045c31184c307f607e412c8ac106fa033c131862304a600940b48ead07f6096456087bb108a365422f8afc84b3211458095c708be23f20fcc11704c6049c067802526f204140b4c0e104a605a459787b9052d05a631080cf0c461cdc131816911e200620b4c36901c20a442ef89a302d213c2093c127019e045c31183fb04a609a413187af03f22c4456081a704b107e6067823104a60094310861b115e0ebc175412784c6033c0fc84d9024e045a1d7c93d0ec5049e13486210c3600943b283cb016223c44578127077e00640c483e5085d07e613181f8816302c4027437d8552292c49b955f06fa344a0fcc1170c461cdc1348253019e1ebc1fd8025009e13c41d785dd078a08c400c945d23022c445608259131e2c844ad81290ad207e21d7c0cf0eca0f2c1b483af0fc11be659b82ec81d30a6c14c80e9289d19ae11b83ca8c8f31bc65d8cb30a16317a2fbc3092e7d1576b148b2f023e1be218fc2312c6d05b601e8c851b71045e0618263022e05b418f826925c6525a28bc21b04b6157218fc269022e05b418f89610a2e17dc7ff80fd01fe07c401281a502e619c423e8051025e08322fbc02516ad145e0f8802526f21ebcb1480e1165e03fc0b887e306c31ce416d416d84d2222428b816d063e258408b889b1f96230c2fb8fff0f2a51944298a370c8e1fec26c83608bef0c7c4b0816d118658a413481171136222442285170fc20da47e581f3004a4e1c97181a50a9e0ba40b785f7044600b402587fb0cd5230e13481172a62226e6548889863e25840b693792c52260c012811704a6553446185a72abe09a428b879510a61fec28445178a2e226a297c94b1089145e08b831f12c205b49bc962902e2094c134955f0a2e07cc0d2451785922c0415c819f0a5e2fbc28b8b76833f0af4908416d822e09a40cf87af063e258444481f30db651c40b6885308fa226c59085a72dbe111c64c48bf994a31e41a08c6a91372114ae388fd08ba0b22444cca90f5f1ebc15e82b9057e452a3d7c88905860b148a4431f8186098c18f46cf8e021fe218fc11729da32a40129379063e2d5c12982692a0a1b3a18fc11729da32a49bc87af113627bc129950527b6)) (q (ReplayFast.packedGroup 6 0x1f343ea87cf273a1d4c3c946a5930a0cc233bd2c5054e4a920ddc70703750ec613083b10012562c1348e9b0f061f4c004958b0b3e010c1c58413082240621d8c707038a157c42b86a5076205343ec825b0436074c0eb8715008a13dc27883c100ce13040718b632d710ec612b86a503a61c3c38c81d70e0e071438a8561076212f41c0867709220a1455c8447122634e233bc1c50e0e158448e80251322096c10d80450166029c6d682da876324744c880e30922009412d821b03a6075c02289b50cee15c403383b128bd24760e287070ac2264412b86a503a61c5402287d916da12f448e84bf01c60ec45b1c0a70059264638381c50ac2095c352870f039a1c5402287a32a0e0e5cb878571084e47ba352c8570e0e1c544c882390d49264638c81d7008a215c187810513220f0422481c50e0e157c4cec0b305b52646059839690af264442b839b1339264612d821b1322074c38381c50e2a0e6c12b856102b227dca008b6c96c34eac80f4b598abe365a36bc6d7259a1b4c9684b3d849a098487e4b39908a319417e8c86930b0d9c0df81cb02e2261219ac22516bd05560f88b39066a0c3c0aa811b83e200941a98e0728e202b408d4b39861e2ce259dcd671a420d2c6444b3996720cd49c7835319592ce60f8833501fe091c59bc0250b690cd60128b3701fa05c41b388a501fe1ce40f88353289a145c6878b3b16721c2c3198b2f06692cee37f8251066d2ce61a9850d04a23ab259bc17103e20d4c0d1456981be15a2594c2b120f52c1666a90ec960718e48784af980765782086c10d16c52b7e31c920295a700ec1c44acfa3b64814aff91fc89531314234851509525242566c45f149d2b065d38ac117520cf45ca4ac1867e0d246354abf82220774290896b01ea52aa34fc69f111d02160a5814501092a6659b860305dd1eae2d9859300aa1eaa541c26726f1294e20a80cd2ac912962c984a51c1901b6b08806c94a30334a138a49ac225e3247ec0310b1a033447e47918b2e104c3084347884e4efa051c07b0f221d649eb8f2901460d1c31d4a358b1a1744a7793de943317b42f5928a942b5e2cafb4a0d8f2a51c2505c731113d28162898d9693ff4ff44f2c51313751abe35781f109e127862218447078253424edc35900a21b924ebc23704e5272e4278ca0938f11fc698429f805a088c14f49c5850e0dca4dfd4ed1b2d0146311835929da01446cb49bb8c4653323d9c7b3280925b60e6896c936b02cc05693b6934b0e541cb856d1431268e53b8abb146a1b9c54e499184c208ea4bec6dd12fa261a25ac4b503b1262eb9a8310930f223c36e497d8d821afc34f418fab4a540431d40c9836603240c7481da3960ac492446938d2620724b2c1a92afa549a1ecc96507b125ae0b2945084f308f410d827892cf13248c743d989b20ea41ec8dcb089125961d487030e221364afd49639b0e369c693495f9a622d641808c9e92a737f479e8e6a9297055c0fa8a0a927700d472b408b81fe03f4103802d0ce2022a49cd5cf19de089a491cd631552115c6ad4921883e2742197c9212ac60cba490d19d223e060c98b491988561b9248acdd5240d244e21586dc921b41a409991588b831704a0b48fd8c7221f239dc72d0e75160e27896b509ed12d625a858291f70de402b963c91ef06d42ff86dc8cff1b8c33f48f1832e2ffa371c7030dc523864708eb7137523be45e8dc48b5316642d448e9a47618e491e48e78d8a1ccc36f48e1892a26ea467c8fb10d721ac1a48a489197166441148c9980618da461d18d093e22c244cc6c5113122e66688c88915f45f4209816a82b7166c0ad48a7878e5d4244dd2cd255a496c253931a8813003c204450b8a42142a449d45d1a1e13b2367c6cf098122262cd858f0b2a4cea43ac85320b521aeb5f8bb290d31c1c541485385863372427c2f5060633d2424cc83108721d4630484191de449220ec841225a450420e913c9083210499d841f26c921062118421266d0c6eabe831a8bcf15e42b885e71125208e2c7859524851fee84482b120d511364c889cb08991fe691382b125751f8e91f82b125851eee95c82b124491e2696082b124711e0682782c720d1023e0ec80e5011d1d0600783351ad2259a318c2870c611c36143870d03ca2a82334c321082219a238ec9e113c91c361438631167919fe36f8adf16e119de05389da817b3d1c05e466f819a370a334c9bf119d19166d9951b08be2b3231fc91911d118c60f688b88a1b373442743f387e6143230dca731b4e29fa2b4c19702010076008801d0ad117ee7718af08bbf2ca459c458985624a722c0d06705624212291d0830562419228ed105056243b2289c26700a10ce637f810901be0ce2265cabf09962aea24bc3c108890a363808cce81b303641468bd517ee148c5f64179866205e441141f9927621120d6c0fd0a2d067e2c082b9033d045e8d0914b22de41148678593102102c65b0831080a3030c028409589a2131c5f44051835a045c1c784250b4e0144131826904a6009426b80b102ae569c4ac943b090216240ec809503e207e49e1812704120f0c9bc8bf0822f045c02884d6835b014426b81170c46098c134805109ae02c408b861b004a125c11d85dd035a045cad383c92f0610bc39b94170cde0b4a26bc5e50d55125e0288512880f2eb42a2845f2d45) (q (ReplayFast.packedGroup 6 0x95e0eb871904ae111c166c3671e5a090c00485a30162096c0e281cd0402387c7918e4501ce38147698e8900720fec02a80d50342376c440863484af02c4ac942438012168c0588e5083a7090c2ef8b66816302c41668261076207140e6851304ca3b6c43481a317f902c60e2800901620b341d881d3078e054c12b8715078612fc253836c81630cf4166826510d2082c12d821b04760b341d89003067a082c004825b06d212e42c983890d1a0c44058812f078239742fd44b9859a09941d884a71d863e641608bfd08a702cc654433d859a568400442cd8a260cf416684a704b60d9c74184531cfe16cc2c686391f6220cc417878527ae383481e8e452c0e097c2f693df1cb6183c6808bf288a70cf400483c704723964ad38bf0867b0b3412d80550062144c19e8239046a033403887530e8620cc3be8453203e585c77e445384b601542d996631f623c0219ec4a70012074c38a833d07860f1c2f284bf04ae569c5b6433d859a0334166825b0062015403887531066096c10d823b04be0cf428984a700121c640eb870706d21c5425c95370d5a0f0427584490f6222ec10e830108a512e612d8f7b2e323df219ec36706d22a8c54a8a8b15020cf417a8f6e859b002412d8367059a0f0c71a8dfb0b66144c71c841b0b1a18e42e88a35105e383c9eb8f2d207a388a166cdfb06ce0b34796825304b6387471184b91c710b3670e8e0f03ae1c64224800904b637e471182cd078e38d436f8e39083657fa36fc0090b4e1094bcf87f4859b074c38a8257097e0f3c25382390bca0b345b645fb9c0a38d471c8e1d20060e42253c4a70e0e07142b084e528d60da457081c50e0e0d9c1b494c92aea2c441548f6e894f1c1c00481c50ac20f1c12d821b094e166e12f823a894f0da438381c515c21582202c05514a10c8e45c96e10bf50b36ace8008810f394c1588e4480130b34191800904ce38e2004c2cd080a381404383630011021e20282cd010e0ec46fd440584be0c8a166c32304be002401b82cd04b60da4af3859b1d62562c04383b11cfe394c15884a7080a5bdcad88e588b37002416695e70646166c438825b0b6601541b4826717fe3c042108c732b62151a2cdc59b04b50c8e00482cd06461b7c48380cf04d23b647bd8e5900863cec3c187d30c85241e36f82f310e30b347a946df84c60c8a321c5911b71166e5298efc86470c8c75882cd04b6166c1308e7f1ca6129c9f8459b9d62002412d958b010e3a941d88e5b1cfe394c7418273058616cc321823d120e581a191c00906ce025c2cd8f2d049a254c1918f0112ba3e72191c009012e254c01e88bd1dd63b6c2f583228b37025c1398009007a0b342cd87070e1e1b7c4b6842110e2383c5a896c490e3108401e836710e23d247cc86d5031e05fc1544871884200f412d8f8110e21f4411a8f6f01463cba4b6c09704e6166c383870f0dbe096c1b3901f1f3a3d3403d82a902fe25b40b68fc51ed6129c11a8980859b0b3411b958a859b2fbc5f6825b06ce0da45fb8e5b1d62394c15882391cb20b345c68c5918ae0d044ed8c6497ef08e460080090b3e2fbc70a8e131d4e1e0c3e98db900112fc61b48b110bca24ba5f7c00917de2fc45f6836317ed30060048bff94a6096a5fbc009093639e25f8c00917da2fbc133825b1d06294c71c4bef846e00245f68e45049e08dc7028ed300f6166c0e74bed812e0ec411b808697d30b1c15890cd165e43fa485c72d12152f9e0ad83c710452f8e26f83ce97c31ce42224baf80aa1aec34794550f51272636984171b690b7e31c80cd05bd26be0668a4c8f43127c4e4463b8c7245d2037c0cd00621d4c3ae89af00dd091636a85950bda18ec41a878f0f42190c1224bad8c5609f2488d733192122ae185891111552ea6a398e6891d701ec4754ba78836105c89e4b958802105c9a9496b8db6544248dc7690169007e00d801e8a0f15fc28343b987620ee2386c52112d501de21180768df31ccc0da40218a560082079c62301e518c638685510c61096638782588c23130c6f645a1acda1be218ec31d1235161e2cb8610803f007c2d045078b0e141a27ec4fd0dc92dc60078b7095531acc28c84fe917f1c7445f405b80b6589a544c45d08a235ba513d0e1117a443229fc5030a7e55a21dbc3b71e8d07a617a8a88804307a42698020837b003c0f881bc937f0c3c35549b180964e621bbc5e306ed22e60ee81df03c228c2175c2eb0912127c86844ab8912412a193d71f0912127c8a942f1a6f612dc112829a840f081cabe8f2d120101fe0f5807e81e7144c17888b9137e2f046908d630e5a26c430f8619144e18a43988d972e662d145ca86ad095632242618d5d01e60c9a513c26904ce2aa46cb8ba72baa289a5d3d73316b92e5645c8d2100a22f040f085cd1ac6181403f8c269173014445c4b7d8c72243a5bdcb4d1466117c5a74b779a4a117c6934b63830e324238fc71f0e5a1c8c6da471f9a661c7c69b49cb939634ca4e4c4991be5264601a8211278e1dec22b89c8930b352ca2a8d44923b3834489c77d274e20b2482d50127bd23ee04083a4905b164c31c841b274a20b242bc593006a0154b318f3b0efa11746dd47d9819a24123e7c07b11f50f6e0e581c303410e969dc87d700ae10ec1ed83a4899f133c367448b8f9e4b9c24592d88f9f126c24492d48f27) (ReplayFast.packedGroup 6 0x46e434a42a18bb613ca0e3c1c704be1e620e3c7330542156426c81c711fe188c36e41c7a9da55dc08282a12aea06fc08587330ab20e4c26c8e610646188c80b8799038e0a14175850b019a1992150d0170906150ca769577020a03bc3d180150ba20dec1c98e510541120ea7695770ba2151424145d18c461be21bdc73306f6188c746454581de1e8c00a8e5129da55dc19187330abe06fc2858623036a3a341bd450b820a0c9c17583930216033433182b114b22a5c6648adc89570f1c2ac42b39b7e25a202cc2b3056201621ddc5bf11c635ac50181c10ac21a8c27943b597d243821c9d43509564132077c6930c3a1ccc36e86c50dca3a34a3981b50b560e4c1c685a30ae2162c2b6802529da15441fd82650ab2393c2af8433037e07040e183b50a16150c1dd80ef08724f6c2418039064e0bac10887830efa1fc49d38463019a50d43c0882d20a1120e49a88451726323c6348c77162a1ca407a84828a1713cc185888e876b130c012829901de1514285904105430bac06682a081df0eec22485d1076a03bc46c43bb8bfe006c01183bb06f61302285cc8d1726323c634850b18b51a6678290410ec23c3234ac7a11be612248db46738ce60baa349d4ed2aee0412339c89724ea16a2332c87b14f629f47608a468cc3293c5e7845717ad002600488aa8c8700244fc463580122682042c0090109185600486ae81170024045460f801223c22fdc00913e1177e00488268a77002429d432d80120cb2047c009011d17460048d768a9f00245aa4545801228922a0c00911b5144600489ec897f002450440e58012039225cc00911a104b6004812c896b002445244a78012222a1eec0090a810ec600487b481a30024068439980121c4a1bdc0090e090dd600486b486db002434c4369801219ca1b3c0090cc90cf60048660862f00242a741d980120762166c009096908361ba820c856f015c2a342b58b322e92150c10510f62ab45268ec1155d03a6074947c84b7004c9d942578462343a063c0092bd6031c4d042439b5e360c64f41fd83be078454e41d7801207c437741b982fe03d44e18b1683470c4ca24418380121c043848711066e2d5208bd5cf27825252001c117234208c400140718b464da2001c1172342060c8cb81a300e2468c001914b0b32458c822803500aa06e4395919904a245bc2f6821110c607364c8877b121e1f5c22896268373458c08b91a10306465c82280550006452c01a8071234616648cd81cd078646647e887df0e921d4c3c28073037208520e6c1172342060c8cb97510347433c8228003229601c48d196170f061d6c03891a30006452c9f680070b32201208bc00322964114706800300e2468c8a5919f082e18e42cc877f0efa4f5c9d38fb10ace1b4c30640038306465c2d5804d276e045c03891a30306465c82281a300060f048cc80571fd620ac41887d70ea209ac8cd84272f42433a001c071234618e40c19197046a4614822858d07f6467444e8695105620c441793b90ea24f5c00080cd219e08a421391632336467c4c285eb0006183428f83dc8347060c10091968307411401b8071234650ac0d1914b046e468411491631c56060a0dcc2390462461474b9162834701c48d185971d361e0c3e9884b00e2104c8d14183846a461208bc237234101c603891a104c6452c8228e0d0f061f4c12982690a26060c2d397a3022d060e8678643232d01c60388269219d01c60389197082a08dc0c140718a26467c822823122c6015411b856b219e452c01a80cd083201c43a7875915f2094c8b74193937609d20c1c8bd2295039e15a82a1056e451a06acb23069a2bb2058c35511cd021e3498dc923fd002612d821b01aa021c11d80b104020022043c23501ce167404380d5030638d401a8193203e2d84108859d016200241cb877f27ae03541fd86150da6404a0c9c0d5016200242d382530ad6068c1cc8f491cfe0fec0c941a381aa02c4004856b019a39fa0c1c0e7010e068c0dc8dfb03ae37fc16388130f061d6c0c181cd1c71060e01d80b10012169c12983991c1e0fecad281831c5d075e05880091f8a384415881cd2e8238e20e6c03b06ce181431c841b062e2d2c7968e22838b387c2b895aa837724a446641b981ce1eac12d41a381ce16740eb80b1001215ac1d880870e1e1c1c0e281cd03761b7428881a31d923af43698d850abe14546c541a38e0e1c3c05880090ad61b7412d83b101ce16741b381c5039a1f143be93a71d7609940d181b90c723e720ebc3b1016200242b5825b1bfe38e43a58812837702c40048427072d039e07383b11d12127c77b40e79c8a035477e825b010e381407388fd1e01039e05897410011021e0dd80090e321c1c043817f008e1c3c1b387150186039c796882904e5039e058871903ae21fa043c0090096011c437800906d21c6438380150a1a012c02380b115ca41044d7808681ab00240588f230486071407381cd03421c1c2af80d5041600242d180b10e1e0d9c38c81d72b26111c5638f2d084a5d541ad827281cf02c44fb800881ab02c4004820101aa090c058800906ce07140e68e451e02039c1338edb137606942a240d5848600242d180b104b607f438c81d70e0e071412b8561073608043d182cd1d1200e47228e050022111c77580d500aa508419e843b1dc90cf61bd807d2c49)))) (q (q (ReplayFast.packedGroup 6 0x3c1c13a832707260b3406c84d909ce1394109964f174203d459140d9864e00d4ad086e51d9e15bc9ff858b01b208543bd87d706d60d141b6c003091e4c421b5d355269209ac9b24345806a08543bf93d70daa32946638b75172a116c3a6933e859b1b9416680d906d90b3626c82c704250a86767857127ed084e00182130daa0a845ca91bb1b5611a46d142a18daa18e41509151209212948d642a1880236d2109d1b522b6471c82891b10586084c135429fa7fe123c12882a126a248dc98a934526c2430c94985f1105a07ec161874d1016117414f42a194320b34415883505422e54a1293128543286431c82a10b624fec2e742cd859a2e549a79343218223ec94842cd943218e415083790b620b34673882103f64782166c6570caa37d2150d0b124464cf44149284853f1df49d3878506f216c42e786550ef102d63b6880c803f36d422f8db0803b011c00f8695003e15542ba85710ada0e74783827529d23ffc02381730e1e06640ce82512abe029c00e945f01c60b3426c8360803b05cc07884c31e720fcc38486ff0e1653241ef801d041215cc1f3888f05e62ec434d8ca90642020e318863f010620741b587c30ece02d420b90a7242a215c98f40b59312554c46640898a6a33ca041c3450a521c7200fc265001e53a40238275003e0224ae480b5157205dc48088ad01061c24326945b059a546426c81f6811309d400f86cb04ca1b6c16d401f84a20994aaf8261008e09d40448285112a1b6c9b4856f0ae21ecc3858f391846003c1508471003e0a7c71e4403858a456a1b6c2c3096509d61e094cd07825cdc1b682750806114424f91bc88a30f04005440386da09d41e0800b26bd0db61e084b113490ca601f82c12b9509d61e080d729d20e541cb800b2e6e3c9c01c856d00220ef4258827521d60ca491a427584ea0db481883f19226585a1b6c639123a43443e282c70efa0fc49d390f90ac61a44117911084eb44dc00390c0827b283c09e8b6508a228fa136c6cd06d9043613693de80e309d4866840308c2461c08680712315043623091870806168c13a90cd008e0f4c8c895a11d9e229c728919502ae463c1e18553231210ec28c85e5021a02743698b6909aa374a28cc0c51ea2110c2e58025005a15f48c086a916d9100e13a90cd08c2461cad09195105e100c8a49193232a18e413a90cd20860944132803522da1ebc2b244038fca09d68218275232a100c00391488807183428c427588c2461c3069193019a08dc8a48513046226ec8b0827500aa462cbc684032c222172306c60d08324642306c7ed2292164c30691951022094c8b647ed8c1a098c8ca460d819a00c431c891d0b1a452443e860c88c311848ca904304a609a4131916d219a167c8a44461870e18142098461232608dc45e91488fcb0984866460d845245822cfc07b0b3e073a28cc237232511868ca8461230e104c31c822922c227f46ba4461a30e104c8a48f190faa1e1441843d78bd61fb43f293d708c20f5c28c860c866b00942b6857706690816b2d82049063452474d9186905f105c8c8482d84d610ec44187da905317c42008b7c904f00f401b804320491fd63fa82bd145d1fd682c82bf20751fc63f887f515e5001e06685992c5a218c3c18007275d1c662af84ee8d2f0444b214661804a1c62225c0512a050dce1b9882717a90dce5da844b105a2bd43308bd117820a2c5d184c70cc22f44414844b0e5220b457a8a4f03d60dcc3e1884d1782139c3fe866d0d2e4ea42e69630905b112c33085f317a120a65da844b060e2bd44138bd510522f02413c827149d19865e08a4f0cc22f54413c45f17ad1c6e366944488972f5c566844a8cc30f64330444b97b22f54b998af517ae1c6c1858ba3021e293c5e0844b09922f441ec882688970bcc5da973315ea112c081471b97b22f042f284e52e662bd45da87350e36267c5e88ba305f62bd4082844b12cd20a617e828b1745209e22b8bce904b06fc77a48139c7e36842628dae900b11eca2e81a88feb03d407d8b148fe303d407b8b928fbf144c13947dd857a0afc8ab47c181060ee43ca47b5894245523d8c0352e0d1e8602e80608f272bfc578830315d91dd64c79545060619123a2c4c313c5006e008801b166e57aa03ac0750e891db603a87748e9701d4412474984c24e1a395c1f128d2068238cc73112f91c5602a85b30f251c4e07f81d68e1f06743724707a4020ac494f4705886e365a377c7390566564a36fc9791b1614e45e343b9828605241dc46b593ba3ab448b46af894e03fc39c46a3a7860accaf54695810a246a0e2c3c10389084e3ee82128d27136c39a87c08ce700f42cb95cc8a23144c1248272811f1614288406180c2088c0474665a1c2106c90240db8006126406d461d852e392c14c44779c9a11da2ffc4eb09ad17462748a28856753b415984e909ce28a22a2c23504e5150e131823a8a1708e41e744ab83e20094a38876c8907321c6658c0f2a5e2a121ddc8410a110dee9338072856707c42ad42a1805a11c443941c7975a50344854057abee015c5c740ef81de1ccc0e384ab0f4600541508623036a0dea150d4ed2aee041417581c70e6612ac100832701de1e8c00a80132ea200941fd86d10c46405c36e8e8d10f20da436086bf0b7a0eec15988f70542136c1888b11049619ca150c2a105d7) (q (ReplayFast.packedGroup 6 0xc7c17c824906ee245a17cc2730fbe5db214ad537052a1174172ccd719060be46aa429588ba0a1e427884283fb05f411882f105e6011410b801706e6041417281fd17861f7c28885e3047a2d7c49989cb2a6e1cb4a1787970f7e0dc41a48b5b108905f617883cd052a05f427a829505e20b220bec29505e20b241c182950b8e0bc40258bc3050e05f427083d0850f03fc560828687070bc414a85c71b2e03fc10b804b008a144c3ef846d0dca0e0c1dd42e5986a30741818c06852b0bcc1e685c7089a085c11d804b008a13f428987df052a0f441e5840b029610fc4ba82e51e5913f66cb83cd089a171c179821704760894178828b0e6613f2226c2f1008a085c2e381050c4a3f2c49a844d0096011449a85130815060e1b894a70305171e17885c70b9e146628c89308b9f099c02580450c6d171e13383cd05e2012c02286370b8d0a2e1458a288b8f0b2427ac28b17850a1e07884f50a320a1c29b85cf17710a1e0788d03050e171c3e387710b9e0504a4280991525173e5fa83031735171e1b894a713cd158e22e8d4e8a3311fc2b18ca889eb0dcc49884f50a5a14642b1c3032a7513d669a95f119f50f3617982170096158c17982170476573c178804b16220f3405742f185e6085c00882f109ea08ec11385cf0e6a171a2e7c21700960bcc17884f50ac71d946cb44f58bca365c2b184e90d3a13d2178c56305e60bc411885e10bca1a74432945d1a1e070438c42f18d020bcc35382f3042e08ec2b184c30096011439887350b9e17bc6cb851309be16b431b810512be0bc4a3689a30a56007a178c045042e005c00a8011067622fc9bf851105e117be2758d96850f07840f781eb050e03fc52a45cf8ac616e66cb847f09d62a846a7845d12bd168629b893e8b3f186430f86288aeb17941e84565ae66365a2b1c2f309ae365cabc8553ae6604121fec3fd0c6d153e57f83011779146664f8c7914ee31ac397816312a910f639a889e884b0a9c86f414389b655e201dc709118e153c176402d9e721fbc43940058a3200ec00285e50a3200ec00280350062024401c802d21e63ffc21290ef0aea1224875402d807600d401890f10d1a18e42b185190076001401a803121e218e40488439007200bc3eb93b92bee4ed487390e9075a0f041d4843d087e43b4355897b0286052401283170059001601a8031012210e401c802f0d1a5cdcba7974107f643c487986390ac64ee400290e907c243bc6c085151b0d00ee2a98565007640d22c5c143029207622b1c82b0ac515968338553812200e43468553007615922bec02517c115d62ba81c507520e144bb94392bf915d65f186cb2bf9159621c849309124194831839b038a41a482f858f0f19154e048843900721a34812859d0926122481990310736071481b878d205d14d6abc81048a335ccc39a803909eb53240824091904e4e4c82e803121c900b639c802d0122111a217c42f1b2d12ce0dc800286670ccc38340918122076224bc6810bdd11c689984f50145040e088810288c3357c2f48d5c88a3058ca8f444d88da1f7a0e1c1c32ef510063d78c9087e7180c2d042bb87c627a2157c09729b10a9600182af05760a948f543df8092055a067c51311ca033a09ec14d02790f5e2f28a0a8727550c6c6436b820a1fc40384369889e2aaa1a3c4f72a0e028a1a2c1051d9a01c2199c2f3057a39ea18cc7010e121c44aa68368839b0f5c3ed40a3814642520c9d7332b25028e0c980a325d60734ba88193063209a49764319a5ae028c97582370826284a0e6c0a325d608dc18c81cd06664b5a0e6c31925da064c12892770bda028c975823723fe166401a83c304624b7c931821110c6073492843339af6284a18cc26903270d14289834501464bac18c91ff222608c4928833314a6064c96b4345863247fc889800725d90cce889831923fe033402a92e10c2e292442e4319814608dc97540a386324bb431c80a30666444c066834486670984051c31925da173405183d10e7e47fc48e8e0d22261dfc9eb903d0665028e18c92ed0e7e028c8ff8035123a383488987830efe1f4c9eb942b207a4b5c1a392e081470c6405183fb01ae38b21a2d2e900ee4f72051c0a304024b5a051c31925da163401b8f810fa20984126825f222649dc05192ca86334fac289873f019a098c129826723fe49dc96585932d06167c03d831907f6249a199d36925c10b364d38aca85432ca482c429f89160af46a3421587c2155a020c0431a7900fe020803f2995084e588831100e10656082800283071ca43918df4827b0384a9e40eb959e480a06ccc83163e17cc65a408f8d421cda041c0eb2cb100761ce801c80670a5c3dc829a803b0074a748f07008e09d476795a10ade15c49ff80d9006651943878199033a0944047813d1d5a4de43e0822f26f20534179832101e2130c06385cb13d616e4041413d833a065445085c32c2a060c0d694ce811f32a426c84e709ca172c422813d13260ccc2f98c9a8067036400e8ecf0ade4ffc2b894e904ca225424b803312d6194439e844c80670074767856f27fe53a406c8265112a125c2b8808f089a09d478394e92b423b3c2c5801d0ade4ffc13286e509b21394109943500660a7a047c8951cbe1cf404781f305b5036610a826501b10856023869481b35684372801d05423b3c2b793ff29d2) (ReplayFast.packedGroup 6 0x6c11d81ad04e5030601289970b3e51ca030c02b00c213ac488406599060d0463840618056006c4df405fa8760d9a015d64f00c20acc015805f028a130c03280fd01fe00946638c8702b21ce40b981d704460302030c66300be130c01582b3108a01846948d891b220d2ca4f40618a26017c0b8806101fa03fc15981f1004a0dd439c843482e3019402f81ad01fe07c40128061032e0dd40b8843280c30194114884500be051403281ad00c24de2045c1f10f42022a030c0fd01fe0acc0f880252a8a1ce43ef806103ad05c61d88bda80bf017c00d81f128120f3c0b84173814600ac07e80ff0566009439c84b502e6369c1f48ada82b332bc22a8a8481832ce45e282f5060633da032c01b056608ec126825f018210bc03240a78eb23462032c01b0476150c130824d04be030403280a7222d030607e94770632533a053c01b047600ac1308065049a097c59e88a11d5a442cadb90fe80cb006c015823b0a8605fc032839d049a097c1fd88a11d5a0304053927324da1b541568482814f14642ca80a70daa41ec018818e818349e495192d1055a0c54b278c7480cb07c400d802b00be01941e58170814f0ab4122405f805607c402f8065adfe28a202fc05f014e03fc0f8811f0b920094032867106cd017e19881710056006c11d8543048e03fc15981f1004a056406083c10896017c2b9958505b5112e1ba83bf8dae24aa198c171066205142258335014e0304a3b94cf077e1a1402f855c814f03f407f802500ca029ca4a444bab9e0acc0b88331028a03043ba4331803607c467181592b9e08ec123c26104be4b8a0b8c2b309da5c3c671817083fb531409080fd01fe0094032977f014f1ce4389402b80564e3c05380fd01fe0acc012889309da088c338808b0d5e541438b402b81fa03fc1598025014e07f4276802b048e1abcac9424789da009433881292b2500ae15984ed035a573c12381cb032e112cb85802b0dc9091eae7814503e2009425a83b106ce15cc2b685770af2023436794c728c907f605382b303e25024b878171815e028a053c51327f9006e00d81f104725bfc0b8895901fe2cdc11b8ce30566179405384b103fa547447c8353048e0cc2258c42f014507f61c08a1703fa00a406682a0885f07f4a9b4171828a006c1188171018303f407f80250e7203040eb417187360acc0b881bda8fe0b6a0b8c01b028a08dc0b88231078a1f7c045938700cd05c6159899c803703f407f82b3004a006c39c9592803710bc0b880ff03e212d42c58b370036029c0de442f84ce067407f974f05661c120b8c1c902e2065c15981f1047208c411b815911262d8a015c1f1004a03fc0b785b502e6065c47280fd056611e427184b1085e2654224802b1451154e2098d748a33493c967908b11fa4b42288d08b259249cc967882d258d0bae16988e505d5143618784d688a31d7c2a9434386861142283c34f0df50f5e18583d689fb132434b44f585722caa265c6830a0d010e02187b0866b0c2419a4331aa9a05c43278330801f003c33f44b38b22386a236c0310fb1113615e8588884b132455f43f7806e1e42064c1df01910f56398898682f3003c0bc4085808a02121e6c1490c1d0a9e15382bf228d0eee03882c724050e5e56f9204805300a415e8424870746f431c91ba863f1cbca3a881f0f9215444e242fdac46123c73841ab9ff60d34a8581aa85e30bc41b942f98dda2d14ba9898885e3041425942e5a79e3fea06bc13300e100b606b82f109ca13ac13a82e5004a0b6c17c804b0aaa175437e888f0ade1124221802d16850be606b82f109ca13ac4c48ca901ee01c406b82f109ca13ac4c48ca9060216e2178c6ab05cb179406bcd9705ca136c1cb8015072a15c4a2d8f230e6a1a9c34086fd01ae5cdc13a868d064e143434c8c8885cb3c8c355429589962b0a145c2bf057a456a0f4c1e9153507f643b845f03f909e6275857481d3005c0258045042e03fc14580e90ebe0a5422f82f105ca0c0413c8b4c85e31d7c13c8d24852b1d7c4ed82f1052a09e454d42f18ebe0b9613c8c90852b0c045218a3d0a560d2ca368a33098615d2074c0e91a4e09e6289843681d3276c17980e90602332c6058a8101721d7c661954900420cec40a8797192217943ef8279047503a651f8b81163e03a4391834b2b2e1f1c40d875f16f25914261857516f50a2e07f80170096011421b851312690a1e22f8b00802f0bc400b80ff04bb571c164845d049356444c68b1f02fb198c5bf40e983d6079459f4017802e05f411882f3020a03a4a67815da8ee1a14b1440e985e254dc074815d03fb0a1c172415d82ba0c0c17a845d19d103a6a9b8845109203a40aec45d126503a617e845d18b9005e0be823105e20bcc025804501e2085c00980e90676099c1278355020a056c0fe9537015e005c0ae88052d1e04bc18d82d31a8e0f541e284e7127639741208d9a82bb15fc179825d11be0fdc0ae81c90816525c1b9871f126609044aa401782fa0bc40748217008a012c118824f06aa04140fe80af0bc617741798017165e097445b94650392351ca4b82bd195107f6009828b05e61e7c1d088c90a3103a60be82f105e6012c022821703fa041412480e904a62cc2074c2730fbe0be44c18fd9066a03a2124c1fd02fa08c417882f3008a085c00b8295299e0cd438087090d0a))) (q (ReplayFast.packedGroup 6 0x1d440408427050a007404493190d76000a040cb9500da484c2cc8001214a00d4108877f27ae4c2c9f2877b277249749e38457157a094493f4001a14a0884128806d24261664852803504221dfc9eb87830ea21dec110813124fe4ee4852822f259e020c9858b9501022af49f283a508ae16e49818001078204dc98c4083845e4b3c8528427050a00740419319026e0be420b931a844301b49098007224504c603692f9082616ea036c5c3214a098489180cd046a4b3c036812f0262571c001953d032e041406e822113fe0b0433388ba80db170c85282612246033401882ab263e08a4126925d24fe015403694268b87170c131931e8b874be411490a50b2e49740eb8261224516ee45e92128b7310e421d977f260505ce45181728b0f484c98f9123000e42922b3c5870513159c44241978096065a116c289045a16945af45b788ba03ca2b5d46d0439031e3ca80c68a9f006c712454b83be07ac5d944d78af20894597441fa1464c6c9849301105a49f2160ca8f154e0bec52142ab93ca0a9628988e50402030c13387af0ad6069c53a89171a9a152a134c0c30475039e061854f01ce099c1524259854a039e073807105820aac8f441a18a2606848f9851304b226ec8f6425981e609a420f90de8343094c13386b523d502a60268149029602a44fb86aa81cb293454d8ab701fa2aba054c04d0296052426b404d861e0134691804d019e012c19e804d09d62562026c0e500960134054973300b23242072d74f0152524c3d182010ada1bf40c98939047502a614e830f07ea13ac012815128d203940d080a91c6503963f4973f07ea138c23d94690b6e039427582012e6632443ee88b081cb0394b998241041a188c12c45b78a1e55f4327864284b31b9412c9754890b12144e745b59212000a24cc4990f6a486a2d9c7f10005169e1ad82a9000516861aa88988b3f04142ba80708b0b1ad448b89dd26ce16122cacd8709a6258a2c8d24121de108490e458f93aa274a255c6812af50a7602584aa848b091450d829c831f1b4c0c740838166007404141c38ab2070c2ad458b8b16106c20c92ee8b17445c20b91148b1315642ad87012cd5126624a84992299153e2d385131c3d0c1616282c3207507e60fc8793060a153a2bbc5590ab61c04b6144478c5e111a2bad68501ea03dc5cd403f807e45322b9cd891a52342ca468bca8ac7426c20b90968abb137cb96454389d61432277c4ef014513d600d80b31c4913ce3e395968973048403c44878166175a1d3c1051a3e01c21b7c3a906870f84365428382c60c040f08349021e0a0c1d3836f0dd21bac24383428963006ca30432d865a06a2257d1d120ca1f6491d44ab80364e7a241c5d5003626c2225c68f0f5110d65448922816b032c05a43ed8b460f0cb9d43e98d821afc34f43cda9da54d46cb43b98e620c3c3bb43b18cea16dc25743938036251a1bcc01b07d90dd626d86f286c307d426e958686bb144c05584328663148465d431da87612e218ac39315690bfe00d83f485df006c0ab42ad9b3e2aec22f8d9c854f109c22141ab82ca06aa151c67b0ca509beb99965484970acc17c4247a73e006cb0a42458afe0a4412541fd829207da0ebc4151591074eae295b908ae074a04ac09517ea13145f541ad9372287a0d2caf7176e2f942f98bdc833b16ecbb6419989c211ea0cbc0e12a7a006c08441738d56211202cc059057a0a9a0b8c2ff108905be27a826e82bb240c2d08baa82b316cc51a4153857e431a07ecffb279e5302068c01b16ad030615980c1154202cc2b18d30819f006c69140c18182006c39540c1856632040608d53061e19746a840c186b2006c0d340ad97be02b2032cd0100c9022606080cf00360114ad481071bba067413096151e660b4cad0870f016632a4666832101120b62067c0cf00360114ad440cf808a006cb0a80c11e66067418882610e8a333422940c18182066400d8045019e13c400d83110036157c380822f0639033e067870f0d4201142e180c1098606740cc801b01e20bcc13080b3003a0c2c068855f0cd22fca068c2f90e3e554c0dd8c790cce34da067c0c10332006c06786a10a261c62067c51309e5030600d80fd01a2030426d80ce81ff1c042af40c181fa006c27b80fd0166030207ec0450b86137c26c801b045e1e9a068c01b1c85033e1178686818306643508b58815b40d45a390c48107006c0f88153095602b44ad402baa46533a00dc02b0186030400d802b029a03f407f82b303e2009404183610771020ea2681a50a8a05bc125856f0afe155404182d28183006c01581f10182549405984331e5a1512060c0cf0055006e01581f1004a06740cb83cd003603442b9808d0182033c21940c1856600ac01280fd01fe0d841e6401b805603f407f83cd004a1ce40a6801b05660f3cac9408b86f2163c701406182ba0bba015c01b005626fc00d802b01820554346812f09d6022c47282690a8607f41338263012227740ac8061258e422c967835d28b10566903921320b626b490440618036018401584eb11ca03fc2a1814502aa03f415980250546564c6cb873907f6075c45e978f2549022e045802b09d607c401280fd01fe1bbc1ba408b8056055403084eb02b2022c13082012b320acc59884370d8d056601584eb00360304159840c8117006c9bc823b0116) (q (ReplayFast.packedGroup 6 0x7020b8d5b92b8a117c0b841c18a2603d20b9c47b13b103d60b9860501ea29d464b8c910ba631dc0f58e99191e147c6b694f081eb006451481c113be0894274826701e90896333840c838328a4013875f0cce26a46c541738a262374311851306d2009a03fc14b033607da02fc1790551006602f851302e60064061826726f2094c2e68605004e31dc6028a75038201fa0b9c23700bf144c133805f04a6006406181730383009c53a85b70d69017e13180c31506006613180c30032089414d82970c960bac13485132af6017c4b0825305220fec13382ab039606fca1d85851622284202fc26905d60064112829b0af2030c0e081f500bd09a62898019044a030c14d82eb04621aac14b83b704d250ec148c5710af20a421dbc2eb0032573c05e42eb80320bac289892f01860064112829b0af215c41db8253052e099c17585130352192c20481c9097a0ee21dbc019044a0a6c325857901860eda0e0c019044a0a6c3278471035253b407781c088e325841338e0a876f144cabd976d04750bae00c822505360a5c2b88579018650ec148c25304ce1022134cb1108e1089628980152e82038400c81a9291503b615f82bd22a9006628980c300320a440768269133e089413382eb12c21afc70542eb896e28a2148c0c3003209a411d40ed8032156406182eb076e03b446a93c1297a0a4423e42eb88f60baa134c0c309565db406185bf0aed0706082948a803328140618621003208c4432945d039207040e884bf04d21aa43074269940a188417b4019940a188c13380c30d5609a411280190522277445183148c1f1124ac945b987c216e2306cb771535180e6658949129a2e743168c708be30af415f914c85ef2b1cac9417b917605ec18082f7150d0b06040920683d30b040f445ef9286369c121406f819a01bc3f984648bb3011402584370baf18dc2844435803608244ab80df2c3d010e48b80f4808303ec001403f8082010c01f4369886a0da4491422d919e03d2012c02504590916012824484e3009413843e9804a0fa22eac02516dd0fce01283f28577009415d45cf804a1c6a136c02504d9034601280d08b9300944b84377804a0dda267c025099d171e012869a8b87009454c45bb804a252a2dcc025120116ce01288728b3f00944d54599804a2d7a2cac02513d1154e01289688a97009430144f9804a20e2277c0250e8d0f7601283dc8033009400c44b7804a1ada0bbc02502ed12ce01285d8894f009427c449d804a12da215c639174d10461e98aa8868b0d146d3859e881f0b1c87043b986fe13ba1d2c19726f10bd68e2904d2386435448e91568583009c5bb845f05ea337a152c049048d00f616082a5213a00041d2803d214d0a961dc800108220a9482d840f04c2106c815403d88260a9482d826100791046152905b0582000431c8263214d00f6815803d096617b41269072881f08a4126906d02b241ca1d2c2a504c6416a160c2a5046e416a152c3a5054a427420790a708260b04208440f854a4274061908b081e0b06152909d057a539a152c2c1054a0e92208c23921150e9600083a508220aac853825107e240aa1d2c3a50823427445e840f8822428a1d2c3a507730aac85343a5800241cc2f6863907720e94a0d43b9882e428a1d2c2c70562000c0cb907c8583000c24f90a2854b428c1cd8493214109ae15892a284430a043c541e78b26163490a414383da07942a58d2505662cd2089c85b1afe147c6c540f5820a16ca064c4c92859009e01381131b1d009e693802729da03245a780f519260c041d340c984425ccc013c2211b0e009c0648d270226363c1e68bc9115213141dc8d788227199c64940c9804e361c5a784d31a4e1654454852b02862f22013c027169e349c1808c92804f361c11080f5004e055400d83cd1a12363c2958d27068251b426184c512b220942538d78804f361c5e4852d156607b411080f51a4e1cbc6cb959303ce51b41b884c3098a1f1c6bc8771024203244ac8c9305ea50cc6708d81004e2d0410d8c2b0c4e044a0f3cd2717920d2464940f5992603d45e4866702870f346c740f585e603d46c38d2727d21f1c40d852d040616546c6830f169d03d669382210e6a03d45a784e929c103d60f382f30442050c5e480c3192615246c080f50df2363a0a1c33b05662d3c6938c930dce050c6bc42219b1a198c64941e7992607843338d8e83c3030c37241cd88ce26ca0e2c1e10f4a03f41a6840f29e103d60f387230da22a7c1b887c70ee22f2407a85392c9503d60e281e70e461b4454f83710f861d9c5e48ab3019a07346c686f306ea130c6bc80f502225bea0e6d67f179107163688a9f2a92361a098c8b509ed03ce28c910a814b18e42a94083949a117c5e44081a4220204249920e81034844040849f0005020604090e3003a48442159215084e0fec82d839b0002020c0e284892419020e31c858d2416482444381cd04d5020604082ab24290206041905b012e3564040920907820292040c0970106000482d86390b1a356404040a5800218e455940839e4e0e6c041839b012e416c90a8d592422069c65186e50da6296a041d21100060fec24e920701e60a92040c031014901b62d58e1e800301b49098001263e0aac97c88bd08224c6a000d0a504420004036823b214a497402a81312426166401a82110f06) (ReplayFast.packedGroup 6 0x22e01a826104ca022c1cd82390801022e00e803504ca02ccad086e50dbe0944130891701a900d6ad08047003a109c130826504a20e344da80ab006a0f041e383fb01160a9c1d586cb0afa1c2c371822f041a05d40f2408b803a191448c852f12560a241a680d4806b0f041e383fb01de172c27384e509b2045404581850102000401a8e0d0b261dec3c1877f0efa1f5c3a893d7274e3d7c982903d25f9061620483fb030a1b649a59357253210ec0d281d30fcd06161fd818503f607fc917882d245107fe01a8e0d0b261dec3c1877d0f1e1f5c9dc8751274e3d7c9a0962b2b5e4af427d847b268907ee8f3928f251210ec50a41e783f607fc8f3408b87f600f40f38185011607fc83c41e7a0ee42ec85a88f5045e41ba045c3fb030a42f404590b6830b1b64204408b887606940c281d30fce40fc83c96b92c2a1b642f586410115074e189833f19f904560e98115218a42cc83386390721045608a849283a74d1c9a9929711ea08bc935411588e2129450a84572c35035621395a103cd02ae00e838d136a02ac128826504c20f041e3842707f6568408a80ef09ce139426c81d301aa079e040803d000249f498488292639035608287af055202d406a8d2d131a22c20e9c5cb136a09440e981050f5e0aa405a80d5091234b44c688c283a7011cad08081007a0004288803503ce3cec0e9877b0f061df4253854b0fae1d449d382ed1ebe11ec24492fe822b24641c689b504a2109c1fd81150a5e24ac1448645069a107a08ac38d136a02ac128842707f6011c15383ab0d9615f42ca80c50e1608340ba8115044e07962038688827f2c74516845f163d01d62098d8b00ea09bc5a9407580ea34ac1808c9680eb35c426a813f0986104c6c580752af22f3203ac027156e34ac617853d09aa0c2c672810f0e421efc0f2835f017201d420984c91b1513566c884d5027d14f609f84c30826362c7998d7116362f3455b80271a561c843df879706be07942098d8b1d3236140b28c2f01722eb403a821b021e0444672945d1af913260b28d851d3211746b3413f8992009c695872d027e03dc64b44c99a56325c55b80270e421f1c3b887c30ece104c6c580cd09920ceca5f8bcd0ebe28a2264c12f0826362c021ca290ebe010a209c53d156d102620484c9082625ba264cd431aad104e2f98ad91bc6115c6e0410381ee0c04264810287ef0d5c2278ae8851314bc29c892a806f104c01b828907ed15ae2ba887b0ac7117c68f408381062f1a2a2d0690c7241aa29ec45f004d149636a800085d3129c1744391894a0e4468a90b88a330ccc0cb87dd1665131eb0880a0897b08341b644b7abfa519434195188967093c8a243238646055a24fc8530079124e91291e3105a48b2238d349267e20a4943445188362414a1340c78336031a194c38126d61524a3d8d51098a134450b845f1bc10236046889083870b1c038402d8386093c01641c3838640a4132802c8387070c82c8451211a0aac84d90710bda11c44f985a88387097c016d097038600b424f80708387114484682ab2136070c8489097007a416419480710912120c849402d8386114484682ab005a098421941c3807a114484684b300e200b4213902903864264228908d0556426c84b84710c72211c41b93a7107e1e142c6853d20b2124c051806d0782581484741c3a12e1144846839b0926028a016d09708a24234155909b007a1b64238802d0dca2b144e4801f06ae18e484c839b07da070a259d09708a24234155909b007a1b6423886e5058a12cc2138ca4896700f41628451211a0aac84d86e5212e03c40d3886c88fb091c14d447188a24234155856288a3126c84b407788a2033447e863900ee494a228c229221618142e68518884b0c8c0a6978286470accb9983230f9600647769737015e245c5ae8ed504ca24b2191d7332e6e02147278733038218dc5ae431d863a16f42e286ac83bf077c69a86630169077e4e397531a4104ee2ed867d0d59032e2899755096625da05aca731906115c6418a7308be320405a80cb29da04ea065cb91190629cc22f8c81016a032cabb813bac9e321a065cc7b18ee320c539845f19020f6463e845d18f23a6463f84690a4202d442284c702ca077c3368b131da2044427e853f10021bd43b5876d019604ea05acc8314e6117c6408c7b08ba31e474c8c7f18ee0f6463e84e52e66197c730845116262e441918c871d9a04440b286b309923e1c75a80b5084909f6313827c881b43c48639025175e436a1cac5a307290cc61988c9086fb1cc436e84b307a90cc61f4837d044a1cc436e86c306622b921bec3d709d6137c261822503c20cec398837d036a10342b58c6686fb08942d0421d843a117c0bd433186fa0cc21f4c35903c307841f4440d98ce369c32343e98e620fa4370439581de0e5215ad1c122aa0ad48b84279815209e208fc1f105665aaa015c11f00550c7e097831e8813371c575412d803604b20e2c52503890146028843685a3030c2a2428f85a20a3a01dc6ff0075007e679801e87fb0224248414383d6050a1dbc605119509a62b782688237006c08d4085803602120d0c1a123ed0da6112843685bf106c16f431f89a60c7a175c3fb07f90aee070880e85430cec35a403b8e1600ea00fc01f15890a6e51082a085230a9435242698afe0aea112ca050c46))))) (q (q (q (ReplayFast.packedGroup 6 0x11545f9898f192232a405c8065068201f4a5a8b1f197a083c359895109a6206440a87fd0f2e200c0628cb5017611a425484fd09fe510402d86f70fce06cc13f8c0a8173211404f81e11996263c648806929021f1c40d8a8103da5914aa484c5163e12e465a409f9922032405c809f108902e603480b50e5e0cec54084f301920d645ce80b900d1032619d8069150207b466580c9108a032c07cc7c710361ffa065c1830169032666580b50676263c6488069019212e4a408cb50f8e206c0678b9d098a0a4a064cb1f00d202d419d95488173206c101407d86760784665834d00ca05545ce406baa064f22034ccc300a304fc3e380510f7a01aa028c0cb19220144422854300d101ae06580f915ca0144422807d08be02d44c78c9119520f4c1f08cbb01fa148466389b306620482034c07d08be032c028884501f215d458e813f0f7e1e5c3e187fd0ece1f1c57280b503d60d7c4a08945131e3244604862b0172215403c8cb30976044406483b12df60b7417d806b00d254b40af8160827f032c07c8ae500fa117c05a8051108a3feca548cc70676078207cc0cb1952089407c80b3086503e60658051108a01f422f898f192232a422b83d307c232ec1f48cc7041e1acc604862b019e04fc26184df196611a427f880710121ff43ce80bb01f2016c42a413f80a221140658c9100fa117c604898f19520f8465d83e9198e1acc10783d3016a07ac09084ff101220343ce87c9285e0b5439094a7047a31bc179833b0b9e5532090c46708d206bc65940f999662c7425d9720819701f4028884502c602d203ec051108a29d403e8a850016027e19880ca80fb01444228a752ea601f453e8a7500a22114654898f07c2027c03cc07903a252c204fcca900fa29f44c78a7f0a560f8453d84c5016a51b419d8341045629c203eca7500a2211403e898f14fe027c25c8a7b1336033c57240c589be01e40d783a903a2119c2088444813f01f453f813f00422054269898f0872147c3598a7500a2211405a861b02f60bec52e809f0aba29ea04fc8030f2e11a4254850300b606cc5d6407d94ea014442297330cbe02d451681ab148d014609080510016364a028c1210e4a1a340628a7d00a236546488ca9071a0e1c53f851509a22fcc4c782250d1a27fc572820302ca078c40a881710061dbc0bb83d300fa38a40c5833b01e221ec37189e080fb0f4c1d5820310321fdc28a84d100fa027c0c081a509461c0c2348443075229ea04fc203102e1dbc40a880303c6059428a84390ee6063451680f90aae027c53d875508d24ee435c41a586762dc204bc68d2c9d014604b812119521a340d280511b2906962298097824229fc0628a7d0a2a13445f9898f192232a411287250d1a2b94101816503c6206440a88170ffa1e5c401876f02ee0f4c2188a5d012e18ac0c5887b0aae29ec336846910be12b41cf81b7088609f447a827a82ef059453f8515131e3244430850114f6119c1d48e652ac204fc0b8967114dd03164c78ca9044a0f842168c91131e32a41f080c5075605da090c1a5195232444c7812107c20eac06281b902ef0e3c1c6817709f106e61128ca90746263a090c0b5034a117c4c78c91037230241d48cbb037e2b9429081c709c2048473294ad096e53420e3c0b90d1a2c7408285751602253c109952f038e0cec11e821b0c9106fe0d28ca9016606fc4ff8050837f069422f868d037d06e622b845f034a32a44c78cbb196602d43468381037217cc09f8469044a11740e98ae50a4221847c3885907a61f9c6638c6f06aa3024a17879b0ffa5bd41cf86e30885074e00d8487037f593c66341b988d219b440388090ffa1e7425680bb2dea06dc02d8bad181106963468185034a06fc05a41a5816a06940ed8e9903a6002c0ee8481037107762f98b99197206ac65841db83a6115c6538c8b090202d42f98b1883a7002c22b868d03a6322c65784d9016a3ccc5cb97832cfe2c620e9c3d9030906fe0b1884508ba002c32d8ca482c75d4cb9981a508ba002c58a8c89172601d40b181ab191d06963af8185108a0acc0058f3309b206940dcc65b1645069642285f30016593c65c4185801628a20b1ce992ea6322a077d64f199502c62128104813b1644211956e8017002c077947f0f32002e04e81a5030a53b4005957703720e7400e82751e4e1be40df802709b253b405881bf03a6211465a8c71173a32f458f81630d7a11a429b853e83a7198c6f08deb1a3a2dfc5fc81dd0bd106fe082845d085621ec828915b23621674b5641b9a9da55dc08281a5030a1be431b8ab904c21d8c3288479115e13642e9400b801606140d281bf0c6d002ea769733020a061437c84db09ca0e540058477004e1fc41c141a5837206940dfc26503c106960dc81850e660694a76826505e202c456041b9aaea076ca768373030a06e4ba983752eaa1be43628d0708c232220dcd57503ea53b408283730372077c0c282c903a61be40df41d38a92148453b90d5019a41320dfcda90cc632720d2d46b16b9061628987332aee157c0df94ed04a6099ca27822c82eb2b9c51f8ad50be62a8a08ac2bf22b103564c782cd06021912055d1cf23ae3fac8ea408b93824882021c2c7235500d600d88b2803b099400e808b084e02ac01a80ef1ca215b402184dd1c9e1c0cb9c40ab803a022c01a80ef11b9) (ReplayFast.packedGroup 6 0xb4118815b1daa289c50882c3019a02dc8fd403393ae00cc18c8a568023021402893790476135c0cb80e1001e07042d680eb0c7a597c008827281d702140289379032e07042d6823b09ae038428b8273048e00460088013048a089a042c06113b6030c030808904e6003c02880850096065c241953d0f2a57ac06e93871a820c8410381f3051e11ac219838d0c0217241fc408580c202241178239010903160618051018a198c4cc40c58582438c90a84210cc631ca042c09100a2030c042803d00022234598866313320312042c0c30c6e0f2c21b8b3a80c3003c082405d93b6041200bc225001603d2007c017001e0174273814d0cd605c41b44017801e01741e5805d09d6003c11b80850a26053409780510076091c00b86e50bb100ee0908181082a00a200bc05d09ce13ac007803b0bc602140a2814d0036130c030824706aa005c0ae82eb0bdd01b63318c4c807701741f7800f829a065c007822901fa006c02e800f029a065c114801d00960f1c9e1825b09d6139c2898145049e01b4a6d803b0e021b7421a406d80a2089c2178579005a27d41da8007083603aa007c05d02f6072c0cb801d078e13ac2738513029a006ca3b806d0ada15e4146859b0e82003c203842f01e501b60cb814d28ee01740bd81cb078e13ac273801b00da08ec02e851304be1b92036c48300964f0c11d824d04be16ac0bc8271055210bc10692cc80bb0534028818300da387c1cd8197015205ec2b693790476072c0a2814d003601743f0803b03aa002c2764183830608c40c1814d003608a40c584e9044a16b40ca83d502e21b7c0c3417184ca01140b84187844a096c028835b033a09cc0c380e109ae09120cac14d030608a40c584e9044a006c2d086df033a03842488194833b0ccc028419586d215920c5c1830452006c02884c3031628a400583550cc615ca0c5c1850036053407e80e10922096c0c182250b5a09cc0c595032e16135c12281a88317006c0a680510dbe067a0c1c183031605340a28061032a3f6459794cf0e021c240ce956d030628a40cac18b046e05340a2806101c2006c2748d0f04da08942488b2f065618cc25a844106d2102c363418b854a54ca030c0612a39060e0a6818304760534a3b824d04be062c016803d015e0784150418b803605340c1825f049a062c27481e10dbe0a8444d418b803605340c1825f049a098c1309477025e0144057818b28fa21ac00088f325a223b4962858d0a8d062e0a6818328ee02bc12f824d04c6098409780510542222433b88f311da151a0c1c237029a04bc028829b26f20484133815b0306002c2e84183804e2ac445e971d0a8d06060ad829b005235cc09040d581aa05ee00d814b0bf505de274875f020905c612380fc82df014408a83ba82cf0b0c66d4165a0a20b1c8354163958a0fdc5684161819a15120afc9d1032e059a094c3a91ea209a409483b307960e341c7849d099e11cc4ab415588be090a09fc66300a104ae10e8b2c822b0af408a4121943a1134511410f82de014207ed37900a103be15e826a81b301643f4853a81970da46cb40c98516070c90240c598e60b0205ac25900a1016602c8050813f07cc277405d80ba089a046c43f011901f64ec82c30b6901e63d7805080d301a403c8da480d3002c521807905f201f451d8069145607145184079816a01e40058a43146201a404f807d147628ac0b282e5288102d603c80b500fa28ec233846904ee28e203cca3d016a28c404f807d147601a45158a3f059a2dec0628a4303c20ceca40946d0f8e130c26687bd00f203240d740c5844a03f415787a4813f01f451d80691456146c2938a3d0016290a03ec069145628fc03e8a4300a20d3c04f8a3d059a2dec22c82f907c2593c03c84cd290e28c204fc07d1486027cb2740bb90f6065204fd753146501f651f800b147a027c03e40b98016089405c409f8016089405c82cc80d302d41f48a43013e01a205ac0510cc6290204fc00b1486027c32d8a40813f197c5194069947e01a45188a3d0a56520422c946d059a2dec3e382f909a213341b787bd1482031451d407d88b20be2034ca3100cb0d2c028c0b500a201f40328069173a002c665809f2ea659fc422409f80fa01940288481163d01a6032807d00d2197c42283d90566014406c406980ca01a4005809f1996115c657409f813e196c422409f80ca197c03ec051004d01a60288a8080cb01440348ca91922263c032807d18c2027c0908b9d0a5a080c05d881509c208542ab81af100632f4064c3d3039902ee65a84d1040620643fe80bb275232f41cf8342813f01f46308b1f021e0194346817100d21c9c32d94a31996032c5ce407d80ca1a344c78c911952032404f807d07525cb4095868b04d213042c185dd06ee178c9868233040901f60328069024201f45ce409f8192048468f806900ca13445ce820310321fdc296868d01de027c4c78225070e128c23386e32a060f9c9e080d88243019457e80cbaa6a32a2064c065131e324465480cb01922e7400d848715f9032e270972c819305fc034806500fb134404f898f19522a041128cb500fa32f41f0822b0c0602e6a5e81b480fb0194336806904062054401879710321ff429684d1150211545f9870d10b2218423486f10fce12b40db827b1815019605a809f108a07846658a8100d2)) (q (ReplayFast.packedGroup 6 0x1a2010c6d100420d4c52280510f6e048c03440eb80a2044c629800b1896050c5858145170e03ac07c8c50828b050c585811318a6002c6258a690036121c22d8c328287044c629800b189604bc3db811107d22e1a089c66700a103e62a1802680cb0194aa440bd97061d7c32d8c2c8043008407c8a6c804303fc089814314d230845c3845b017a0084619414388be29845488a450a66048caa3806882470c3c2ff8a62822703b407f811314c20d04aa48069019e298a089c0ff01da117c6108341004e033caa48b0a81db044c60c80ed0cb6306a089c1132ea6304a076cc1714be002c0764113982e297c076c45f1829039607280ec822303b422d845f18a22c2c6198c21060e54d418f8b86821b117c07640ff81da025c07cc45f18a503d6051800f00e103b6535809714da01442688a61060603ac5228da70a5254d453240eb89a24fd204bc09714d6014453080eb01f226da075c1ef14c1025e04b80e588be3142071c01b03e25cfa010c021004d02f622f80bc81b701444f780cb801e01e205ec455187102de06d823505861212010cffb0f8e206c299834d28da008405884c51616311c10a8c40815b17c415e842102a500ee0128257004a5ccc0c984390aca08dc00c805112b20bbc097809304ca1aa4218844916820f4c1f185bd0bc20f7401380e503d2117c05b4025a87625641778157015a3f6401d85a5004a0bdc597800b29c21bfc12a403b815a3f6400c8051025e024c132803b02ae2cbc3e580ca815b178cbc180ac816f00b476a866f144d02b613280bd01260f2405b83a9015a006412f82310b3210bc051802d1daa289c0668294817b024ca3f40b7812606f2056c0930792055c4ac81bd0afe024c1d4844707d6582416940938b4602b41e183c704721794118809312b2055c02880d5017a1dd421785530afe1662049c0ad0bca08c4049826504be08e41e383c300a202dc05e82491622571c22f8577160102f6056809304be08e41188265049e144c1e1802d0b1602f407191db2e3a294490240e3819a001cb819278817b012c049826504be08e41238028816f01443fa80b7017a01a406680d7081e01c206bc05104922c4415e84570596436c02d90e681ab0bbc12d85ba812708e405683c7046e01e407e80e101262564a9e40938b4602b41e180d50462144c4eb8239046e01e407e80d701260d742aa40d781c2012c2ea810681ab098411c817100f102c67fd87c70f7a1dc41a6853905f902b611c802713ee02b40ab80d501ae02f459a872d00d2050c100807906760dc43e187ad00b20a040588b7b0d2612ac5a48b27125e530a06bc9f704021fd402840d5816202b44fb823902ae024405140c78c1601d205ec13701ad02c6100823913ee02b402880b1016f03b405140b1840227dc02c80ad07da02f40ab8972815b08e44fb823700f2093c00b805101921fd400e8231015a0af415f91430966101486340ad80a2007403882c72392438420291da8123179411c8051004e24bc255807f8c1a0c04034845f1699017654d845f1a49012641e8d0f00a20124007801b1d3e1aa4a1d805d01c606a407e81d50e62150202ec0a900a70af447040499a1e01440ab84e903d100461ab8162801f014c02482250022041400784eb00ba10dc02485f900a10176029805c801f014c082814b00920894008800f1b2e564c21b842d087e177a029c049044a00442148d97002201241128429001e014c31b83ff0036012402884c301e213c41f482f9138e1c7c18081bb02220ab2024c011001605dc0e0804909ce041421480530016175a024c00b03820044024805d086e02c202ec261197e05c2024c00b03820044024863700a7098404481708093004400581c1085205dc2844011801e007413a83c10556387c2b680110d460ef426e81052a7a10cc0f9883b062d004600783c11c3e15b471082750556065c025801d00a2564c21983e1107605ec31a810500fe54d40898320801f003c02e810513fe004402980492b52086412f826304c208d46a0874903e6172406a83be80bb014c0078011046a08dc12f8229049a098c02e8123020a276c1e58027054224bc9bb405d801e58840084053854a004600781050022014c1178239033605fc0078267049e0994028805d0096065ca9e80c701ba10e4048868d000a027405680eb0fc61eec3b080b681d7106420b815e816f273488340ad815a167403083250efa4e9c3bd87d702be281c3fc962721f502b6b8e80a102be43c486e95ff21cd028606684c72f41027623a90870ff616341f886390836043482a4091845e1e9c07f898a80bb003c0088053045e08e41a9817f04ce093c132805d27b6547418595611e350176048805100ba160405688ef0936417202ec05100ba107404287ab056225fa042c591013a2484910405d82b6014402e808507161f543ae80a121b61c5487840a190ce126c8f14085a3be4874910818f21c9017645e8061056249c4ba2910280a700441ac817f001e099419d8051098603c402e804b032e120c28c95eb018e11f401484390832033403480a10eae1d0c3f597a108c611940298551043e1cec2dc863e80c31674108405d80220d4c028805d00c24f6c24540618666126c090405d801e03a4ad4829f00a10046042805126f2065c070800f00ba0704008823100c200cc128824701d2) (q (ReplayFast.packedGroup 6 0xe40308051058e1e0c3ad80c30126082c010878121ae45d4a1391c680430144163877d274e1dfc9eb877b273a030c02180230a0a030200ac0530186004c00a8009045e0144188868d0126082c01c80610efa4e9c1638007140e008a00ac013053a014c18481a90012093c11780130126534400a800b00420c4c061820b007201843be93a700a20b1c003804300460034864844b21a5008e16391690896470200ac0530186004c00494d106125a3c0d4830f049e0bcc04b82970a76187414c8021011e005401181f107f6042c26586d1041600e402882c7056a0ca404a40078416001a04bc05106260d541a98965014d010e8ae87ab0085023e14b8e27053100861ad81f10a7500260298009061e008427381848043014c0048309061e04bc0618013041604f401c80610efe4f5c3c18751049e08bc2ce8051012e0314067801309c2051cb47814f03b206a409e80c300a2024c10582c701ca023c2a6802106a602fc17a4021835204bc028835b0c3a0e6427a802107f6110433193e502322142072c01301261b441aa861d07f614c431d8612819f082c1bd8164818b004c0298097035204f412780c300a25c2c380871107320c4c1aa83530742029e10680a6812f051cb47814f03b2030c13a808d0865002602980c30026024c105813d0072093c1178051012e002406282c7019e001e3c090d7000e471a067c2c70cc6033a062c00b00260f0451440098186004c049813d00a2002435080e5058e1a34005820b0072030ca64835b0626033c06240e584ea170421940c5a1ae45d400691c68183082c0608e16812f014c009824f045e031418884f709e20b841e09561261a4f6c4fd961d06aa0d4c39b81f7065a07642208096818b030c0098093041604f401c80610f061d6c028868d00120c2c7468965018a05fc1a982970c3a0a6400a83fb0ae21e8c1e082c7019e435cad29174819f0e244cc85b122cd0316061805106b6083418980a7858e029a060d5f3219102fe1ad957d0419014e0288013032e02e2021d03f091e41d2017c45f1535004e0288043017e004c0d482c30359004e0608247005e004c02980e107fa08e402880c30086082c16885ad048a16bc161820b007a031400040c18086014405f82c3173d02fe021820b001e014416189150942000a029c20b0086014406d849505cd010e02180bf2a3a003c029823906a60d5408289bf07a228a205fc0530612010c007810506a602fa029c0530462010c402800f05a5014e021800f07a2014c060835514510306021800f017f4f6c16940538086003c028820b017e03040d48053146d03062f2823128ba12ac6878091077102fe02180bd801e1aaa021c265017a030c05f80bd00a2030411c80430f5608bc163916481830b1c82340bf8c6e22f205ec05101730af40e140b38d1e4ada058d2b722062b4c92540a7a1aa47140069172812f14bc3229545059a59fc495406d8b1e182c4bd406588fe353a01ac3cf16da0ea40b44021804218ac1b282b3003607c41bc85f7006a0144a9b80650e5a04fc5718ad7151a4fa433c87c30f7e1eb43a5968b29861ac41108a9680cb198c5524035806a117c0604035806a04fca9c4035804218ac396806505e60b5c3df879710aa54bc11e8235056600d43ef80b308ba055201ac06500a208e411a81f1003617dc0bf851304ca01b4b47803480db00e40b59041076e015472e80732b021d3c03d80a680cb07c400d85f7096203443f4811b04be14ec02c402180420194005811318490196032802114c2117c6104065983e0086010805100da01940058097171219745c5409780ca002c04b805101d602c479984d90206199c62140b180ca002c03680bd185d01960368021012e04bc0328b850042025c0978065019e01444ed80be80db00840588097025e01940368050816301440108097131a03ac2bd87c70ee2002c0588a6b18aa11742838c3518923a6422b8c3a8163002c04b805101d608fc0588a6d188630bc1ec80f8816359fc04bc0510042025c58680651612002c32e8b0e812f02e404b800b090201d204bc0970172014432e800b004203ac5358b8918aa117461a845718763a640588c488173008405c80cf81ca313205cc02101d6043402880eb14ce117461880b9017f1974627406d804201b205cc051012e2e1418180eb14ce1c843e3877108ae30dc05c80bf1889025e06780210566025c4ed80ff189d025e15980510042025c03640cf80420194584800b161e196c5864065822203fa010c02100ca03ac22f8a6280cb0084032875f185101960108b83024603ac07681eb0042033c0289691294e1f1c3b887c30ece019407d8539028206340d880cd2e6604e45834123804230a2076c02114c501960108065019f002c614406580ea0086075806508be033c286802116121cd40678558804300840f0805101da199c62740ed81d6014408180f7019e00840f0812301da310a091c0cf00ca03ac02880f7004207841ec80ed01f3115c61e40ed80a20d2c29a8002819f03ac03284e509d6137c02880cf1612040c61f40cf88be03aa032c02103c25d4c5338a6d01da033c032806881db5d4c07c8a66804300840768113024503b6289800b07ae150c1f485a118222c245c28051050603b2091c0212ea6313a010c0eb08be008453683e901f3150c0288a450f6e) (ReplayFast.packedGroup 6 0x8bc02183cf00325854241838f020e3774af58795071a25dc15184331e72167c6db405b846a002402d822f079e018402584832c2a57ac08380dd00da010c4bb8005175216cc147923f20ce474c92088fd21dd01b6abc956b0e02262a030cf3300860ffc5d4800517f62dac16c806d22b5016e1c98008804300146ec905d243e473404587868013008411a800900a208bc02d8265000a003c00e803f00c215ac8a1915b22b202948a64061801e1cf426c847b00f9016e02880090042015e132800f046a007439e819900f9011e00291d500b6489a010c235045e00240078021007237640234053800a376401c903b2286456c8ac90c7229a1c543394021800a0144004800f0072008411783c101022f9c0b3830500a618e402b80f7228623f48634057800a5c740398a790ea620cc0554053800a100a010c23500423764004800f007208bc023c05701390086002824f046a0024007822f0782014c010856b2076456c8638099228900860108009001e08d426c847b008d014e0048235004206640078047800a0c9a022c0052b0245f40b589bd00a619cc36887cd06b61e3cae8402180120084028800f046a00e41278235001e199c02940218012014411a822f0037093c002800f17ce56040b59041137a025c22840098042006c02282470042014400d825104ca08d4023947d032200140f0800b008a120c04089251776540c092800911d1011e010801b04a2099411a81912786011a00dc1910042012c123823500360084028810501521b94002808114960b8c58280cd10e9006e0c8802100360412018c005014e490a00dc0210a1602a4241804b00c2002c0fe8109067a037c18d8005046a208c04684332a76090400d8b05247e4904916803105bd01860108105004201840cb83d080c306441ad824f004208d424180290027012c00940218042064202fc93d0e89014e002917d02d60214b6289bc805300141ad80bf0626419c92090ef18c6478a010c00500a208d40108081060a017c00c8251000a0d443728a4b055200a449b8afb02662802014c55b1182156200cc00500a208d40108081060a0d4402f822f013600a400c402180be08d4117805104ca093c01c80610136014c021802100d20b341c282cf011e25ea04dc005081a43b2030c0050072208c0058021081a014c0348023011e0334237868d1702234c46b878102ca414c2f686591929014e002803900421034029809b02ca414c2a2905508360562011c06900c2008a04dc005121a48ea010c005004243b202fd36d046a014402f873d035202da02fc00504ca093c02f800510463c140b590412b0226f431c845080bf06a42424047800a011c02f808080af00146ec9453013501560028055003a0f048799229019a0284236844f00ad02c631c8000814f0014878906923aa10148f240378c7200da04dc09b014e0014878906903ae475204ec0050139029e31c8566813b43cc83591d703ae488204dc00520ba473490f88fd21c9025e00280390782151404d90f322b6079c8f381a12452023c04b409b800a18e4878800520d2479404cd71d14a1025e06987ce812b00142929242811f00140b04061819a006a021c0050085014e00280290266431a021c03523a248ec91e906511fa43b2014c005121a04cc014915a8037001400d402991fa450a011c00500d205845bf4021800a23a4257401ba0d21a3c8324019819a01a2009c1f506721582006c59f07ca0622003c0c7004d00160028051000e082c9bc8051000a02e40078019001a0994003820b005203bc1b18120801b01440498005001a001c15e88c4801b0014006820b000e03f2006c00500a2001c105829b000a0144132820b000e039c014891d01dd002626284d1123d001602882c3045e08e4003820b001201440618239000a00340079393045e01843c187d3002612540288007056202cc05840138186167402880070416148c28e92b30026108489d87ab24d1004e003820b0a46212c959400d800e0b1c105816b22fa0ac41b190ca800b0144161822f0472001c10580050013099424f80090001001602882c3018608e41178007041600142c3849f00131eac40e4005847208bc004804b000e093c0068013003600840bf8009009615a4241800f01860144003820b1e660b6c6cb801f035e0f3c1d6802312ee0c2c002850f025a018404e808d0f060a3c3ad9107019a0ebc04d402380a21974a9d402180120fec0cd817f0096120c00780c30b3a01442198f330042008c08386351bba02341e7837e804700d43084021800e082c29183250a39006e2b4800f047204040ea80dd0e1225dc4c54013801e030c1ac8ba928e61da42e38310801b08e4117801306aa00240a4830f001e0144006855b002b54ec32e801e801b08e4117800902920c3c007855b0019004e187800900360d6c0058149025e120c00780c30b3a0144003820b28e6510c2fd81cb0636003412085810f12441cb0580950132204a006c0090292006c2fd800f00a2030c219808d079e198c18a400980a2001c163820b20823c1415887ab22bd001e0048265000e0026009819700a20b0c1638002800f004c0cb8009049e014c11780150596030c009809300a20b1c0038051058e030c009820b007201843be93a70ef64e7401180c100424f6c189800d22ba1eac81f40218416)))) (q (q (ReplayFast.packedGroup 6 0x4742f3401b83ea3e9425f401580a61b4c0304005804e02bc0024009818608e4004400d804a006c00a800d0a2600ac11b80fd0462038401682510066597a016c051004a003400a85e50a26024c00d802b046e036c0168b2501fa03842f185dd04e61e54122402b801a006c00a823700f100960068237002a006c00680cb287601e407e80e10bc608c4012802b181a1662012c01501fa00340658093035201a200dc00d046e006c078800d002a024c0128035001a179400d800f007e3ccc082403581ea00b624a8064804b003400d800f002a1794012402382b600b4032805b03ae011a00dc25f00a2003400a85e50126144c0ad80c90fea093c1328231003602b42f880232dae01bc1e280cd01ad008e09781570a8e0f14033401b805a014c032804b11d6016a00ac239001b00540068513001202f200ac05100460934130800d0a26005400d81a7002a07840048035098613940208d2d2abe08341a282b906d9010615485a70176158c2ba403580121aaa011c00d0a26002405e80228007000c014848d0085008e2898015001201e200dc00d04f2003427585130012055a006c513002a006c0068023006a092402896d700be085c13081f31a8100d600680230a26002400d801500a22c94b6b8249006a010402fc45f15dd01060f98a0d00f24de40748208806b088c11d40238a26002400d800d002a01440208261006a130c01180f4806b002401a40418a26002400a80cb0a26002400d800d006b028c7998034801b144c00d8015001201440398261049a01dc59281f90432085c114825d001a003c15c8040801b170c1e7800d00c604142bb805f065d01de03982610a26014400d8009002a08a40798105058a01c2000c02d0002442c03b92d080e7144c028801b002a0024039825d01960f441c7863c80e70e9c002c005072d01be002849880db0014043406b800a2b7a034c00511c1019e002971c80cb00148fd4061800a480202dc00521c1015e00291f880ab001482c4053800a4812025c00523b5011e00291c8808b00148e54043800a483201bc005242900a600282c0804300148ab401d800a00f409b920e8037008400d80510452086400e8009001e51a400a80d109ce10bc03583350f3e09c415c84bc8043002400a80cb003b0f44004801b003a08a40ab83df05de096c12385bb05d210ba00ec0150012055c1d28050803700540048021001e006c00484c301ea014400e80cb004708a416280f280430f44004943b12b2055c0518051002a03440978021049a098411480d501e60a4449284d10d9100860028483001200b400a91f904760f3c1cb8117177610e40108251050a3a3c19b4021800a4814870866500dd006e08781991641005612f801500120df4004801504ca093c00d8039001600fc002800f00a2002c3f480390042514c21b953b0606077a010c00b07821dd4746844880370054004824f04ca002c355804300120054127826507a2001411d81570d56002c0258483010e0f3c09381172a760e34123800d07e5005612f80150036003c26f80090041006e00486ab002b093c13280510012008c00a800f003605bc3fa80c9006e17c200ac005001e002402c8039022a00540cc832680470f44011824f04ca00240148043807200fe12482872b8d00e6002802d240648148ed90e115be163422840298046093c132800902ae0bbc24180288047093c13280510012008c00784e709b205bc0188015801e03241e080150c720922011c3d100a2099400481270f96008c02582470b11008e0028135010e03245bf8023160500c6002817300b10086002805908f60c9a00dc005005a480c902803723f50066002802d23fa0adc8fd4015800a480c3328ace80270f3400a4009802600241e68051002b199c03a4013802604140028009004e08d400987f10031004e11a800900a2004c00a808300360d24306401b800a009c0589214802b002c1878a2880270c3c0048265002606143824013800a0024013801504ca003c11a804b048e08bc009824f00620c5434788e88027003c005835b049e004a00ac01b002a002411a8051045e0994029801f81f6020a00dc235002a00fc028836104ca093c00281730089005600280150012009c11a8051010603ec00cd15b0c72456200ac009001607d40268a2880230014a294009800a014400c8009002208d400e800f002a006c26f81731e0a41040b5803722f9006e002801d001e160c4ec4015800a014400c8009045e08d400e800f15c20b2c132825100421cf449e97288023002400c805700a1002611a800500a20064007805b0012514c1178053086e010a004c00500b6014400c800f00120f041178011090e0e3c00a801f0616006c0d48326803f13c4094830c802b3cac1ed8067013d00460028051001200644ff822f001e00e40bf801109ca007c185801b0c3a0d4c040809506960154032401180a20054002805100b60c44165801917ce08bc1e0800f007200240bf81f309b2381c0308011087217f4023805502ea03dc237903b22b611448634055800a18e42a2805523ad0046333801080c301a4125845d02f9006e007801b0e79016e00c84eb00120de400780050566153c1ed8615064d006600480190112099411a805104a21cf449e80b6803300641e8404381ee0be200cc009046a016c799838f0726) (q (ReplayFast.packedGroup 4 0x1449a8346800b000c004800d000a004c0f0802700ea0064028834b00b9006602b801d16f5004e1328005000608940048013012608c404880228027001400486aa800b002426180db044a000c0048265049e0014095805500b6012c03d8013012601940ad81ce8027089401c4005849e099400782250012003400280930bc208c4008804f10ca1b1c24b81c9296e564a002c051000600240068013001e04c400d4003800a0144004800d0006002c39a81f509d20acc25586930646277c09d804d063a3a7c1fa943b05760d9c1fd81d500922842001c00500a200240068019001e138c00f80d103c202d44ef847b0005007e002800d002e0024330800900a20064007800d00360d4c0f880e301b1006e04186df01f6008200cc00d004e00140288017025e002417f801903c201d44ef803d006e00a4003860917a6011411886aa80330014004800d007626fa002c0050126003400b815b0012007c007943b025e00943e58323003602bc1fd8018804b001400682311fb20024028801f001e00942fa89ef28ba5c3a012c01f001a001400780090075001600f800f001a005c00480250f960012012c01f001a003c004806d0629007e00680250012014418a802b00e2047c00f402b804e2efc181802e804b00243f4800d03ea2dcc02c815111f2) (ReplayFast.packedGroup 3 0x1e11b843c800b01441a5860c8007003400280090006001c49a80170016005403a40078022003400b8005001601d40018009095624bc009800d001200140088003095624bc013800b00ea005c02986090036181c0038265049e016c00c804a8037019404986aa803301ec339816d0f9a05fc3c781a306b5004600484c301b60144007800d002e009c00180090022024c00c893500d6032200cc0110126093c132800d002e00140018009007210f44974011849e09940068017000600240088019126a019402d804b00a601ec2cb816d02fe0daa00cc00f000a002434980308027015c03086d900a500160018009001a))) (q (ReplayFast.packedGroup 2 0x96c59b400780060024002800d00a2085c10c8229049a09841318007015e170c2cc8d9707c6564a003c00d1a1e07a2002c00300a200240068007000a276c1b54005801a0024001825f00a2001c11b8229049a0984131800113ba277c005800d000a01d2003c027125e24d4003807e801707cc75682a52931) (q (ReplayFast.packedGroup 1 0x340288229046e001406880070002277c43595712876003ca3440078006097c004800501a2085c0068007001602bc5b9800f0f95002e0fa84e902ae) (ReplayFast.packedGroup 0 0x3049a0984131825f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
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
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h84 h86 h88 h90 h104 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,Z6667,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4690,(R Z7234 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1927 40),(R (R Z5419 u87 87) u90 90),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2745 113),(R Z5959 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3979 u72 72),(R Z6812 u68 68),(R u1 Z213 1)⟩,⟨Z1235,(R (R (R Z4823 u72 72) u90 90) u120 120),Z7445,Z1235⟩,⟨(R u42 Z2137 42),(R (R Z5538 u90 90) u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3051 127),Z6091,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4182,Z6960,(R Z506 u90 90)⟩,⟨Z1406,Z4920,(R Z7701 u110 110),Z1406⟩,⟨Z2317,(R (R Z5660 u96 96) u120 120),Z2317,Z2317⟩,⟨(R u127 Z3249 127),Z6226,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4482,Z7104,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5055 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z5780 u36 36) u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z6488,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,Z6703,(R u65 Z27 65)⟩,⟨(R Z941 u20 20),(R Z4724 u120 120),Z7255,(R Z941 u20 20)⟩,⟨Z1943,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1943,Z1943⟩,⟨(R u86 Z2798 86),(R Z5996 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4030 u72 72),(R Z6834 u68 68),(R Z271 u22 22)⟩,⟨Z1289,(R (R Z4855 u72 72) u96 96),Z7575,Z1289⟩,⟨(R u58 (R u42 Z2156 42) 58),(R (R Z5556 u90 90) u120 120),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨Z3116,Z6131,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z545 79),(R Z4368 u87 87),(R Z6988 u110 110),(R u79 Z545 79)⟩,⟨Z1468,(R Z4977 u90 90),Z7736,Z1468⟩,⟨(R u42 Z2355 42),(R (R Z5708 u36 36) u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3267 63),Z6276,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4538 u96 96),Z7125,(R Z719 u110 110)⟩,⟨(R Z1786 u36 36),(R Z5114 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2568 113),Z5805,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3553,Z6534,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z6735 u68 68),(R u1 Z44 1)⟩,⟨Z1038,(R Z4749 u72 72),(R Z7288 u110 110),Z1038⟩,⟨Z2019,(R (R Z5496 u87 87) u120 120),Z2019,Z2019⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6031,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4084 u36 36),(R Z6871 u68 68),(R u15 Z320 15)⟩,⟨Z1305,(R (R Z4873 u72 72) u120 120),(R Z7623 u110 110),Z1305⟩,⟨Z2241,(R Z5580 u90 90),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6156 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z591,(R Z4405 u90 90),Z7034,Z591⟩,⟨Z1504,(R Z5010 u96 96),Z7774,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,Z6330,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4580 u36 36) u120 120),Z7165,(R u79 Z743 79)⟩,⟨Z1846,(R Z5148 u36 36),Z1846,Z1846⟩,⟨(R u113 Z2632 113),Z5827,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z6563,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R Z6756 u68 68),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7358 u110 110),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z5518 u90 90) u120 120),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u58 Z2980 58),Z6063,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,Z6905,(R u65 Z440 65)⟩,⟨Z1370,(R (R Z4898 u72 72) u120 120),Z7662,Z1370⟩,⟨Z2277,(R (R Z5614 u36 36) u120 120),Z2277,Z2277⟩,⟨(R (R Z3226 u110 110) u122 122),Z6195,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4430 u36 36),Z7056,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5031,Z7840,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u104 104),(R Z5757 u36 36),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,Z6430,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),Z4620,Z7196,(R u15 Z761 15)⟩,⟨Z1899,Z5168,Z1899,Z1899⟩,⟨(R u84 Z2688 84),(R Z5860 u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3661,Z6608,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z6676 u110 110),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4698 u120 120),Z7239,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,(R (R Z5427 u87 87) u90 90),Z1931,Z1931⟩,⟨Z2764,(R Z5964 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),(R Z3998 u72 72),(R Z6816 u68 68),(R u65 Z227 65)⟩,⟨Z1254,(R (R Z4828 u36 36) u72 72),Z7459,Z1254⟩,⟨(R u58 (R u42 Z2142 42) 58),(R (R Z5542 u36 36) u90 90),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u127 Z3062 127),Z6102,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4318 u87 87),Z6969,(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),(R Z4962 u87 87),(R Z7708 u110 110),(R u84 Z1428 84)⟩,⟨Z2339,(R (R Z5669 u36 36) u120 120),Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z6242,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4494,Z7109,Z692⟩,⟨(R u42 Z1729 42),(R Z5100 u87 87),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2540 113),(R Z5784 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3500,Z6499,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z6719 u68 68),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4732,Z7263,(R u88 (R u84 Z997 84) 88)⟩,⟨Z1960,(R (R Z5469 u36 36) u87 87),Z1960,Z1960⟩,⟨(R u63 Z2814 63),(R Z6008 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z282,(R (R Z4038 u72 72) u120 120),(R Z6842 u68 68),Z282⟩,⟨Z1293,(R (R Z4859 u36 36) u72 72),Z7582,Z1293⟩,⟨Z2210,(R Z5562 u90 90),Z2210,Z2210⟩,⟨(R Z3120 u122 122),Z6136,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4375 u90 90),Z6995,(R u79 Z556 79)⟩,⟨Z1478,Z4983,Z7754,Z1478⟩,⟨(R u42 Z2359 42),(R (R Z5715 u36 36) u96 96),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3271 63),Z6286,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4548 u96 96),(R Z7133 u110 110),(R Z723 u110 110)⟩,⟨Z1796,Z5129,Z1796,Z1796⟩,⟨(R u113 Z2574 113),Z5809,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3566,Z6539,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R Z6740 u68 68),(R u65 Z69 65)⟩,⟨(R u86 Z1058 86),(R Z4756 u72 72),Z7321,(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),(R Z5501 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6038,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4092,Z6885,(R u40 Z357 40)⟩,⟨Z1309,(R Z4878 u72 72),Z7635,Z1309⟩,⟨(R u42 Z2246 42),(R (R Z5584 u90 90) u120 120),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3163 127),Z6162,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,(R (R Z4409 u90 90) u120 120),Z7041,Z603⟩,⟨Z1512,(R Z5015 u36 36),(R Z7792 u110 110),Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5741 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z6338,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R Z4588 u36 36),Z7176,(R u79 Z747 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5154 u36 36) u120 120),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2636 113),(R Z5832 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,Z6578,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,(R Z3895 u72 72),(R Z6761 u68 68),Z146⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7390,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2084 42),(R (R Z5522 u36 36) u90 90),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u58 Z2987 58),Z6068,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4138,Z6909,(R u65 Z449 65)⟩,⟨Z1388,(R (R Z4902 u72 72) u120 120),(R Z7678 u110 110),Z1388⟩,⟨Z2287,Z5623,Z2287,Z2287⟩,⟨(R u63 Z3232 63),Z6200,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4446,Z7066,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5035,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z5762 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z6439,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),(R Z4638 u120 120),Z7215,(R u15 Z765 15)⟩,⟨Z1906,Z5179,Z1906,Z1906⟩,⟨Z2700,Z5865,Z2700,Z2700⟩,⟨Z3689,(R Z6616 u110 110),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3749,Z6683,(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4708,(R Z7244 u110 110),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 Z1935 40),(R Z5439 u87 87),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2776 u22 22),(R Z5978 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4010 u36 36) u72 72),(R Z6821 u68 68),(R u65 Z238 65)⟩,⟨Z1274,(R (R Z4838 u72 72) u96 96),Z7476,Z1274⟩,⟨(R u42 Z2147 42),(R (R Z5547 u36 36) u90 90),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u58 Z3086 58),Z6108,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4334 u87 87),Z6976,(R u15 Z519 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z4966 u90 90),(R Z7719 u110 110),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2345 u110 110),Z5679,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3257 127),Z6251,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,Z4506,(R Z7114 u110 110),Z696⟩,⟨Z1754,(R (R Z5104 u90 90) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2544 49),(R Z5788 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6515,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R Z6725 u68 68),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4740 u72 72) u96 96),Z7278,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1973 u104 104),(R Z5477 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z6015 u68 68) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4048 u72 72),(R Z6850 u68 68),(R u86 Z292 86)⟩,⟨(R u58 Z1297 58),(R (R Z4864 u36 36) u72 72),Z7586,(R u58 Z1297 58)⟩,⟨Z2217,(R Z5572 u90 90),Z2217,Z2217⟩,⟨Z3124,Z6146,Z3124,Z3124⟩⟩,⟨⟨Z579,(R (R Z4380 u90 90) u96 96),(R Z7012 u110 110),Z579⟩,⟨Z1494,(R Z4991 u96 96),(R Z7759 u110 110),Z1494⟩,⟨Z2363,(R Z5721 u96 96),Z2363,Z2363⟩,⟨(R u127 Z3291 127),Z6307,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4554 u36 36),Z7143,(R u15 Z731 15)⟩,⟨Z1800,Z5137,Z1800,Z1800⟩,⟨(R u49 Z2597 49),Z5813,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,Z6548,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z6746 u68 68),Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4760 u72 72),Z7338,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2034 40),(R (R Z5506 u87 87) u120 120),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2958 113),Z6044,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4108,Z6895,Z406⟩,⟨Z1350,(R Z4882 u72 72),Z7641,Z1350⟩,⟨(R u42 Z2254 42),(R Z5599 u96 96),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3177,Z6172,Z3177,Z3177⟩⟩,⟨⟨(R Z612 u68 68),(R Z4416 u90 90),Z7045,(R Z612 u68 68)⟩,⟨(R Z1522 u22 22),(R Z5019 u36 36),Z7806,(R Z1522 u22 22)⟩,⟨Z2454,(R Z5748 u96 96),Z2454,Z2454⟩,⟨Z3357,Z6344,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),Z4604,Z7183,(R u79 Z751 79)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5159,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5836 u120 120),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3635,Z6584,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3934 u36 36),(R Z6781 u68 68),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1122 86),(R (R Z4814 u72 72) u90 90),Z7413,(R u86 Z1122 86)⟩,⟨Z2122,(R (R Z5529 u90 90) u120 120),Z2122,Z2122⟩,⟨(R u63 Z3030 63),Z6079,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z459,Z4156,Z6914,Z459⟩,⟨Z1393,(R Z4910 u96 96),Z7689,Z1393⟩,⟨(R Z2291 u106 106),Z5648,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3238 63),Z6211,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4462,Z7077,(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z5045,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2527 113),(R Z5766 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z6451,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z785 79),Z4648,Z7222,(R u79 Z785 79)⟩,⟨Z1918,Z5186,Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R Z5869 u120 120),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3694,Z6623,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z6694 u110 110),(R u65 Z23 65)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4716,Z7251,(R u86 (R u84 Z903 84) 86)⟩,⟨(R u40 Z1939 40),(R Z5452 u87 87),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u86 Z2788 86),(R Z5991 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z262,(R Z4018 u72 72),(R Z6826 u68 68),Z262⟩,⟨(R Z1283 u90 90),(R Z4848 u72 72),Z7486,(R Z1283 u90 90)⟩,⟨(R u58 (R u42 Z2152 42) 58),(R Z5551 u90 90),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨Z3105,Z6120,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z531 15),(R Z4354 u87 87),Z6982,(R u15 Z531 15)⟩,⟨Z1455,(R Z4971 u90 90),Z7724,Z1455⟩,⟨Z2351,Z5701,Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z6260,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4518 u96 96),Z7119,Z708⟩,⟨Z1761,(R Z5109 u90 90),Z1761,Z1761⟩,⟨(R u49 Z2548 49),Z5795,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3538,Z6522,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R Z6729 u68 68),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4745 u72 72),(R Z7283 u110 110),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1977,(R (R Z5485 u87 87) u120 120),Z1977,Z1977⟩,⟨(R u40 Z2871 40),(R Z6022 u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4074,(R (R Z6859 u68 68) u110 110),(R u15 Z308 15)⟩,⟨(R u58 Z1301 58),(R Z4868 u72 72),(R Z7601 u110 110),(R u58 Z1301 58)⟩,⟨Z2236,(R Z5576 u90 90),Z2236,Z2236⟩,⟨(R u63 Z3138 63),Z6151,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z586,(R Z4398 u90 90),(R Z7027 u110 110),Z586⟩,⟨Z1499,(R Z5004 u96 96),(R Z7764 u110 110),Z1499⟩,⟨(R u42 Z2367 42),(R Z5726 u96 96),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3317,Z6312,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R Z4570 u36 36),(R Z7159 u110 110),(R u15 Z737 15)⟩,⟨Z1813,(R Z5144 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2621 113),Z5823,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3596,(R Z6556 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R Z6752 u68 68),(R u1 Z102 1)⟩,⟨(R u86 Z1109 86),(R Z4766 u72 72),Z7345,(R u86 Z1109 86)⟩,⟨(R u40 Z2044 40),(R (R Z5510 u90 90) u96 96),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u58 Z2972 58),Z6054,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4112 u120 120),Z6899,(R u1 Z423 1)⟩,⟨Z1361,(R Z4893 u72 72),(R Z7648 u110 110),Z1361⟩,⟨Z2273,(R Z5606 u96 96),Z2273,Z2273⟩,⟨Z3197,Z6186,Z3197,Z3197⟩⟩,⟨⟨(R Z616 u68 68),Z4422,Z7050,(R Z616 u68 68)⟩,⟨(R u86 Z1546 86),Z5025,(R Z7833 u110 110),(R u86 Z1546 86)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5752 u96 96),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3375,Z6411,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),(R Z4612 u120 120),Z7189,(R u79 Z757 79)⟩,⟨Z1893,Z5163,Z1893,Z1893⟩,⟨Z2681,Z5856,Z2681,Z2681⟩,⟨Z3644,Z6594,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3967,(R Z6791 u68 68),Z194⟩,⟨(R Z1150 u24 24),(R (R Z4818 u72 72) u90 90),Z7432,(R Z1150 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5533 u90 90) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6086 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 Z477 42),Z4172,Z6926,(R u42 Z477 42)⟩,⟨Z1398,Z4916,Z7694,Z1398⟩,⟨Z2295,(R (R Z5653 u36 36) u96 96),Z2295,Z2295⟩,⟨(R u63 Z3242 63),(R Z6219 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4470 u96 96),Z7095,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5051 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z5776 u36 36) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6472,Z3467,Z3467⟩⟩,⟨⟨Z811,(R Z4682 u120 120),Z7227,Z811⟩,⟨Z1923,(R Z5190 u120 120),Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R Z5938 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3716,(R Z6659 u110 110),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z6668,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4692,Z7235,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1928 40),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2750,(R Z5960 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z3980 u72 72),(R Z6813 u68 68),(R u65 Z221 65)⟩,⟨Z1236,(R (R Z4824 u72 72) u90 90),(R Z7449 u110 110),Z1236⟩,⟨(R u42 Z2138 42),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),Z6094,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4186,Z6961,(R Z507 u106 106)⟩,⟨Z1407,(R (R Z4952 u87 87) u90 90),Z7702,Z1407⟩,⟨Z2318,(R Z5661 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6227,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4484,Z7105,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5092 u36 36) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z5781 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z6494,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R Z6713 u68 68),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R Z4726 u120 120),Z7259,(R u84 Z951 84)⟩,⟨Z1944,(R (R Z5462 u87 87) u96 96),Z1944,Z1944⟩,⟨(R u86 Z2799 86),(R Z5998 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4032 u72 72),(R (R Z6835 u68 68) u110 110),(R Z272 u22 22)⟩,⟨Z1290,(R (R (R Z4856 u72 72) u96 96) u120 120),Z7576,Z1290⟩,⟨(R u42 Z2158 42),(R Z5557 u90 90),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3117,Z6132,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z550 79),(R Z4370 u90 90),Z6989,(R u79 Z550 79)⟩,⟨Z1470,(R Z4978 u90 90),Z7743,Z1470⟩,⟨Z2356,(R (R Z5712 u36 36) u96 96),Z2356,Z2356⟩,⟨(R u63 Z3268 63),(R Z6278 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4542 u96 96) u120 120),Z7126,(R Z720 u110 110)⟩,⟨(R Z1787 u36 36),Z5118,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),Z5806,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3555,Z6535,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R Z6736 u68 68),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R Z4750 u72 72),Z7290,(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),(R Z5498 u87 87),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6032,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4086,(R Z6872 u68 68),(R u79 Z341 79)⟩,⟨(R u58 Z1306 58),(R Z4874 u72 72),(R Z7627 u110 110),(R u58 Z1306 58)⟩,⟨Z2242,(R (R Z5581 u90 90) u120 120),Z2242,Z2242⟩,⟨(R u127 Z3153 127),Z6158,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z594,(R Z4406 u90 90),Z7037,Z594⟩,⟨Z1506,(R Z5011 u96 96),Z7784,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3322,Z6331,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z744 79),(R Z4582 u36 36),(R Z7167 u110 110),(R u79 Z744 79)⟩,⟨Z1847,(R Z5151 u36 36),Z1847,Z1847⟩,⟨(R u113 Z2633 113),Z5828,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z6564,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R Z6758 u68 68),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R (R Z4803 u36 36) u72 72) u87 87),Z7365,(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5519 u90 90),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u58 (R u42 Z2981 42) 58),Z6064,(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4130 u87 87),Z6906,(R u65 Z441 65)⟩,⟨Z1371,(R Z4899 u72 72),(R Z7663 u110 110),Z1371⟩,⟨Z2278,(R Z5615 u36 36),Z2278,Z2278⟩,⟨(R Z3227 u110 110),Z6196,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4432 u36 36),Z7057,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5032,Z7846,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z5758 u36 36) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z6434 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),Z4626,(R Z7198 u110 110),(R u15 Z762 15)⟩,⟨Z1900,(R Z5169 u120 120),Z1900,Z1900⟩,⟨(R u84 Z2689 84),(R Z5861 u120 120),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3663,Z6610,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z6678,(R u1 Z12 1)⟩,⟨Z864,(R Z4700 u120 120),Z7240,Z864⟩,⟨Z1932,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1932,Z1932⟩,⟨Z2767,(R Z5966 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z232 65),(R Z4002 u72 72),(R Z6818 u68 68),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z4835 u72 72) u120 120),Z7462,Z1259⟩,⟨(R u58 (R u42 Z2144 42) 58),(R (R Z5543 u36 36) u90 90),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u127 Z3063 127),Z6103,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4322 u87 87),Z6971,(R (R Z511 u90 90) u106 106)⟩,⟨(R u84 Z1429 84),(R (R Z4963 u87 87) u120 120),Z7709,(R u84 Z1429 84)⟩,⟨(R Z2342 u110 110),(R Z5670 u36 36),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3254 127),Z6246,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4496,Z7110,Z693⟩,⟨(R Z1735 u36 36),(R Z5101 u87 87),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2541,(R Z5785 u36 36),Z2541,Z2541⟩,⟨Z3505,Z6503,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z6720 u68 68),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z4733 u72 72),Z7266,(R u84 Z998 84)⟩,⟨Z1969,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1969,Z1969⟩,⟨(R u63 Z2815 63),(R Z6010 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4042 u72 72),(R Z6843 u68 68),(R u86 Z283 86)⟩,⟨Z1294,(R (R Z4860 u36 36) u72 72),Z7583,Z1294⟩,⟨Z2211,(R (R Z5563 u90 90) u120 120),Z2211,Z2211⟩,⟨(R Z3121 u122 122),Z6138,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4376 u90 90),(R Z6997 u110 110),(R u79 Z557 79)⟩,⟨Z1479,Z4987,(R Z7755 u110 110),Z1479⟩,⟨(R u42 Z2360 42),(R (R Z5716 u36 36) u96 96),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3272 63),Z6288,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4550 u96 96),Z7134,(R u15 Z726 15)⟩,⟨Z1797,Z5134,Z1797,Z1797⟩,⟨(R u113 Z2577 113),Z5810,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,Z6540,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z6742 u68 68),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R (R Z4757 u72 72) u96 96),Z7322,(R Z1075 u87 87)⟩,⟨Z2029,(R (R Z5503 u87 87) u120 120),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6040,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4098,Z6888,(R u40 Z360 40)⟩,⟨Z1341,(R Z4879 u72 72),Z7638,Z1341⟩,⟨Z2248,(R (R Z5585 u90 90) u120 120),Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z6163,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z604,(R (R Z4410 u90 90) u120 120),Z7042,Z604⟩,⟨Z1513,(R Z5016 u36 36),Z7794,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5743 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z6339,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4592,Z7177,(R u79 Z748 79)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5155 u36 36),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2645,Z5833,Z2645,Z2645⟩,⟨Z3620,Z6580,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z152,Z3899,(R Z6762 u68 68),Z152⟩,⟨(R u86 Z1119 86),(R (R Z4811 u72 72) u87 87),(R Z7392 u110 110),(R u86 Z1119 86)⟩,⟨(R u42 Z2090 42),(R Z5523 u90 90),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3018,Z6070,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4142,Z6911,(R u65 Z450 65)⟩,⟨Z1389,(R Z4903 u72 72),Z7679,Z1389⟩,⟨Z2288,Z5626,Z2288,Z2288⟩,⟨(R u63 Z3233 63),Z6202,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4450,Z7069,(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z5042,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2524 49),(R Z5763 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z6442,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z766 15),(R Z4640 u120 120),Z7216,(R u15 Z766 15)⟩,⟨Z1911,Z5181,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z5866 u120 120),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3690,Z6618,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z6690 u110 110),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R Z4710 u120 120),Z7245,(R Z888 u20 20)⟩,⟨(R u40 Z1936 40),(R (R Z5444 u36 36) u87 87),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2777 u22 22),(R Z5982 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4012 u36 36) u72 72),(R Z6823 u68 68),(R u65 Z239 65)⟩,⟨Z1277,(R Z4845 u72 72),Z7477,Z1277⟩,⟨(R u58 (R u42 Z2148 42) 58),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R u58 Z3087 58),Z6110,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4336 u87 87),Z6977,(R u15 Z524 15)⟩,⟨Z1447,(R (R Z4968 u90 90) u96 96),Z7720,Z1447⟩,⟨Z2347,Z5683,Z2347,Z2347⟩,⟨(R u127 Z3258 127),Z6254,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,Z4510,Z7115,Z697⟩,⟨Z1757,(R (R Z5105 u36 36) u90 90),Z1757,Z1757⟩,⟨(R u49 Z2545 49),Z5792,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R Z6518 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R Z6726 u68 68),(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),(R (R Z4741 u36 36) u72 72),(R Z7279 u110 110),(R u84 Z1005 84)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5478 u87 87) u120 120),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6016 u68 68) u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4062 u87 87),(R (R Z6852 u68 68) u110 110),(R u86 Z293 86)⟩,⟨(R u58 Z1298 58),(R (R (R Z4865 u36 36) u72 72) u120 120),Z7592,(R u58 Z1298 58)⟩,⟨Z2218,(R Z5573 u90 90),Z2218,Z2218⟩,⟨(R u63 Z3127 63),Z6148,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,(R (R Z4384 u36 36) u90 90),Z7014,Z580⟩,⟨Z1495,Z5001,Z7760,Z1495⟩,⟨Z2364,(R (R Z5722 u96 96) u120 120),Z2364,Z2364⟩,⟨(R u127 Z3293 127),Z6308,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4556 u36 36),Z7146,(R u15 Z732 15)⟩,⟨Z1808,(R (R Z5138 u36 36) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5814 u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,Z6551,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R Z6748 u68 68),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4763 u72 72),(R Z7339 u110 110),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2038 40),(R (R Z5507 u87 87) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2961 u122 122),Z6050,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4109 u120 120),Z6896,(R u1 Z414 1)⟩,⟨Z1355,(R Z4890 u72 72),Z7644,Z1355⟩,⟨(R u42 Z2255 42),(R Z5600 u96 96),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u58 Z3194 58),Z6174,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4418 u90 90),Z7047,(R Z613 u68 68)⟩,⟨(R u86 Z1534 86),(R Z5020 u36 36),(R Z7812 u110 110),(R u86 Z1534 86)⟩,⟨(R u40 Z2465 40),(R Z5749 u96 96),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3359,Z6402,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),Z4606,(R Z7184 u110 110),(R u79 Z752 79)⟩,⟨Z1871,Z5160,Z1871,Z1871⟩,⟨(R (R Z2671 u20 20) u36 36),Z5837,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3639,(R Z6587 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3939,(R Z6782 u68 68),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 Z1127 86),(R (R (R Z4815 u72 72) u90 90) u96 96),Z7423,(R u86 Z1127 86)⟩,⟨Z2125,(R Z5530 u90 90),Z2125,Z2125⟩,⟨(R u63 Z3031 63),Z6080,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z471,Z4160,Z6915,Z471⟩,⟨Z1394,(R Z4911 u36 36),Z7691,Z1394⟩,⟨(R Z2292 u106 106),Z5649,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3239 63),Z6214,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4464,(R Z7078 u110 110),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z5046,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2528 113),(R Z5767 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z6454,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z788 79),Z4676,(R Z7223 u110 110),(R u79 Z788 79)⟩,⟨Z1919,(R Z5187 u120 120),Z1919,Z1919⟩,⟨(R u113 Z2727 113),(R Z5870 u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3696,Z6624,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z6695 u110 110),(R u65 Z24 65)⟩,⟨Z917,Z4718,Z7252,Z917⟩,⟨(R u40 Z1940 40),(R Z5453 u87 87),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u86 Z2789 86),(R Z5992 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4020 u72 72),(R Z6827 u68 68),(R Z268 u22 22)⟩,⟨(R Z1285 u90 90),(R (R (R Z4849 u36 36) u72 72) u96 96),Z7567,(R Z1285 u90 90)⟩,⟨(R u58 (R u42 Z2153 42) 58),(R Z5553 u90 90),(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨Z3107,Z6122,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4358 u87 87) u120 120),Z6984,(R u79 Z539 79)⟩,⟨Z1464,(R Z4973 u90 90),(R Z7727 u110 110),Z1464⟩,⟨Z2352,Z5704,Z2352,Z2352⟩,⟨(R u127 Z3263 127),Z6270,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z709,(R Z4520 u96 96),Z7120,Z709⟩,⟨(R Z1762 u106 106),(R Z5111 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z5802,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3539,Z6523,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R Z6731 u68 68),(R u1 Z41 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4746 u72 72),Z7284,(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u40 Z1978 40),(R Z5486 u87 87),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2873 40),(R Z6023 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4078 u96 96),(R Z6860 u68 68),(R u15 Z309 15)⟩,⟨Z1302,(R Z4870 u72 72),Z7602,Z1302⟩,⟨Z2237,(R Z5577 u90 90),Z2237,Z2237⟩,⟨(R u63 Z3139 63),Z6152,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z587,(R Z4400 u90 90),Z7028,Z587⟩,⟨Z1500,(R Z5006 u96 96),Z7766,Z1500⟩,⟨Z2368,(R Z5727 u96 96),Z2368,Z2368⟩,⟨Z3318,Z6314,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z739 15),(R Z4574 u36 36),Z7160,(R u15 Z739 15)⟩,⟨Z1814,(R (R Z5145 u96 96) u120 120),Z1814,Z1814⟩,⟨(R u113 Z2622 113),Z5824,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3602,Z6558,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z6753 u68 68),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R Z4767 u72 72),(R Z7349 u110 110),(R u86 Z1110 86)⟩,⟨(R u40 Z2045 40),(R (R Z5511 u36 36) u90 90),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u58 (R u42 Z2977 42) 58),Z6058,(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4114,Z6901,(R u1 Z426 1)⟩,⟨Z1364,(R Z4894 u72 72),Z7649,Z1364⟩,⟨Z2274,(R Z5607 u96 96),Z2274,Z2274⟩,⟨Z3201,Z6190,Z3201,Z3201⟩⟩,⟨⟨(R Z617 u68 68),Z4424,Z7051,(R Z617 u68 68)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5026 u120 120),Z7835,(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z5753 u36 36),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3378,Z6414,Z3378,Z3378⟩⟩,⟨⟨Z758,Z4614,Z7190,Z758⟩,⟨Z1894,Z5164,Z1894,Z1894⟩,⟨(R u84 Z2682 84),(R Z5857 u120 120),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3645,Z6595,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3974 u72 72),(R Z6806 u68 68),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z4820 u72 72) u90 90),Z7436,(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5534 u90 90) u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6087 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4174,Z6929,(R u42 Z478 42)⟩,⟨Z1400,Z4917,Z7695,Z1400⟩,⟨Z2300,(R Z5654 u96 96),Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z6220 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4474 u36 36),Z7096,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R Z5777 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6482,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4684 u120 120),Z7228,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,(R Z5191 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2738 113),(R Z5954 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3718,(R Z6660 u110 110),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z6674 u110 110),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4694,Z7236,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1929,Z1929⟩,⟨Z2753,(R Z5962 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3990 u72 72) u87 87),(R (R Z6814 u68 68) u110 110),(R u65 Z225 65)⟩,⟨Z1247,(R (R Z4825 u72 72) u90 90),Z7455,Z1247⟩,⟨(R u58 (R u42 Z2139 42) 58),(R (R Z5540 u90 90) u96 96),(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨(R u127 Z3057 127),Z6095,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4188,Z6966,(R (R Z508 u90 90) u106 106)⟩,⟨Z1410,(R (R Z4955 u87 87) u96 96),Z7703,Z1410⟩,⟨Z2319,(R Z5662 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z6228,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4490,Z7107,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5098 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z5782 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z6495,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,(R Z6714 u68 68),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z4728 u120 120),(R Z7261 u110 110),(R u84 Z952 84)⟩,⟨Z1956,(R (R Z5463 u87 87) u96 96),Z1956,Z1956⟩,⟨(R Z2800 u120 120),(R Z5999 u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4034 u72 72),(R Z6836 u68 68),(R Z273 u22 22)⟩,⟨Z1291,(R (R Z4857 u72 72) u96 96),Z7578,Z1291⟩,⟨Z2189,(R Z5558 u90 90),Z2189,Z2189⟩,⟨(R Z3118 u122 122),Z6134,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4371 u90 90),Z6990,(R u79 Z551 79)⟩,⟨Z1471,(R Z4980 u96 96),(R Z7744 u110 110),Z1471⟩,⟨Z2357,(R (R Z5713 u36 36) u96 96),Z2357,Z2357⟩,⟨(R u63 Z3269 63),(R Z6280 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4544 u96 96) u120 120),Z7131,(R Z721 u110 110)⟩,⟨(R Z1788 u36 36),(R Z5127 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2571 113),Z5807,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3557,Z6536,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z6737 u68 68),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),(R (R Z4753 u72 72) u87 87),Z7296,(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),(R Z5499 u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),Z6034,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4088,(R (R Z6879 u68 68) u110 110),(R u79 Z344 79)⟩,⟨(R u58 Z1307 58),(R Z4875 u72 72),Z7633,(R u58 Z1307 58)⟩,⟨(R u42 Z2243 42),(R Z5582 u90 90),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3154 127),Z6159,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z595,(R Z4407 u90 90),Z7038,Z595⟩,⟨Z1507,(R Z5012 u36 36),Z7785,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z6335 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z4584 u36 36),(R Z7168 u110 110),(R u79 Z745 79)⟩,⟨Z1852,(R Z5152 u36 36),Z1852,Z1852⟩,⟨(R u113 Z2634 113),Z5830,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z6570,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R Z6759 u68 68),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4804 u72 72) u87 87),(R Z7366 u110 110),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5520 u90 90),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u58 Z2983 58),Z6066,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4134 u90 90),Z6907,(R u65 Z446 65)⟩,⟨Z1381,(R Z4900 u72 72),Z7673,Z1381⟩,⟨Z2285,(R Z5616 u36 36),Z2285,Z2285⟩,⟨(R (R Z3228 u110 110) u122 122),Z6198,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4434,Z7058,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5033 u120 120),(R Z7849 u110 110),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5759 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R Z6435 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),Z4634,Z7199,(R u15 Z763 15)⟩,⟨Z1901,Z5170,Z1901,Z1901⟩,⟨(R u84 Z2693 84),(R Z5863 u120 120),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3665,Z6611,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z6679,(R u1 Z16 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4702,Z7242,(R (R Z885 u20 20) u22 22)⟩,⟨Z1933,(R (R Z5429 u87 87) u90 90),Z1933,Z1933⟩,⟨Z2774,(R Z5968 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4006 u72 72) u96 96),(R Z6819 u68 68),(R u65 Z233 65)⟩,⟨Z1260,(R Z4836 u72 72),(R Z7464 u110 110),Z1260⟩,⟨(R u42 Z2145 42),(R (R Z5545 u36 36) u90 90),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3071,Z6104,Z3071,Z3071⟩⟩,⟨⟨Z512,(R (R Z4326 u87 87) u96 96),Z6972,Z512⟩,⟨Z1430,(R Z4964 u87 87),Z7710,Z1430⟩,⟨(R Z2343 u110 110),(R Z5671 u36 36),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3255 127),Z6248,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4498,Z7112,Z694⟩,⟨Z1750,(R Z5102 u90 90),Z1750,Z1750⟩,⟨(R u49 Z2542 49),(R (R Z5786 u36 36) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,Z6511,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R Z6721 u68 68),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),(R (R Z4737 u72 72) u90 90),(R Z7268 u110 110),(R u84 Z1000 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5471 u36 36) u87 87),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u63 Z2824 63),(R Z6011 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4044 u72 72),(R (R Z6844 u68 68) u110 110),(R u86 Z290 86)⟩,⟨(R u58 Z1295 58),(R (R Z4862 u36 36) u72 72),(R Z7584 u110 110),(R u58 Z1295 58)⟩,⟨Z2212,(R Z5564 u90 90),Z2212,Z2212⟩,⟨Z3122,Z6139,Z3122,Z3122⟩⟩,⟨⟨Z562,(R (R Z4378 u90 90) u96 96),Z6998,Z562⟩,⟨Z1480,(R Z4988 u120 120),Z7756,Z1480⟩,⟨(R u42 Z2361 42),(R Z5717 u96 96),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3273 63),Z6298,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4552 u96 96),Z7137,(R u15 Z727 15)⟩,⟨Z1798,(R Z5135 u120 120),Z1798,Z1798⟩,⟨(R Z2593 u122 122),(R Z5811 u120 120),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3575,Z6546,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R (R Z6744 u68 68) u110 110),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4758 u36 36) u72 72),Z7330,(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 Z2032 40),(R Z5504 u87 87),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2955 113),Z6042,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4100,Z6889,(R u40 Z366 40)⟩,⟨Z1343,(R (R Z4880 u72 72) u120 120),(R Z7639 u110 110),Z1343⟩,⟨Z2249,(R Z5586 u90 90),Z2249,Z2249⟩,⟨(R u127 Z3165 127),Z6164,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z607,(R (R Z4411 u90 90) u120 120),Z7043,Z607⟩,⟨Z1516,(R Z5017 u36 36),(R Z7804 u110 110),Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5746 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z6342,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4600,Z7178,(R u79 Z749 79)⟩,⟨(R Z1868 u68 68),(R Z5156 u36 36),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2647,Z5834,Z2647,Z2647⟩,⟨Z3632,Z6582,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3903,(R Z6768 u68 68),(R Z162 u20 20)⟩,⟨(R u86 Z1120 86),(R (R Z4812 u72 72) u87 87),Z7411,(R u86 Z1120 86)⟩,⟨Z2109,(R Z5526 u90 90),Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6071,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u96 96),Z6912,(R u65 Z452 65)⟩,⟨Z1390,(R Z4907 u90 90),Z7680,Z1390⟩,⟨(R Z2289 u106 106),Z5628,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3235 63),Z6203,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4454,Z7070,(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5043,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5764 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z6443,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z767 15),Z4642,Z7217,(R u15 Z767 15)⟩,⟨Z1912,Z5183,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z5867 u120 120),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3691,Z6619,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z6691 u110 110),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),(R Z4712 u120 120),Z7246,(R Z889 u22 22)⟩,⟨(R u40 Z1937 40),(R Z5450 u87 87),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2778 u22 22),(R Z5986 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z244,(R Z4014 u72 72),(R Z6824 u68 68),Z244⟩,⟨Z1280,(R (R Z4846 u72 72) u120 120),(R Z7479 u110 110),Z1280⟩,⟨(R u58 (R u42 Z2150 42) 58),(R (R Z5549 u36 36) u90 90),(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨Z3091,Z6112,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z529 15),(R Z4346 u87 87),(R Z6978 u110 110),(R u15 Z529 15)⟩,⟨Z1452,(R (R Z4969 u36 36) u90 90),Z7721,Z1452⟩,⟨(R u42 Z2349 42),(R Z5684 u120 120),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3259 127),Z6256,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4512,Z7116,Z702⟩,⟨(R Z1759 u106 106),(R Z5106 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z5793 u120 120),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3525,(R Z6519 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R (R Z6727 u68 68) u110 110),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4742 u72 72),Z7280,(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1975 u110 110),(R Z5479 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u40 Z2862 40),(R Z6018 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R Z295 u72 72),Z4070,(R Z6853 u68 68),(R Z295 u72 72)⟩,⟨Z1299,(R (R Z4866 u36 36) u72 72),(R Z7593 u110 110),Z1299⟩,⟨Z2219,(R (R Z5574 u90 90) u120 120),Z2219,Z2219⟩,⟨(R u63 Z3128 63),Z6149,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,(R Z4386 u90 90),(R Z7023 u110 110),Z581⟩,⟨Z1496,(R (R Z5002 u36 36) u96 96),Z7761,Z1496⟩,⟨(R u42 Z2365 42),(R Z5723 u96 96),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3296 127),Z6310,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4558 u36 36),Z7150,(R u15 Z734 15)⟩,⟨Z1809,(R Z5139 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z5815 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3594,(R Z6554 u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z6749 u68 68),(R u1 Z91 1)⟩,⟨(R u86 Z1107 86),(R Z4764 u72 72),Z7343,(R u86 Z1107 86)⟩,⟨(R u40 Z2039 40),(R Z5508 u87 87),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u58 (R u42 Z2968 42) 58),Z6051,(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u120 120),(R Z6897 u110 110),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z4891 u72 72) u120 120),Z7646,Z1356⟩,⟨(R u42 Z2258 42),(R Z5604 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u58 Z3195 58),Z6176,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z614,(R Z4419 u90 90),Z7048,Z614⟩,⟨(R u86 Z1535 86),Z5021,(R Z7813 u110 110),(R u86 Z1535 86)⟩,⟨Z2477,(R (R Z5750 u96 96) u120 120),Z2477,Z2477⟩,⟨Z3372,Z6407,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4608,Z7185,(R u79 Z753 79)⟩,⟨Z1873,Z5161,Z1873,Z1873⟩,⟨(R (R Z2672 u20 20) u36 36),Z5853,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3641,(R Z6588 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3959,(R Z6787 u68 68),(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,(R (R (R Z4816 u36 36) u72 72) u90 90),Z7426,Z1141⟩,⟨Z2128,(R Z5531 u90 90),Z2128,Z2128⟩,⟨(R u63 Z3035 63),Z6082,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4168,Z6919,(R u42 Z472 42)⟩,⟨Z1395,Z4912,Z7692,Z1395⟩,⟨Z2293,(R Z5650 u120 120),Z2293,Z2293⟩,⟨(R u63 Z3240 63),Z6215,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,Z7079,(R u79 Z656 79)⟩,⟨Z1659,Z5047,Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R Z5774 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z6458,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z791 79),Z4678,Z7224,(R u79 Z791 79)⟩,⟨Z1920,Z5188,Z1920,Z1920⟩,⟨(R u113 Z2731 113),(R Z5872 u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,Z6654,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z6696 u110 110),(R u65 Z25 65)⟩,⟨Z934,Z4720,(R Z7253 u110 110),Z934⟩,⟨Z1941,(R (R Z5455 u87 87) u96 96),Z1941,Z1941⟩,⟨Z2796,(R Z5994 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z269,(R Z4026 u72 72),(R Z6829 u68 68),Z269⟩,⟨(R Z1286 u90 90),(R (R Z4850 u72 72) u96 96),Z7568,(R Z1286 u90 90)⟩,⟨(R u42 Z2154 42),(R Z5554 u90 90),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3114,Z6126,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z543 79),(R Z4362 u87 87),Z6986,(R u79 Z543 79)⟩,⟨Z1465,(R Z4975 u90 90),(R Z7728 u110 110),Z1465⟩,⟨(R u42 Z2353 42),(R Z5705 u120 120),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3264,Z6272,Z3264,Z3264⟩⟩,⟨⟨Z714,(R Z4522 u96 96),Z7123,Z714⟩,⟨(R Z1763 u106 106),(R (R Z5112 u90 90) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z5803,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3540,Z6526,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R Z6732 u68 68),(R u1 Z42 1)⟩,⟨Z1023,(R Z4747 u72 72),Z7285,Z1023⟩,⟨Z2015,(R Z5487 u87 87),Z2015,Z2015⟩,⟨(R Z2881 u24 24),(R Z6024 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4080 u96 96),(R Z6861 u68 68),(R u15 Z314 15)⟩,⟨(R u58 Z1303 58),(R Z4871 u72 72),Z7603,(R u58 Z1303 58)⟩,⟨Z2238,(R (R Z5578 u90 90) u120 120),Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R Z6154 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,(R Z4402 u90 90),(R Z7031 u110 110),Z588⟩,⟨Z1501,(R Z5008 u96 96),Z7770,Z1501⟩,⟨Z2372,(R Z5728 u96 96),Z2372,Z2372⟩,⟨Z3319,Z6318,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),(R Z4576 u36 36),Z7161,(R u15 Z741 15)⟩,⟨Z1815,(R Z5146 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2623 113),(R Z5825 u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z6559,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z6754 u68 68),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z4799 u72 72) u87 87) u90 90),Z7350,(R u86 Z1112 86)⟩,⟨(R u40 Z2046 40),(R Z5512 u90 90),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u58 Z2978 58),Z6060,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,Z6902,(R u65 Z434 65)⟩,⟨Z1366,(R Z4896 u72 72),Z7650,Z1366⟩,⟨Z2275,(R Z5611 u36 36),Z2275,Z2275⟩,⟨(R (R Z3224 u110 110) u122 122),Z6191,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨Z618,(R Z4426 u96 96),Z7053,Z618⟩,⟨Z1553,Z5027,(R Z7837 u110 110),Z1553⟩,⟨(R Z2503 u110 110),(R Z5755 u36 36),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3380,Z6418,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z759 15),Z4616,Z7191,(R u15 Z759 15)⟩,⟨Z1896,Z5166,Z1896,Z1896⟩,⟨(R u84 Z2683 84),Z5858,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3649,Z6596,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3976 u72 72),(R Z6807 u68 68),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R Z4821 u72 72) u90 90),(R Z7440 u110 110),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5536 u90 90) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6088 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z486,Z4176,Z6934,Z486⟩,⟨Z1401,(R Z4918 u120 120),Z7697,Z1401⟩,⟨Z2301,(R Z5655 u96 96),Z2301,Z2301⟩,⟨(R u63 Z3247 63),Z6222,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4478,Z7097,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5053,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z5778 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6486,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4686,Z7229,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1925 40),Z5192,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2739 113),(R Z5955 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,Z6663,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z6675 u110 110),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,Z7238,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,(R (R Z5422 u87 87) u90 90),Z1930,Z1930⟩,⟨Z2755,(R Z5963 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3994 u72 72) u90 90),(R Z6815 u68 68),(R u65 Z226 65)⟩,⟨Z1248,(R (R Z4827 u72 72) u96 96),(R Z7457 u110 110),Z1248⟩,⟨(R u42 Z2140 42),(R (R Z5541 u90 90) u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),Z6096,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4314 u87 87) u90 90),(R Z6967 u110 110),(R (R Z509 u90 90) u106 106)⟩,⟨Z1413,(R (R Z4956 u36 36) u87 87),Z7707,Z1413⟩,⟨Z2338,(R Z5663 u36 36),Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z6234,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,Z4492,Z7108,Z691⟩,⟨Z1712,(R (R Z5099 u87 87) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R (R Z5783 u36 36) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z6496,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R Z6718 u68 68),(R u65 Z30 65)⟩,⟨(R Z969 u87 87),Z4730,Z7262,(R Z969 u87 87)⟩,⟨Z1957,(R (R Z5464 u36 36) u87 87),Z1957,Z1957⟩,⟨Z2806,(R Z6006 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),(R Z4036 u72 72),(R Z6837 u68 68),(R u86 Z281 86)⟩,⟨(R u58 Z1292 58),(R (R Z4858 u72 72) u96 96),Z7579,(R u58 Z1292 58)⟩,⟨Z2197,(R Z5560 u90 90),Z2197,Z2197⟩,⟨(R Z3119 u122 122),Z6135,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u90 90),Z6993,(R u79 Z555 79)⟩,⟨Z1473,(R Z4981 u36 36),Z7746,Z1473⟩,⟨Z2358,(R (R (R Z5714 u36 36) u96 96) u120 120),Z2358,Z2358⟩,⟨(R u63 Z3270 63),Z6282,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4546 u96 96),Z7132,(R Z722 u110 110)⟩,⟨(R Z1789 u36 36),(R Z5128 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2573 113),(R Z5808 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3563,Z6538,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R Z6738 u68 68),(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),(R (R Z4754 u72 72) u90 90),Z7320,(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),(R (R Z5500 u87 87) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),Z6035,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4090,Z6884,(R (R Z349 u72 72) u87 87)⟩,⟨(R u58 Z1308 58),(R Z4877 u72 72),Z7634,(R u58 Z1308 58)⟩,⟨(R u42 Z2245 42),(R Z5583 u90 90),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3162 127),Z6160,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z601,(R Z4408 u90 90),Z7040,Z601⟩,⟨Z1510,(R Z5013 u36 36),(R Z7791 u110 110),Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5739 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z6336 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R Z4586 u36 36),Z7170,(R u79 Z746 79)⟩,⟨Z1858,(R Z5153 u36 36),Z1858,Z1858⟩,⟨(R u113 Z2635 113),Z5831,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,Z6571,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3886,(R (R Z6760 u68 68) u110 110),(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4809 u72 72) u87 87),Z7368,(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2083,(R (R Z5521 u90 90) u96 96),Z2083,Z2083⟩,⟨(R u58 (R u42 Z2984 42) 58),Z6067,(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4136 u90 90),Z6908,(R u65 Z447 65)⟩,⟨Z1382,(R (R Z4901 u72 72) u120 120),(R Z7674 u110 110),Z1382⟩,⟨Z2286,Z5619,Z2286,Z2286⟩,⟨(R (R Z3229 u110 110) u122 122),Z6199,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4438,Z7059,(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5034,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z5760 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z6438,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),Z4636,Z7200,(R u15 Z764 15)⟩,⟨Z1905,Z5178,Z1905,Z1905⟩,⟨(R Z2694 u120 120),Z5864,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3668,(R Z6615 u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,Z6682,(R u1 Z18 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4706,Z7243,(R (R Z886 u20 20) u22 22)⟩,⟨Z1934,(R (R Z5430 u87 87) u90 90),Z1934,Z1934⟩,⟨(R Z2775 u22 22),(R Z5970 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4008 u72 72) u96 96),(R Z6820 u68 68),(R u65 Z237 65)⟩,⟨Z1261,(R Z4837 u72 72),Z7466,Z1261⟩,⟨(R u58 (R u42 Z2146 42) 58),(R (R Z5546 u36 36) u90 90),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u58 Z3085 58),Z6106,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4332 u36 36) u87 87),Z6974,(R u15 Z518 15)⟩,⟨(R u84 Z1440 84),(R Z4965 u87 87),Z7718,(R u84 Z1440 84)⟩,⟨(R Z2344 u110 110),Z5674,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3256 127),Z6250,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4502 u120 120),Z7113,Z695⟩,⟨Z1751,(R Z5103 u90 90),Z1751,Z1751⟩,⟨(R u58 (R u49 Z2543 49) 58),(R (R Z5787 u36 36) u120 120),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3517,Z6514,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3795,(R Z6722 u68 68),Z35⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4738 u72 72),Z7270,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5472 u36 36) u87 87),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u127 Z2846 127),(R (R Z6014 u68 68) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,(R Z4046 u72 72),(R Z6846 u68 68),Z291⟩,⟨Z1296,(R (R Z4863 u36 36) u72 72),Z7585,Z1296⟩,⟨Z2214,(R Z5565 u90 90),Z2214,Z2214⟩,⟨(R Z3123 u122 122),Z6140,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z565,(R (R Z4379 u90 90) u96 96),Z6999,Z565⟩,⟨Z1490,Z4989,Z7757,Z1490⟩,⟨Z2362,(R Z5719 u96 96),Z2362,Z2362⟩,⟨(R u63 Z3274 63),Z6302,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4553 u36 36),Z7139,(R u15 Z730 15)⟩,⟨Z1799,Z5136,Z1799,Z1799⟩,⟨Z2594,Z5812,Z2594,Z2594⟩,⟨Z3589,Z6547,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3861,(R Z6745 u68 68),(R Z87 u68 68)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4759 u72 72),Z7332,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2033 40),(R Z5505 u87 87),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2956 113),Z6043,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4106,Z6890,(R Z374 u24 24)⟩,⟨Z1349,(R Z4881 u72 72),Z7640,Z1349⟩,⟨Z2252,(R (R Z5598 u36 36) u96 96),Z2252,Z2252⟩,⟨(R u127 Z3166 127),Z6170,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z610,(R (R Z4412 u90 90) u120 120),Z7044,Z610⟩,⟨Z1519,(R (R Z5018 u36 36) u120 120),Z7805,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5747 u96 96) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3353,Z6343,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),Z4602,Z7179,(R u79 Z750 79)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5157,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2668 u36 36),(R Z5835 u120 120),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z6583,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z6776 u68 68),(R Z163 u36 36)⟩,⟨(R u86 Z1121 86),(R (R Z4813 u72 72) u90 90),Z7412,(R u86 Z1121 86)⟩,⟨Z2121,(R Z5528 u90 90),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6072,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4154,(R Z6913 u110 110),Z455⟩,⟨Z1392,Z4909,(R Z7683 u110 110),Z1392⟩,⟨(R Z2290 u106 106),Z5630,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3237 63),Z6210,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4458 u120 120),Z7071,(R u79 Z646 79)⟩,⟨Z1629,(R Z5044 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2526 113),(R (R Z5765 u36 36) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z6450,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z4646,Z7218,(R u15 Z768 15)⟩,⟨Z1917,(R Z5184 u120 120),Z1917,Z1917⟩,⟨(R u49 Z2718 49),Z5868,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3692,Z6622,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z6692 u110 110),(R u65 Z22 65)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4714,Z7249,(R u86 (R u84 Z902 84) 86)⟩,⟨(R u40 Z1938 40),(R (R Z5451 u87 87) u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2779 u22 22),(R Z5990 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z247,(R Z4016 u72 72),(R (R Z6825 u68 68) u110 110),Z247⟩,⟨(R Z1282 u90 90),(R Z4847 u72 72),(R Z7483 u110 110),(R Z1282 u90 90)⟩,⟨(R u42 Z2151 42),(R (R Z5550 u36 36) u90 90),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3096,Z6118,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z530 15),(R Z4350 u87 87),Z6980,(R u15 Z530 15)⟩,⟨Z1454,(R Z4970 u90 90),(R Z7723 u110 110),Z1454⟩,⟨Z2350,Z5694,Z2350,Z2350⟩,⟨(R u127 Z3260 127),Z6258,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R (R Z4514 u36 36) u96 96),Z7118,Z703⟩,⟨(R Z1760 u106 106),(R Z5107 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2547 49),Z5794,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R Z6520 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R Z6728 u68 68),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4743 u72 72),Z7281,(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5484 u87 87),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2870,(R Z6019 u68 68),Z2870,Z2870⟩⟩,⟨⟨Z300,Z4072,(R Z6854 u68 68),Z300⟩,⟨Z1300,(R (R Z4867 u36 36) u72 72),Z7594,Z1300⟩,⟨Z2235,(R Z5575 u90 90),Z2235,Z2235⟩,⟨(R u63 Z3137 63),Z6150,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z585,(R Z4388 u90 90),Z7024,Z585⟩,⟨Z1497,(R Z5003 u96 96),(R Z7763 u110 110),Z1497⟩,⟨(R u42 Z2366 42),(R Z5724 u96 96),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6311,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4568 u36 36),Z7158,(R u15 Z735 15)⟩,⟨Z1812,(R Z5140 u96 96),Z1812,Z1812⟩,⟨(R u49 Z2610 49),Z5816,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R Z6555 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z6751 u68 68),(R u1 Z92 1)⟩,⟨(R u86 Z1108 86),(R (R Z4765 u72 72) u120 120),Z7344,(R u86 Z1108 86)⟩,⟨(R u40 Z2040 40),(R Z5509 u90 90),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u58 (R u42 Z2971 42) 58),Z6052,(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4111 u120 120),Z6898,(R u1 Z420 1)⟩,⟨Z1357,(R Z4892 u72 72),Z7647,Z1357⟩,⟨Z2261,(R (R Z5605 u96 96) u120 120),Z2261,Z2261⟩,⟨(R u58 Z3196 58),Z6182,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4420 u90 90),(R Z7049 u110 110),(R Z615 u68 68)⟩,⟨Z1536,Z5023,Z7815,Z1536⟩,⟨Z2499,(R (R Z5751 u96 96) u120 120),Z2499,Z2499⟩,⟨Z3373,Z6410,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R Z4610 u120 120),Z7186,(R u79 Z754 79)⟩,⟨Z1892,(R Z5162 u120 120),Z1892,Z1892⟩,⟨(R (R Z2673 u20 20) u36 36),Z5855,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3642,Z6590,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z3963 u120 120),(R Z6790 u68 68),(R (R Z167 u20 20) u36 36)⟩,⟨Z1142,(R (R Z4817 u72 72) u90 90),Z7429,Z1142⟩,⟨(R Z2130 u106 106),(R (R (R Z5532 u36 36) u90 90) u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),Z6083,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4170,Z6921,(R u42 Z475 42)⟩,⟨Z1397,Z4913,(R Z7693 u110 110),Z1397⟩,⟨(R Z2294 u106 106),Z5652,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3241 63),(R Z6218 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4468,Z7080,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z5775 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z6460,Z3465,Z3465⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z4680,Z7225,(R (R Z810 u72 72) u96 96)⟩,⟨Z1922,Z5189,Z1922,Z1922⟩,⟨(R u113 Z2732 113),Z5915,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3710,Z6656,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,Z6702,(R u65 Z26 65)⟩,⟨Z935,(R Z4722 u120 120),Z7254,Z935⟩,⟨Z1942,(R (R Z5460 u87 87) u96 96),Z1942,Z1942⟩,⟨(R u86 Z2797 86),(R Z5995 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4028 u72 72),(R Z6833 u68 68),(R Z270 u22 22)⟩,⟨Z1287,(R (R Z4851 u72 72) u96 96),(R Z7574 u110 110),Z1287⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z5555 u90 90),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨Z3115,Z6130,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z544 79),(R Z4366 u87 87),Z6987,(R u79 Z544 79)⟩,⟨Z1467,(R (R Z4976 u90 90) u120 120),Z7730,Z1467⟩,⟨(R u42 Z2354 42),(R Z5706 u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3266 63),Z6274,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R Z4534 u96 96),(R Z7124 u110 110),Z718⟩,⟨Z1765,(R Z5113 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R Z5804 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,Z6527,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R Z6733 u68 68),(R u1 Z43 1)⟩,⟨Z1037,(R (R Z4748 u72 72) u120 120),(R Z7287 u110 110),Z1037⟩,⟨Z2016,(R Z5495 u87 87),Z2016,Z2016⟩,⟨Z2912,Z6030,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),(R Z4082 u36 36),(R (R Z6870 u68 68) u110 110),(R u15 Z317 15)⟩,⟨(R u58 Z1304 58),(R Z4872 u72 72),(R Z7608 u110 110),(R u58 Z1304 58)⟩,⟨Z2240,(R Z5579 u90 90),Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z6155 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z589,(R Z4404 u90 90),(R Z7032 u110 110),Z589⟩,⟨Z1503,(R (R Z5009 u96 96) u120 120),(R Z7772 u110 110),Z1503⟩,⟨Z2401,(R (R Z5729 u96 96) u120 120),Z2401,Z2401⟩,⟨Z3320,Z6328,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4578 u36 36) u120 120),(R Z7163 u110 110),(R u79 Z742 79)⟩,⟨Z1817,(R Z5147 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z5826,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z6562,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R Z6755 u68 68),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4801 u72 72) u87 87),Z7351,(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u40 Z2050 40),(R Z5517 u90 90),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u58 (R u42 Z2979 42) 58),Z6062,(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4118,Z6904,(R u65 Z437 65)⟩,⟨Z1369,(R Z4897 u72 72),Z7655,Z1369⟩,⟨Z2276,(R Z5613 u36 36),Z2276,Z2276⟩,⟨(R Z3225 u122 122),Z6194,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4428 u96 96),Z7055,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5030,(R Z7838 u110 110),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5756 u36 36),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3393,Z6426,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),Z4618,Z7192,(R u15 Z760 15)⟩,⟨Z1897,Z5167,Z1897,Z1897⟩,⟨Z2687,Z5859,Z2687,Z2687⟩,⟨Z3651,Z6607,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3978 u72 72),(R Z6808 u68 68),(R u1 Z211 1)⟩,⟨Z1155,(R (R Z4822 u72 72) u90 90),Z7441,Z1155⟩,⟨Z2135,(R (R Z5537 u90 90) u96 96),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6090,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z496,(R Z4178 u120 120),Z6959,Z496⟩,⟨Z1404,Z4919,Z7699,Z1404⟩,⟨Z2316,(R Z5659 u96 96),Z2316,Z2316⟩,⟨(R u127 Z3248 127),Z6223,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4480,Z7098,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5054 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z5779 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z6487,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4688,Z7233,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1926 40),(R (R Z5418 u87 87) u90 90),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2743 113),(R Z5958 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,Z6664,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
