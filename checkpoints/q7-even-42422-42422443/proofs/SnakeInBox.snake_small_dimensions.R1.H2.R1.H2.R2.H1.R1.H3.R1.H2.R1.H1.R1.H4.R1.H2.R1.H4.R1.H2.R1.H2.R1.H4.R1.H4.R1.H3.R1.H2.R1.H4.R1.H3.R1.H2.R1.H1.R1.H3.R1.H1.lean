import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 12953444497) (lf 138551351017536) (lf 12953444497) (lf 12953444497)) (node (lf 16443285653) (lf 9298276015816687157320) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 1044909887320686600) (lf 7986667575) (lf 7986667575))) (node (node (lf 109960827576454) (lf 13422362659) (lf 109960827576454) (lf 109960827576454)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788972978204) (lf 778252) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599029) (lf 111060607123476) (lf 16980599029) (lf 16980599029))) (node (node (lf 29139004465157) (lf 1008923977362178134) (lf 29139004465157) (lf 29139004465157)) (node (lf 1630403) (lf 927851479636181032) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 15571083368) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 108864805060676) (lf 3260681) (lf 3260681))) (node (node (lf 1826977) (lf 109961632350236) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 8855364995867386429492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 7248478271) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 8117450199120411656248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 117661569302606) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 1135030259721961548) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 13288128524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887797112474236461066) (lf 16644333688) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11585104751532957909034) (lf 1134992876326453276) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778319) (lf 12819005460) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 7453367392674450538516) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 113259361976336) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 1135024762163740712) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 105015708942378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227925) (lf 120959835799626) (lf 3227925) (lf 3227925))) (node (node (lf 10805813393) (lf 14630469672) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 8265042170506912530496) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 81372987424776) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391821) (lf 9003002001051137835064) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 131952334995523) (lf 10000343173) (lf 10000343173)) (node (lf 12416622771) (lf 138554572243056) (lf 12416622771) (lf 12416622771)) (node (lf 104575551798932480008470554) (lf 8855446081551400173658) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 101160975794188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222791) (lf 131952334995496) (lf 11745222791) (lf 11745222791)) (node (lf 1581213) (lf 9298275991627431346204) (lf 1581213) (lf 1581213)) (node (lf 876647) (lf 1044916484390510612) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 120957419880486) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 7600923328666862616592) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388489) (lf 1004418178778546244) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457321) (lf 15570141288) (lf 3457321) (lf 3457321))) (node (node (lf 56628003266567) (lf 100067638165556) (lf 56628003266567) (lf 56628003266567)) (node (lf 16175079631) (lf 8265123235300205346880) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 801715503818424328) (lf 16577880275) (lf 16577880275)) (node (lf 3277145) (lf 909835983628353606) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 6715425576528734748700) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 828737102455177224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1044946171204288524) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 105564055633984) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 1135006070465789992) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 13288333382) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 111062620389426) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832378013) (lf 8265069165716397735952) (lf 14832378013) (lf 14832378013)) (node (lf 15638012103) (lf 8043645206227906461748) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 111057050468426) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359031) (lf 8117459203021131530290) (lf 3359031) (lf 3359031))) (node (node (lf 1333122668064743462) (lf 131953610063926) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12470512453668770955282) (lf 1135017065582264392) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 7305793433487435923464) (lf 139104933028083) (lf 139104933028083)) (node (lf 3514795) (lf 127550597431384) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 1974417) (lf 119860189937736) (lf 1974417) (lf 1974417)) (node (lf 134154513055892) (lf 1135020364117164108) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712130743) (lf 1044909887589253128) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812045835) (lf 1335372) (lf 1812045835) (lf 1812045835)) (node (lf 66524816023593) (lf 7896107269240841109532) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 105015708942348) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 127553281785876) (lf 16980549853) (lf 16980549853))) (node (node (lf 10182836931262867980292) (lf 1117015863829921888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11953940561512800755778) (lf 1117002666804314152) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 16376127604) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 120959433146436) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 123155772080156) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 837769591349788726) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 120953527591004) (lf 16040943823) (lf 16040943823)) (node (lf 3260741) (lf 8117459206319666413624) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 138552290541646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 8043744299713359953998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 14764703756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973579) (lf 819744752848519196) (lf 1140973579) (lf 1140973579)) (node (lf 16845856947) (lf 8855364982673246896156) (lf 16845856947) (lf 16845856947)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 8117477200926966628372) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 131951059927056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 1117015860944044072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1004410480989077554) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 14093582418) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 16912449576) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 927847081589702720) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 97865662087176) (lf 1974505) (lf 1974505)) (node (lf 3490127) (lf 891820484265033796) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 734172510832263184) (lf 1105927) (lf 1105927)) (node (lf 134702322573461) (lf 864776894657396764) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139091) (lf 9298240000213807661152) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933496) (lf 1098979471933243404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9346855575561) (lf 864790095440904244) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072757) (lf 900815587817930792) (lf 2072757) (lf 2072757)) (node (lf 106994141370981130044981282) (lf 14966636582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 11945787434) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069837) (lf 9298023783451228373008) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 1044942872669577284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260715) (lf 990883183660974118) (lf 3260715) (lf 3260715))) (node (node (lf 100617059360903) (lf 113261777895476) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079569) (lf 8855446067257749012544) (lf 16175079569) (lf 16175079569)) (node (lf 16309182643) (lf 801715506368626696) (lf 16309182643) (lf 16309182643)) (node (lf 3473755) (lf 8560280150977884684358) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 8043591149838238384156) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 909801897895477256) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 127550328864780) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 5570453523) (lf 5570453523)) (node (lf 1441222253865320480) (lf 864793387331960872) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876069) (lf 14966931530) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 127555295051826) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 8265105194513416765456) (lf 270351) (lf 270351)) (node (lf 13490495625) (lf 7600959377255090946100) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 111057922941002) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 8117477217419641045042) (lf 3391803) (lf 3391803))) (node (node (lf 10994736881380117200906) (lf 12482871354) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 8855365006862502707272) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028069) (lf 8560172030501967134728) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228003) (lf 1099005860212736104) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 286739) (lf 3195253) (lf 286739) (lf 286739)) (node (lf 32439150206995) (lf 138551887888456) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426915254343) (lf 1117010363385823308) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 882786895388639244) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (node (lf 105565532897460) (lf 9150485866255372320796) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 122609103093772) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 7453286327881157722132) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 9664004112) (lf 10537312389) (lf 10537312389)) (node (lf 11953940561512599404548) (lf 119852807847976) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 111063962566726) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 12080021544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 1008906378532192310) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040714415) (lf 828737101985054728) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 909828287046959160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 136353804124246) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882121) (lf 9298140911126400680014) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 828753594659684364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723147) (lf 981874339434151964) (lf 5301723147) (lf 5301723147)) (node (lf 1581243) (lf 8855401011470265925660) (lf 1581243) (lf 1581243)) (node (lf 12987084341976450695200) (lf 882786897200971796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 11140415526) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 702640711807500304) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 7379508373079091216430) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 105015709204536) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 134154512400466) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 109962840309806) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 1080969471202000960) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 111059801817096) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 945863681135755332) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4764852231) (lf 837759150552727568) (lf 4764852231) (lf 4764852231)) (node (lf 16443154581) (lf 963856087935942684) (lf 16443154581) (lf 16443154581)) (node (lf 138003542139035) (lf 122609640030271) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615731) (lf 1044942872669356044) (lf 8389615731) (lf 8389615731))) (node (node (lf 1224996691971784712) (lf 1008906383028650038) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 532543) (lf 1135002771930857512) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 12819251250) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 13556596778) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 8265042144118633463824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 8265069182209072152622) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 909835982755938374) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3506479) (lf 7453367402570055188518) (lf 3506479) (lf 3506479))) (node (node (lf 1035923583015338118) (lf 131953475846196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429406352) (lf 9298239982621621616704) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415221) (lf 7231952413996934955016) (lf 68727329415221) (lf 68727329415221)) (node (lf 3244381) (lf 990902974870650954) (lf 3244381) (lf 3244381)))) (node (node (node (lf 40134926016521) (lf 12215148598) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 122604674023432) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 127550597431308) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161191059) (lf 1008916278633300040) (lf 14161191059) (lf 14161191059)) (node (lf 1581217) (lf 900825483422728232) (lf 1581217) (lf 1581217)) (node (lf 7852630117) (lf 1564760) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 8855446040869469945872) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 9298059832039456702516) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845590604) (lf 990907373118521426) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522875) (lf 9002956961756329164850) (lf 3522875) (lf 3522875))) (node (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482323) (lf 8265105225299742343240) (lf 16443482323) (lf 16443482323)) (node (lf 16980549861) (lf 8117459179931387346952) (lf 16980549861) (lf 16980549861)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 63225610002451) (lf 15033172044) (lf 63225610002451) (lf 63225610002451)) (node (lf 103367511432038939215052822) (lf 1117012562409111628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 344076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559941) (lf 15033720928) (lf 15944059559941) (lf 15944059559941)) (node (lf 136352328261814) (lf 981870486714155036) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 122610311200780) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 8560090972305744085012) (lf 1007711) (lf 1007711))) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 138546787221544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 122606687289382) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 13288439878) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 13422362664) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 8265123232001670463546) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 74772696367112) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 1044936275599753272) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869908) (lf 131956428636256) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1549304248486510664) (lf 8855419057754612645974) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905775456441) (lf 882806686598234124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956875) (lf 105557613084712) (lf 9731956875) (lf 9731956875)) (node (lf 1532061) (lf 8855446047466539712540) (lf 1532061) (lf 1532061)) (node (lf 1153045214564941984) (lf 909808494965243924) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958111) (lf 108862791794726) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 900799095143464976) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 7379562416274619760686) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 891820484734795844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 16375513176) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 8855365002464456196160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 9127690248) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 1044942872938086468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 981874338628845584) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407757334) (lf 1116978477548240924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 1004384089891045384) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 1044943972181000204) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 1135007172595253302) (lf 1319057) (lf 1319057)) (node (lf 1581247) (lf 98961147199528) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 13154902084) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 16375513130) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 981863889644388368) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 1044943972181205062) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 990893079265738794) (lf 3309875) (lf 3309875))) (node (node (lf 57728185999399) (lf 109963377180726) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 981894675969966152) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681396) (lf 828737104132898824) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3408225) (lf 1044950569519480914) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 12885426211) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772813353) (lf 7600923335263932383260) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718491165) (lf 74774039224328) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227619436) (lf 97866467393556) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 981897979403911246) (lf 14161240211) (lf 14161240211)) (node (lf 581699) (lf 1080969471201902632) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 14764728412) (lf 15638241477) (lf 15638241477)) (node (lf 3408135) (lf 120958627840056) (lf 3408135) (lf 3408135))) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 1008905279020564532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 122609640243282) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 9003001997752602951730) (lf 3440961) (lf 3440961))) (node (node (lf 1071961176664227982) (lf 119859653066816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443400341) (lf 8855446071655795523656) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 8560199052099731406856) (lf 2023543) (lf 2023543)) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 16174669969) (lf 13422395464) (lf 16174669969) (lf 16174669969)) (node (lf 134155184259268) (lf 963883575726948428) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130803) (lf 74774039166984) (lf 16712130803) (lf 16712130803))) (node (node (lf 109960827576452) (lf 13423108168) (lf 109960827576452) (lf 109960827576452)) (node (lf 35737953542185) (lf 9298023790048298139676) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 1826828) (lf 15101305051) (lf 15101305051)) (node (lf 16980599005) (lf 115458653700116) (lf 16980599005) (lf 16980599005))) (node (node (lf 1243008891726479364) (lf 1080983768276009050) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1663171) (lf 981894675969933352) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1564780) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 111063828348996) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 10469605404) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 8855446060660679245876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 7248535640) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 1117024657037197388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528305946681) (lf 13556596748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887797112474035109892) (lf 16644595832) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11585104751532957909018) (lf 7896134290838605381660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 9932890132) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 117657408552976) (lf 12282159239) (lf 12282159239)) (node (lf 56630151012359) (lf 1008926169741606952) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129454243881) (lf 14965997610) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 127556905664586) (lf 3277077) (lf 3277077))) (node (node (lf 12953329821) (lf 15033172008) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601153036) (lf 8855337980866691924032) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200706664) (lf 6789068426640514777096) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 1044936275868319800) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221568645) (lf 138549404860483) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025331) (lf 138555109113976) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 990893079265738764) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 138549404860456) (lf 13892968591) (lf 13892968591)) (node (lf 2072769) (lf 810743593928343592) (lf 2072769) (lf 2072769)) (node (lf 942183) (lf 81371108990996) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 127554489745446) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 8043645186436697161744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 107758515585092) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162411) (lf 134155988795496) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 105565196386356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101190289) (lf 8855419045659984740416) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 7305712368694143107080) (lf 16577880243) (lf 16577880243)) (node (lf 3293529) (lf 990900775847395398) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11208417415) (lf 1335336) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 860288693024784392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 115454627168268) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570224147) (lf 927847087293972544) (lf 5570224147) (lf 5570224147)) (node (lf 1441187619047669792) (lf 900819985864507432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990851) (lf 14966898758) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 115460666966066) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14832345237) (lf 8855364976076177129488) (lf 14832345237) (lf 14832345237)) (node (lf 13490512009) (lf 8855301945472603127860) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 122609103208522) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408183) (lf 8560181060790966075442) (lf 3408183) (lf 3408183))) (node (node (lf 10920940896786378440712) (lf 136351656640566) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698602707) (lf 7896134315027861192776) (lf 14698602707) (lf 14698602707)) (node (lf 16712114419) (lf 7453367386077380771848) (lf 16712114419) (lf 16712114419)) (node (lf 3539297) (lf 134148204101720) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 90119) (lf 3506545) (lf 90119) (lf 90119)) (node (lf 131954281660560) (lf 123158724870216) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184144532) (lf 981902372551442508) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885787659) (lf 622659) (lf 2885787659) (lf 2885787659)) (node (lf 136901614297269) (lf 8043681221830785957916) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 122608700391436) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 9932996628) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243022086335799300) (lf 1117024659922944112) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 11953832472922519257092) (lf 1135017065582231592) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 127556503011396) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 136349911810076) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 864791189114060854) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 127550597431391) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 8560181064089500958776) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 8929061900174174208146) (lf 119861129461846) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 15570108428) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1140973575) (lf 864780749122306076) (lf 1140973575) (lf 1140973575)) (node (lf 16845856923) (lf 9298086840443081441308) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 860288693830090772) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 909808495837659156) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 136349106503696) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 1135030259721961512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 1004418177570586674) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 120960372670546) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 98967723868206) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12322920488879339913230) (lf 963875879145537600) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 101164197019656) (lf 2105585) (lf 2105585)) (node (lf 3539279) (lf 8560181070686570725444) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 89619861667856) (lf 1543577607) (lf 1543577607)) (node (lf 12416622741) (lf 900805692213231644) (lf 12416622741) (lf 12416622741)) (node (lf 121510733439131) (lf 9298276029010826690656) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186360) (lf 891820483057057804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143082815497) (lf 864791194952532022) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980025501) (lf 95662612267048) (lf 16980025501) (lf 16980025501)) (node (lf 1892581) (lf 1564714) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 12348489770) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 7600959357463881646096) (lf 18143888187405) (lf 18143888187405)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 107759388057668) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309867) (lf 7231952430489609371686) (lf 3309867) (lf 3309867))) (node (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429406408) (lf 9150593972437638709312) (lf 131956429406408) (lf 131956429406408)) (node (lf 9224480056519836713138) (lf 8117369107938839773192) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 1044943972449714246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541129293831) (lf 13087653934) (lf 22541129293831) (lf 22541129293831)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 945860934235734024) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 7248478220) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 1116998271643877440) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 900822184887795752) (lf 1581241) (lf 1581241)) (node (lf 7315726437) (lf 14094426194) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 11946262578) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 8855401004873196158992) (lf 778273) (lf 778273)) (node (lf 15638012041) (lf 8043681235024925491252) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408036) (lf 122609103372362) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 8560199075189475590194) (lf 3440955) (lf 3440955))) (node (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9150512912042392404040) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 882780301003620360) (lf 16980582645) (lf 16980582645)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 63225475784723) (lf 13825065036) (lf 63225475784723) (lf 63225475784723)) (node (lf 48934106488855) (lf 1135024762163740748) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 909808493555515404) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 14362632278) (lf 13624369291) (lf 13624369291)) (node (lf 1116998273120780468) (lf 9298059818845317169180) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103322218653) (lf 115461539381260) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 7748434233061047418900) (lf 1056863) (lf 1056863))) (node (node (lf 12147990677) (lf 95667175669776) (lf 12147990677) (lf 12147990677)) (node (lf 15369576645) (lf 123151745384488) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 13288276038) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 12214255656) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 1116992771199696950) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 882780298318807048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 8117513249515194957880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 64325255864371) (lf 138552827412566) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769417) (lf 8855446074954330406990) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955257345633878072) (lf 1044926379994693644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3154239495) (lf 1080953531236483100) (lf 3154239495) (lf 3154239495)) (node (lf 12953542813) (lf 9298122869240100470812) (lf 12953542813) (lf 12953542813)) (node (lf 12987084341976450662432) (lf 1004410478975811604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 97867675353126) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 783705503087001616) (lf 10537361555) (lf 10537361555)) (node (lf 127008023060679) (lf 810743595539005486) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 1044940129259290680) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 14764703832) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 11677564974) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 1116998268757835840) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 9127526408) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 1044942872669519940) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 1098979476296319124) (lf 981870486713860124) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 14965997631) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 909835981346619404) (lf 8389615723) (lf 8389615723))) (node (node (lf 1224996691971768328) (lf 1080963977066709046) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516155) (lf 819754091852234792) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 14966734898) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 14093533226) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 9150485859658302554128) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 57730333745221) (lf 9150512897748741242926) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 945864779774967878) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 7748515307749944885286) (lf 3522863) (lf 3522863))) (node (node (lf 1035927981061849222) (lf 136351522422836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429357200) (lf 9298276011418640646208) (lf 131956429357200) (lf 131956429357200)) (node (lf 68727597867109) (lf 7305739390291907379208) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277149) (lf 1098989367538155594) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9740061023700435124228) (lf 13087719478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653868811560468630) (lf 7084387479601361141788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 990866691188293640) (lf 68725987057741) (lf 68725987057741)) (node (lf 70926889558125) (lf 1099005860212703244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 1080973872671359048) (lf 12013723795) (lf 12013723795)) (node (lf 2105537) (lf 105558217064488) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 778328) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 111063023042616) (lf 3318163) (lf 3318163))) (node (node (lf 516111) (lf 9150593946049359642640) (lf 516111) (lf 516111)) (node (lf 58829979639883) (lf 927840484519936052) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358860) (lf 1004423677276291154) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3350935) (lf 990889780731117618) (lf 3350935) (lf 3350935))) (node (node (lf 11745419407) (lf 12885524544) (lf 11745419407) (lf 11745419407)) (node (lf 14832787605) (lf 8265123239698251857992) (lf 14832787605) (lf 14832787605)) (node (lf 16980549813) (lf 8560181037701221892104) (lf 16980549813) (lf 16980549813)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 63225878437907) (lf 16107044940) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 1135026961187029068) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 11945787404) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (node (lf 136352328261812) (lf 1008892084881031196) (lf 136352328261812) (lf 136352328261812)) (node (lf 794719) (lf 14966161420) (lf 794719) (lf 794719)) (node (lf 974959) (lf 9002812830075578630164) (lf 974959) (lf 974959))) (node (node (lf 5838659591) (lf 105562780467216) (lf 5838659591) (lf 5838659591)) (node (lf 1630279) (lf 1008919572671741992) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 134153707094086) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 622632) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 8855419042361449857082) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 990866690986311688) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 101162318233656) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 1387172460663054386) (lf 136354475212896) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1549304248956297288) (lf 9298140915524447191126) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 141303956283625) (lf 891813885987192844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956871) (lf 10939367464) (lf 9731956871) (lf 9731956871)) (node (lf 2072763) (lf 9150593952646429409308) (lf 2072763) (lf 2072763)) (node (lf 843877) (lf 945837291984273428) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 111061815083046) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 927820693310341136) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 864786791067549742) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404873) (lf 1004411581708681284) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 127558113624156) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 131953073193006) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101190345) (lf 9150512907644345892928) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 134149546344456) (lf 16846332147) (lf 16846332147)) (node (lf 3178841) (lf 9003056050843736145988) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208302727) (lf 1080953530431176720) (lf 11208302727) (lf 11208302727)) (node (lf 101717107957927) (lf 1134992876326158364) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 12818907144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 108858899480588) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 927840484519739432) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 13154115652) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 101167015591986) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345243) (lf 1008885487811264528) (lf 14832345243) (lf 14832345243)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 108858899685446) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 7748515314347014651954) (lf 3375413) (lf 3375413))) (node (node (lf 57727112241161) (lf 12214435894) (lf 57727112241161) (lf 57727112241161)) (node (lf 12470512453668972421186) (lf 1008916274136842312) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724918087124272316468) (lf 8117396129536604045320) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3440993) (lf 1044956066809086040) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524279136309) (lf 8043645193033766928412) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861196) (lf 105013292728332) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 14020102025499227619420) (lf 101165002326036) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 1008919577168183374) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 1116998268757737512) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 14967079004) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 127555697705016) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 98966515908636) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 1080962874132234292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 120952655151192) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 7305793459875714990136) (lf 3473729) (lf 3473729))) (node (node (lf 1581231) (lf 123158187999296) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 9150593976835685220424) (lf 16443482309) (lf 16443482309)) (node (lf 8121147507) (lf 909801898767892488) (lf 8121147507) (lf 8121147507)) (lf 3260781))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 1581201) (lf 113263120072776) (lf 1581201) (lf 1581201)) (node (lf 120960373522580) (lf 981897974504865868) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130791) (lf 8560280116893024223240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 13423370312) (lf 1138699) (lf 1138699)) (node (lf 66524816023605) (lf 900805692481929244) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 122606686879756) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050869) (lf 9932832788) (lf 17249050869) (lf 17249050869))) (node (node (lf 1243022086335799314) (lf 1080987066810892384) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1728707) (lf 1008916274136809512) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 884831) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 115461874925636) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 117658213859356) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 9298167918430513791028) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 14966161496) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 882806689282687032) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 6863008549520194945170) (lf 123159127523406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 1135039055815114828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621024345) (lf 14093533196) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9887797112474236461060) (lf 16912769148) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11585104751532957843482) (lf 8043708243428550230044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827035) (lf 14966489108) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 882786898073387028) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 119856431841296) (lf 14429642887) (lf 14429642887)) (node (lf 56630687883271) (lf 1135026961187029032) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642341) (lf 120952655151146) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 13556875338) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 16107044904) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 9150485886046581620800) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 91268592222216) (lf 16175194345) (lf 16175194345)) (node (lf 3408207) (lf 1098979471933669432) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 10939924496) (lf 13221666949) (lf 13221666949)) (node (lf 12148170901) (lf 783712100156768284) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357895706) (lf 9298167939321234718810) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 1044936275599491084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600842263877932630150) (lf 819754099167117364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980123805) (lf 837765192095219752) (lf 16980123805) (lf 16980123805)) (node (lf 942187) (lf 122605479493652) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 11140956198) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 8855301925681393827856) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 900815588086579246) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 122608700555332) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195179) (lf 16375513196) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120682653817520134) (lf 109963242962996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079625) (lf 9150566950839874437184) (lf 16175079625) (lf 16175079625)) (node (lf 16846315731) (lf 7453286321284087955464) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 1044943972181147718) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 1597480) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 810733699934355484) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1004410478170505224) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 115455969345548) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 981890282822516800) (lf 3422773267) (lf 3422773267)) (node (lf 1441222253865320504) (lf 100060658843688) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1990819) (lf 13557555274) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 11946098738) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 9298086833846011674640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 990902975072010314) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 9002902918560800620594) (lf 3424567) (lf 3424567))) (node (node (lf 32438747488267) (lf 138550679928886) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309215443) (lf 8043708267617806041160) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 882780299661443080) (lf 16980549875) (lf 16980549875)) (node (lf 3162467) (lf 1044956067077619804) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1008923970718318668) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1098953083654602760) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033271307) (lf 1597516) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184567) (lf 8265042150715703230492) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 108864469516300) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 134150351650836) (lf 1056891) (lf 1056891))) (node (node (lf 10537312403) (lf 1135039058432458864) (lf 10537312403) (lf 10537312403)) (node (lf 97926681079912863791333380) (lf 113254932774952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 16376389748) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 13154222148) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 138548935098396) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9126903816) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 891813888537444408) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 8929061901273685835922) (lf 123159664394326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 8265123242996786741326) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 884748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154255887) (lf 900809546141335580) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695256) (lf 828743701672427540) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056431) (lf 990873289130475540) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 138548129792016) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 1135039055815114792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 891817741928415288) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 127557442535506) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 100067235512366) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 981890277923455040) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 107761266884616) (lf 1990771) (lf 1990771)) (node (lf 3162451) (lf 891820485607211076) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617319431) (lf 810737552788455440) (lf 2617319431) (lf 2617319431)) (node (lf 16443187381) (lf 85767007567900) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139083) (lf 9298276037806919712880) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410180968632) (lf 945863679390810124) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1224988445433233416) (lf 900819991971561526) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072733) (lf 927837185984806952) (lf 2072733) (lf 2072733)) (node (lf 1925349) (lf 778282) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 13153894442) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 7896107262643771342864) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745223) (lf 9298059828740921819182) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 122608700719172) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326251) (lf 828753596807315494) (lf 3326251) (lf 3326251))) (node (node (lf 819750800901554310) (lf 119858847760436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123159128375440) (lf 9298167925027583557696) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007157) (lf 8560090965708674318344) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 9003056051943247773766) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541129293829) (lf 12080930868) (lf 22541129293829) (lf 22541129293829)) (node (lf 9076653869361651925158) (lf 8855247889082935050268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 945830694914506760) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 134148203937804) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1135012670153392192) (lf 10403094675) (lf 10403094675)) (node (lf 12953526433) (lf 102259682132008) (lf 12953526433) (lf 12953526433)) (node (lf 7852597349) (lf 14093639762) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 134152364916786) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 9298122862643030704144) (lf 221207) (lf 221207)) (node (lf 1044945627757707400) (lf 8265042163909842763828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144652) (lf 115455096979538) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3473723) (lf 9002920932959310135346) (lf 3473723) (lf 3473723))) (node (node (lf 61026049810471) (lf 123157785346106) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 9298086864632337252424) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114405) (lf 7748524298456525225992) (lf 16712114405) (lf 16712114405)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 32439284424723) (lf 14362001484) (lf 32439284424723) (lf 32439284424723)) (node (lf 47834326425623) (lf 1008926169741606988) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 81371108376588) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 111061010333835) (lf 14362894422) (lf 111061010333835) (lf 111061010333835)) (node (lf 1116998273120780468) (lf 927827290380402716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 122609640030220) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 801722103438393364) (lf 1007735) (lf 1007735))) (node (node (lf 12147925125) (lf 98965710602256) (lf 12147925125) (lf 12147925125)) (node (lf 13490495621) (lf 131948912148520) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 945847187588923430) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 120959567364166) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 12482723880) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 864793388137316410) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 891787497707765768) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 945857084065988664) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 123159932829786) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 9298167932724164952142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775554793) (lf 97862440861708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723143) (lf 1134996726765027356) (lf 5301723143) (lf 5301723143)) (node (lf 1532085) (lf 8265123215508996046876) (lf 1532085) (lf 1532085)) (node (lf 17248821469) (lf 891794096455729172) (lf 17248821469) (lf 17248821469)) (node (lf 2023647) (lf 101166210285606) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 810727101253877776) (lf 10537361547) (lf 10537361547)) (node (lf 118210990497927) (lf 7600869301964008489006) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751456828358694338600) (lf 105015709368376) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 15570108504) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 113261375242286) (lf 1368227) (lf 1368227)) (node (lf 16040714383) (lf 1135012667535753280) (lf 16040714383) (lf 16040714383)) (node (lf 7986896947) (lf 120955406614536) (lf 7986896947) (lf 7986896947)) (node (lf 3293523) (lf 107759388000324) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79187223900077411688054791) (lf 89619861962768) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1499191) (lf 1008892084880736284) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 105012487356424) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 108857557303308) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187983) (lf 1116992774085738550) (lf 1187983) (lf 1187983)) (node (lf 516151) (lf 837768490630152232) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 12819300408) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 15570108458) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 9298059812248247402512) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166948361) (lf 9298086850338686091310) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 108858027212870) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 1044926379995103270) (lf 3162419) (lf 3162419))) (node (node (lf 8486322024707295297670) (lf 138550545711156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 927851479636213832) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 7453313342881852227592) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 9003002010946742485066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 12483584058) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515577) (lf 7379562406379015110684) (lf 1515577) (lf 1515577)) (node (lf 53332555702301) (lf 1004423672310235144) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366109) (lf 91269397528596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 1117002669690388552) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 963875879145439272) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1826904) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 115461069619256) (lf 3326211) (lf 3326211))) (node (node (lf 778255) (lf 9298167898639304491024) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 963869282075770932) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 1044950569250971730) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 1098976173398622258) (lf 3375425) (lf 3375425))) (node (node (lf 16040452263) (lf 113262583201856) (lf 16040452263) (lf 16040452263)) (node (lf 16443400389) (lf 8855419050058031251528) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 891787500258377736) (lf 16443547829) (lf 16443547829)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 16643981388) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 1080987063388209228) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122649) (lf 12348489740) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9887580933094851559428) (lf 16107462768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 1080949679992700956) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 134153237331980) (lf 778331) (lf 778331)) (node (lf 909407) (lf 8117396136133673811988) (lf 909407) (lf 909407))) (node (node (lf 5838921751) (lf 109960827043856) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 1008923970718318632) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 122606687453222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 115462277578826) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 13825065000) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 900825483691229248) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 1044909887320064008) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260747) (lf 8560280143281303289912) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 11363716797751741530132) (lf 138553498501216) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 909828284765110284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 113260637044776) (lf 13892722831) (lf 13892722831)) (node (lf 16980074653) (lf 9298167905236374257692) (lf 16980074653) (lf 16980074653)) (node (lf 876645) (lf 81370236518420) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 115459861659686) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1008885487810969616) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 7600923345159537033262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1004413780731969604) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 14764834908) (lf 3309863) (lf 3309863))) (node (node (lf 25841275035655) (lf 136351119769646) (lf 25841275035655) (lf 25841275035655)) (node (lf 16174932169) (lf 9298086860234290741312) (lf 16174932169) (lf 16174932169)) (node (lf 16443662547) (lf 6789149491433807593480) (lf 16443662547) (lf 16443662547)) (node (lf 3211609) (lf 1098986069003436100) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 7084333436405832597532) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 9127583752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 945866977925742604) (lf 16980599019) (lf 16980599019))) (node (node (lf 1543675923) (lf 1116999922454822970) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 981883680853491752) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 14966882372) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 107764085456946) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805813397) (lf 1134986279256686608) (lf 10805813397) (lf 10805813397)) (node (lf 128106595147973) (lf 864790089602433076) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 122608834936902) (lf 16846250187) (lf 16846250187)) (node (lf 3391797) (lf 7748524321546269409330) (lf 3391797) (lf 3391797))) (node (node (lf 57728185999369) (lf 117659958689846) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078690807826) (lf 1080973869248512072) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936101522781798452) (lf 8560117987306438590472) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3473761) (lf 120953527566424) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900799099506311300) (lf 12885450816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406604316) (lf 122605478772748) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 14020102025499227553884) (lf 107762072190996) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 1135012667535654952) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 15570821224) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211529) (lf 12348915768) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 100066027552796) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 1135006070465986612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 122610311200856) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 7453367412465659838520) (lf 3506497) (lf 3506497))) (node (node (lf 1433745) (lf 131954281152576) (lf 1433745) (lf 1433745)) (node (lf 14832672917) (lf 9298167929425630068808) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 8117513223126915891208) (lf 8121147479) (lf 8121147479)) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 1974465) (lf 117661166649416) (lf 1974465) (lf 1974465)) (node (lf 134155184259220) (lf 1008919572671742028) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130775) (lf 990866692060708872) (lf 16712130775) (lf 16712130775))) (node (node (lf 1006739467) (lf 622627) (lf 1006739467) (lf 1006739467)) (node (lf 66524279119913) (lf 7600959364060951412764) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 105015306240012) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050845) (lf 120956211920916) (lf 17249050845) (lf 17249050845))) (node (node (lf 1243022085866012676) (lf 1117015860944044067) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1613893) (lf 1080973869248479272) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1826924) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 13154058308) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 119857237147676) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 9298239976024551850036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1044956066809110620) (lf 16175194287) (lf 16175194287)) (node (lf 3227973) (lf 891813887195267128) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 8929061901273753084066) (lf 136353267253326) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 1135043453861691468) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024313) (lf 720908) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 12550824091) (lf 8265069172313467502620) (lf 12550824091) (lf 12550824091)) (node (lf 1827031) (lf 801722103908155412) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8560181044298291658772) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 123154966773776) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 1080987063388209192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454227497) (lf 860288695843356722) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326229) (lf 134153975529546) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 16643981352) (lf 15100813457) (lf 15100813457)) (node (lf 12322848423038629232654) (lf 9298059838636526469184) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974511) (lf 9127149576) (lf 1974511) (lf 1974511)) (node (lf 3457359) (lf 7453376426261984362564) (lf 3457359) (lf 3457359)))) (node (node (node (lf 107762072748165) (lf 13087408144) (lf 107762072748165) (lf 107762072748165)) (node (lf 16443154611) (lf 810733698323644444) (lf 16443154611) (lf 16443154611)) (node (lf 121510733439179) (lf 9150666047623862812768) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 101162317971468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 837768497676632116) (lf 1187857) (lf 1187857)) (node (lf 1482909) (lf 864786790262095912) (lf 1482909) (lf 1482909)) (node (lf 942115) (lf 12819152934) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 134151559610406) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 9150449830861283524624) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 7600959373956556062766) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063176) (lf 990899676537126980) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244331) (lf 801731996492840998) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952352403462) (lf 12080218164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101141137) (lf 9298140903429819285568) (lf 15101141137) (lf 15101141137)) (node (lf 16846315699) (lf 7748434226463977652232) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 108858899628102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 11677319203) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 7600869292068403839004) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 891787499385962504) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 120952453791756) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570256915) (lf 1008911880586788928) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705568800) (lf 1008906378532012072) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 13556768842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 120958225186866) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 8043744265628499492880) (lf 270363) (lf 270363)) (node (lf 15638012101) (lf 900818886621462580) (lf 15638012101) (lf 15638012101)) (node (lf 62129722662989) (lf 1044946171204460618) (lf 62129722662989) (lf 62129722662989)) (node (lf 3359035) (lf 7748542335944778924082) (lf 3359035) (lf 3359035))) (node (node (lf 10994736874783047434250) (lf 105565599039546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 8265069196502723313736) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 8117450172732132589576) (lf 16443662517) (lf 16443662517)) (node (lf 3195235) (lf 9003056064037875679324) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 32439284441139) (lf 136352864600136) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 1080981565829988428) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 9932275724) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184565) (lf 8855337961075482624028) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 122608834625548) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 7305712375291212873748) (lf 1056887) (lf 1056887))) (node (node (lf 12147925139) (lf 85771570872336) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 117653516156968) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 122606686912550) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 134153572876356) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 11677319208) (lf 1826967) (lf 1826967)) (node (lf 51132458688581) (lf 8265042165009354391606) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 747672307484426248) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 8117477220718175928376) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 8855419053356566134862) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643491687329514818043960) (lf 16375513100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5301739535) (lf 927831143905607708) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078618) (lf 8265105201110486532124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095537184) (lf 1004403881905946644) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056415) (lf 1044916484659019796) (lf 2056415) (lf 2056415))) (node (node (lf 3959644171) (lf 7084252365015470014480) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768159698950) (lf 1135043453861691432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 945860937456959544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 14093746258) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 105564793733166) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 1008911876090331200) (lf 16040714443) (lf 16040714443)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395)) (node (lf 3195219) (lf 7748542345840383574084) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764803079) (lf 819744752043212816) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025301) (lf 927827290380107804) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 1826879) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 107758045659148) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971784716) (lf 100066497495094) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1135012671697354908) (lf 1008901980485435432) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1990885) (lf 1826858) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 13288128554) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 8043681215233716191248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933166964745) (lf 1008901980485681198) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465800) (lf 1099000917779185732) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359023) (lf 828753598149492774) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981531652258) (lf 123157382692916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131955221397648) (lf 9150666030031676768320) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867123) (lf 9002812823478508863496) (lf 68727597867123) (lf 68727597867123)) (node (lf 3178845) (lf 945866979670638666) (lf 3178845) (lf 3178845)))) (node (node (node (lf 40133315338245) (lf 13087703092) (lf 40133315338245) (lf 40133315338245)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 74773166751752) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 1044956066809085964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013707411) (lf 109962102145096) (lf 12013707411) (lf 12013707411)) (node (lf 17248559289) (lf 1008908577555300392) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 14966997074) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 107764488110136) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 8265123208911926280208) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8855337974269622157364) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408012) (lf 122609640079442) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506491) (lf 8117513246216660074546) (lf 3506491) (lf 3506491))) (node (node (lf 11142328850567594852366) (lf 136351925076026) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787653) (lf 8043744296414825070664) (lf 14832787653) (lf 14832787653)) (node (lf 16712114357) (lf 891787498916200456) (lf 16712114357) (lf 16712114357)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 63225878470707) (lf 14630469708) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 1080983764853276748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 11140382732) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 14631329882) (lf 15944059559947) (lf 15944059559947)) (node (lf 136351858475188) (lf 963856087936237596) (lf 136351858475188) (lf 136351858475188)) (node (lf 1135030266232520860) (lf 14965997580) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 8117369114535909539860) (lf 1007727) (lf 1007727))) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369543813) (lf 136347495530536) (lf 15369543813) (lf 15369543813)) (node (lf 16577781959) (lf 1004418176765280294) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 127556637229126) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 12885426216) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688525) (lf 981886979388571706) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926084186217) (lf 909801896485683208) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 990893079266000952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864341) (lf 138553095848026) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977352) (lf 8265123247394833252438) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905775554745) (lf 990889780730806284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 105564055535656) (lf 5301985295) (lf 5301985295)) (node (lf 16980074677) (lf 9298140883638609985564) (lf 16980074677) (lf 16980074677)) (node (lf 15101304993) (lf 1004411578487455764) (lf 15101304993) (lf 15101304993)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 864770297587630096) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 9297969756748374245422) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 1098983324787834936) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522847) (lf 884824) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 7896134310629814681664) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 127552476479496) (lf 7718199347) (lf 7718199347)) (node (lf 3342675) (lf 990899677409542212) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 1080949679992406044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 666607518017028104) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 990900775847247884) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187977) (lf 1116999922186387510) (lf 1187977) (lf 1187977)) (node (lf 516143) (lf 900818886352863272) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 14966784056) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 884778) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 963849490866470928) (lf 10537361557) (lf 10537361557)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 990900776048754758) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 9003001991155533185062) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174537) (lf 105565330604086) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 963880277192048712) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681444) (lf 7748461248061741924360) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375457) (lf 1044946171472969802) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 13087752250) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737953558581) (lf 864776895462899740) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 9932455956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 136350381572172) (lf 12013756563) (lf 12013756563)) (node (lf 565315) (lf 1008911876090232872) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 14765514844) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 12348751928) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614215221262) (lf 10469310492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 981883680853688372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 115455969452114) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 8560280139982768406578) (lf 3408193) (lf 3408193))) (node (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 14161584277) (lf 9298140907827865796680) (lf 14161584277) (lf 14161584277)) (node (lf 9298276040563618513076) (lf 8117477194329896861704) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 92487031319406406267060242) (lf 16912449612) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116164759) (lf 1117015860944044108) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077785) (lf 13153894412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9887797105876965343236) (lf 16107724912) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 32439015923739) (lf 1116978477548535836) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 134155384815628) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 828743702544842772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 9664299024) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 1117010363385823272) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 13556711498) (lf 3195157) (lf 3195157))) (node (node (lf 6510092321) (lf 14362001448) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 7600959383852160712768) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 74774038544392) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 990893080339775544) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (node (lf 1387172460663054356) (lf 136355548954736) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 51133398278219) (lf 9298167937122211463254) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 945857082320945164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 123156241842216) (lf 11745222795) (lf 11745222795)) (node (lf 1581237) (lf 9150666010240467468316) (lf 1581237) (lf 1581237)) (node (lf 942181) (lf 990873288258060308) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 11140792358) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 7379562399781945344016) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 8855301942174068244526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424553) (lf 134155183489116) (lf 3424553) (lf 3424553))) (node (node (lf 56628003282983) (lf 138550143057966) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893181585) (lf 8265105220901695832128) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 747672310840082440) (lf 16443662515) (lf 16443662515)) (node (lf 3227993) (lf 8560199086184591867974) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 14966390792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 111056580591628) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422724115) (lf 900825489529700416) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 1080962874132037672) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 13289119814) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 108863597101106) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 7896134284241535614992) (lf 121506840682645) (lf 121506840682645)) (node (lf 110514274869385) (lf 7600923348458071916596) (lf 110514274869385) (lf 110514274869385)) (node (lf 137454927306954) (lf 945866978798223434) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424565) (lf 891810588660383794) (lf 3424565) (lf 3424565))) (node (node (lf 1333096278779019272) (lf 123157516910646) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12470512451469747699730) (lf 1117002666804346952) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250566708) (lf 828737105475076104) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3490145) (lf 1098999263142838360) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109960357789828) (lf 13087801408) (lf 109960357789828) (lf 109960357789828)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861148) (lf 1564684) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025498824900700) (lf 108861583835156) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1220629) (lf 1135020366734786638) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 109956263641128) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 15570108511) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 134152767569976) (lf 3227913) (lf 3227913))) (node (node (lf 1564833) (lf 105563585773596) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 7896134304032744914996) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 127550328922200) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 882806687940509752) (lf 3522881) (lf 3522881))) (node (node (lf 1974447) (lf 136352327729216) (lf 1974447) (lf 1974447)) (node (lf 16443482261) (lf 9298239987019668127816) (lf 16443482261) (lf 16443482261)) (node (lf 8121147447) (lf 990866690986934280) (lf 8121147447) (lf 8121147447)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e461818f9081830c04060501f894e407a81dc1b7207540a616e90288adf06d42b750e7808242a408b50e589ee17da871c03f061d4386844830ea1bf038485a50dd89ee152486dc4d70bed1d5610e87551042203c2ed473f903a1cfa3b2c81d0ec91ce639c821ca1b3176c86bc30f21ab1e2c40a50d381be42d2868c7251029433e28c85110c8907de35d81f703210306033851b068502fe06080bf00610c3e17b830ea19b126c36884aea197123c25c49d993b22662864c27d12f9431e0cb812b02a543160cc87e302a61cb63c0872c8967126c25950c38b06160427350c18fb6206e40e881aa17f42fc4cb827f132542fe140828913ad42f62888548a177016c85cc04100f542de35186ab0d1542d617b803f020e422418750b3860a0bfc20450b1894e183c1998428a15f287404d892aa15b155c04584c903ce1fbc3a6c7730e9942ae4f189a704fa27fa854c02100f5429e02d81d2a14b146428a86ba843b06cc10e49d993b209f44f850a38a0a013c850c53500f21fd63fa87038faa1c0a84fc1b50a22073a84ec0ad03e1426e35f85d50cf542668498fb2a12f163c2c584e69f8b103c21c4fb38362022c0f44fa99f8a3ecc1a88fa89f8b0d5c1a58fc4a12b0d5c277830ea12713a438350919fe6274c4e0827f1385423e35586a10c95423601e8310a11706c404781e8862313cc18846e7873e13cc2ab82f70362022c01e86e68f171f543c547258faa1c92844c78d0e4f1dcc393508787360e746cf508589aa135c3355083899a133c3354ff78a363fda840c6b10d5a1aac0e58273031607e283fc57d05ae02b40f7507d8b3e41ee4138829100541e636282e6a0ef126c36684b0a0eb416c36986baa0e70c0425484a7068541c631c86410d7541be04781e6a0db3bbc0eb8eb6a0d73c342788f0ea0d303ec1f6425785aa095a833c64d0f093fae1688feaa0cb00e41865063827204d41c3504785a21b34823904f20c31dd43a7c8350e9d054624d84b102a2417e3ec905d90521ca280ac5a1202a1e8a82dc65d0cb6139a82cc55b0b2507460da81d09fef06d47fb50578aba0e241c280290cc2139a82ac16f019d414e0968444a0a315f42d0504f8afa06ec0f8504d8cc20fa422f504b8936067c7f584b120931df43efc7e10fbd411e16a827d1fd5411632c81310545410e16d86670b021aea820c4a3092212e281fc4a505b619a435d503d808a0c6281dc5c901f608a237ec50900a60cb2326c8230df9192632686a30c9140e636a868aa06f19d41d08570a06b1e3c3c15033873a3902184c2f7061140c617b8310a05f155c2b6502d861a15c4812c7870ff3205c3fc4743a04a1d0a815c39f1c811bbe37788130bb91b9e0f487430dce1e0c18850298c26049c137502781ae01f23ccc799204b20843c1502389ea00fc18850218b8e19a4115501f8c26049c213501d85fa16c407083e0a03719ec7f8c0d1104e20a438a47238ffe1c8a398c1770f8e20a439847f38f32208438347958c6a18ec35d4573829a0e8405240838cbe117a040c083002a02022b7c51104c2018c0e944bd8ae612f42b7475781d6045a280c4e70b2616ec35d40eb81da03ac0c84007800e140239cc7551042203a29bc5350fe61ce2280c0351c5905ce17f835b075a0c642668388829f12a42c883b880df06dc1248ff080131f543ca4007829e02b4037806d015e00e401a80371c1e387c0038e1702e6401c00484cb09d600d401c8e1f006e383c28086e70fe2389c30f87570a6e14d433a85690a0a38a4710816306b62a1280bc69f0b4220cc80ac8351001404e41087988f1f1b9c3c747f390421fc237bc5570aaa3b42274c8210e85053e01a8e2d006a00e470f80371c1e401c037806d015e053c0048173880238ba004c4eb006a00e470f82ff006e383c019800900020c641ad83fd1c42389c71485050656187c33a9014829f00d401c8e1f09f638bc265900709d2385c01b806f00da02bc28086e702de05a40a790130e5a05cc37b883c8a0300d401c8e1f05fe00dc707800900061e3c3cc87f31c42019c1ad833f075a0ff471190171c5105ce275817502e61fc43ab85350ce619bc28085030d3d4066175829aa02b40543c750178aaa0e541bd50158dce1d5e3f8880f0ead1ece37787b28fe7002400087918a0a0caa374c6e90fe51d5e29a84c30bad1cf637787568de71ba43c844e9815a01bc03680af000f00240038001200e141c0e187390e7a1b9c37987f10f2a0cac01c80350066387c71082ff06b60c6427484fb0a6a38bc809c61f1c4d402e3cd88170f61401e01c80350066401c70f900b1c5540463cc88210fed403e36085a08e77208c39d500d89f2402e17f8367063140262d4854a8f3f1bcc3cf50079c3e13e4715500590421ce23a3c8170e8d400e06990018fba1c5e40487169fff048409280309ffb048c08f80309ff7129405e80bb00620fac22f845d0aba0e227fcc0ad01a13fde03381d29feb1d9c41a882485d30b441744ff39fe63fd413d89d69feb27fc7f9c28504ee278a7f8c0ef0b7e08a27becf7d1f020e4c7c74f7d872e0e747be4f91826a04e41c5415f82be3e441cf8f7c82bf0e641c98f8482b31aa4353815902be06426f7c34906ae0d4c6f74fef836a135c11181d486170bdc1854fed9fda3fbc01a8e0e9fdf36847f6c037007636327f5c19f05cd) (ReplayFast.packedGroup 6 0x8408b51b58df21eaa8d9c06901a11dbe395876e8e5b04ac32b872d02a9412e3ee869720951ca623b8728a3630f8c80f51af813e46b6388878ca3571bc43a551a98dd21e128d3d0a300f5469636b9114a3471ee43ed51a18f8e1f628cfc2e9233b05548cdc72b0ef9466605780cea2ef15a48bb4135826604d401851978b5641028cac52d00e2167438d80d2a327099c114472f8e2e1cba3d2c7c70f49464637084b8a31f14b403890f6a31b15c48c5c7110ff946261b891878f460ea28c2c60b0d75460e1b891818afe0ea22e1c5c30d7507be2bf81eea2ff3e441dc517d8efa1f7c259517b807a028a8bcc1a910671b5c4195177815a15f48465175825605528b9d103019d45c605680cea2df11dc8b6c6c3096145ae3ee88070e2e1f5c3a780ad0afa414441181db01a145a609586570549459e362916585d2458e33e916190261dda8afc0a30a6a1ba4384515d833e42b2878c6cd21e243a28a4c6cf2291456e0b7914ca2b31d3c38951578cb20dc42225155816e0eaa8a2c1972289454e3348462a2a30f8c23151238af6448a8a7c0af07560d442d0514d85d2449c067514b8afa45268969147a232167a897c5690d8211e4096865506e219f489784448e5b19f43968830a28b11dc856514380b607428a0d0f10961415682a8154a27f14440e8513d8d8a0ba289dc13908c144e62bd83a8a26f01c406851358a360d02899c12d08e244c632a8444a25f1dcc41745a3828219a4230459d8b461a442ce512d832e44ae36782e8a25319f434b859ea24f1c643be51258da20ba2856c6d12159448e05783a8a24313dc2a6511f900e168288ec15520be12c288dc65f08c144663bf880ca22f069c25c5115834e20ca889c0ff02c944460d284b8a21f06e4139510d89220592885c52d221315ec2d05107896244163ef880aa2071e8c3895101840a020287fc0d7010143f62969050a1f715fc0f850f98a22429a87bc0d10e36168287ac7b30f1143ce32a8442a1e319f4877c8130fb143b687490d9a0020342865d0ab05cd42b617490ab8efa1f7c25847358e9a1cd2851c05700b2064284ec6f10e65400e80190e8a12b05dc3f5508d819e167c38dc71b101941e600f807aa0df13d486c50658caa1f8282bc0af01a1414e0938613203e0f9413980fb0455412e403859e8ee31dc43f1503781f61724115502d8cf613c433e4ffb81723fea0fbc2df03ed3fe60d890ac907b0bdc816483b86a2428a0a8c19902a120e601b81068ae700ec2b9483789e240da41ac2d1209520ce25190ca90530e7c846482780724252411c2d72139208685f90aa903b0b4483c431185ee0c4240bc2f720c920262ac906e8fc31274829479185f21e423eac30320ad07be16b81ee83d306c40f441e78362079a3e5c19b1ff112c624d84b0864f0be4193432d85f20cb212cc2d504b107160d781c4838706bc0e141c7835e071a0f8c2d703e10dee17d837a85430b4c150421f8366087a173c2d105cd0b9616882e485c70b44171430d85ee0c323c0c03f06150f7e17e83de86530be4194432b85f20caa197c2f9065d0f6e17e83da87bb0bf41ee4441893a1102222c49d08890ea625083a88df31e0437c477f8f021dfa3b8c7810ee11d4e3c087528e371e0438d41778fc205da395c7e10e551ea63f087a88ee71f843e547198fc21c62009c77300251c463b987108e0b1dcc38246f18faa1bc23e1c7d50f851c3e3ea870e8f6b1f543da48079012201a3d3c8090f4d1d0640487408ebf20743af47b9903a1ee2409c829104d1f1e41487c68f4320a43d0476990521da23aec8290eb91fa641a87e88deb20d437a47c5906a1f123d1c8350f451d9e41a87668ec320d43b047ff8ffe204a3e9c7ff0fa51f063ff87c08fa3205c3e8479b902e1e6a385c8170e151ef641187bc8e6f208439b46e590421b923d6c8210f591a7e41c869e8fdf20f434f47ed906e1a7a3f5c83b0d3d1fa6419869e89931fac26447e78fd213223f2c7e709911cde3f284c88e6b1fbc26447338fda13220bbc73502ed1cbe39981768df31cdc0bb46f58e5e05da02ac6f900a9004e37a80128de31bc400946ed8dda004a375c6eb00251b9637280128e53066424d84b10fb220a4394812b02a6209c32b867b0fae43ae41a8767046a0a8e16982a2854b0b4c1524443893a110a20bc49f082d106624f8418874f12841d343ab89420eaa1bcc2fb06f10df617d837c86ef0bec1bb43e185fa0f82257c49b095d12b624d84aca19b067c8664083894a020a853c1b5214d43a60ce90769fd71b447f5508b8ab2422a831c30320c541a62e49068a0470bdc8115041834a4102810c1b72041411616990448dfb0be437e503d85fe40f2826c4a5209907e616f81f8877312a41dc431985fe0c6222dc4a508b50e36181838c870f0c0c1c3438586060e12136c2dd04d909c616e827084e70b7413942af85b60aba0e9c1b503a5073e0da81ce83ab06d40ea4225836e0892114c1b704510fb618283ec839b06d40e6434186020d02215c4a7085510a62538428884f129c213426b85ba09aa137c2dd04dd08b60db822c844f06dc113422b836e08aa1a1c30106850cfe180833e86770c0419d433d86020cf21c4c30307110e2e181838a8847129c2114425894e109225cc4a30971118e252846288bf129422f445d894a1172230c4a508c1)) (q (ReplayFast.packedGroup 6 0x49cc1ef811b081e143c6d7432389fe0c8c942476989da48da1bec043008a368407083df0236103c28d8dae864b144493b40558086011402a80e11b41015602180451b424a3c26a85b1062a0c5c0218055046a046c3d6880f1b6649246db832509e236e2192c4d50bb6185c2a64055808601546dc41c1811a0e5c1be411b862a010c00a83df252236ca02ac0550086369a02ac03309e2154c2d882fd0362046c02a87368237022c0d8803309e213742a985b1062a010c00c80151b524a547d9829d045608bc08d4055811606c42748fb300aa079a08dc043008a3684019871d020d015617e87ad0dca0f841ef811b0166070419290450ed20152948c40d081e4a4294ac4d50aa60bf43a587470f6a1bc43f383df081a0c9494852939b5208d46d05291868236ba947c0431b754a3614e922aa51713141f052898a1e0cfa943c33d1b5d4a1619f8dae8eb31ed43ac5283a4a20f6a940c5d70ad214c293fc61f0a6149f60468399013d0dee046855506f549ee14e922b1b4d49e62828351009e0caa93bc25b03a5071628381c486f70e641bd527584b608a2939c7b70e4e041a938c34724df0e7c186442b8c2610aa936c4cd09960eb419f926b803e0e22934c6d10961499e0cb919ea4cb03a42db83e0903f1dfc40f52638ffe1fea930c77f05cd497e36582e6a4bb0d842a3525ba06240942b6508d8ad24232813c0190042409a92cc557106d0df621f837c84370d4410d525785be0b64105524f8e961c3c9165047816e411a833c2dd05b20a62663c0e1020d0756663924703a9334606f80e119a248d4675407780720c3c8338076a497002439952158f1e1e0c18749eb8ab21cd484541d593d60754908ccfd09de33620eac9eb03aa331a698c0e90dc933962f7864495a74854569421b809e01e210cc4dd0bed075666c821b03aa492c66f8d0319fa0d2428285b303660bdc16e82df2422316c0278039039a073c00f84d51996155c10c873319ca00246988388a497334416d82dd05be493c0e6421b85b60b7416f821b19a2492c927c021045a135c0e7524b85ba0b7c0e6421b843633f2698c3a506552e26045809e8437086c9088c5a843706cc0ea82dd05be07340e78cd919be34246818049003e135427f82f700720d5c6658557043233941c483a50f221e3c37987830fca205c2db8d3119d508662ab82f703660b6c16e8391011e0c343c187370dca086c10c8b889a6f0c343c6870500f134c61cd83f119ed27ae66389eb05be0b7426581ce9a5f155c39b4d279a4e2852696c22f0521349e50e842f143132ae26a838893d7331c0ea818d05b61aa416e86b705be0b649258319068a48441b38429039a073c92680490042135c27f864b045a20846908d271a5a34cc6318d31195634bc92785b713d532ae1fb83f5195634dc90ec0df046a492441cd0d1107127ae17c832d0f2e1e4c3d989eb19560fdc90e8d2e93d706c416d82df006e037c00989eb03ca26da924c4ed046a492292ac32d09860f7a929c3df24a31ecc3c9524f9a5a103c697524d8d520b7435b82d9249928c62078a30a49b0a6414885ef0c85492e16e82df002a0732924c5b3246d075616e82df0a36019c0ea524785ba0b7c84f52458a8a190a921c4f906ce40f2920c5a9079548fe2828326a47b023c2ac837ca4770234051523980860da418c52378c3e176a91ac2db05ba48ce07d85c90459485e02183188fdf0b7c16c92168ea71d4c3f75231820e43442ed522f8b7e089a916c08b014548ae2ab8fb2a4530d54187522786a21414912c04f0659488e35486b70c9548862878340a43f16dc90ec0e907bd27364e789cd08d22752806c0432019486e2d985daa4330b7c16c80d7242f16a41055215932209f44e152138bd60b3a908c2dd05be016c0e6520f8afa167a906c2d30cae1fa2905c7610ee94826367914d833645322e1c5c70b8519f632b867ca40f1a8c21452058bfa10c431552038a5216728d9c51f23660db28c0c0b7230145be3d984c882cf1f7c3b984b102ce1112877c4690caa1b0c0cc90ef22dd48060a0866908bd47fe36985eb0c8d12be36184aea3fb1b6c32351fb892247e636d9110a3ef449c17351f5825647ce32b82a2a3e3184413946018d8611a42584259833a12ca08ec601023a09623b5c7650ed51cb623c872ca3df11a460c51ed8af6167a8f5d1eb1f46188c7f451eb8c3e18a47d251e39476282c2188a2ca3bf477c8f151e98866262a597c529165d442629591088857049c21551e788d226328f2c6552281478e50391e1885e283a8efc433085a28c207ac0f901ea06428eec3eb092d476e2178984956f11cc23a8467156d47661f18422a3ab47548ebc47308ee260a8eaca1f08ea26325cdc6570caa2e6a8c9c2db026e06427f7cfef2325435686a85d6a37704748dd51778ed21dda892c19f2249412e23c85690d8206648b7904b228115460ca86c1013645da2a7c54f0996154282ac1950e321cac82a51d3813606548b79001a002033a397c72f019d47461f18426838b01340e251cf833245ba8e6c6550cf91dbe3b78152a397472455d8479183d472623b8473153d408611590210b92117a8e3c7a70fb94716099810d02c9470e1079044a38303bc11251bf824e10a2257c4af21df43bc33d51418d8645028dec305060611728ddc60104ad46e63eb84b0a36f) (ReplayFast.packedGroup 6 0x642449c893112a139a8a7c1970336243a877c6171a4d35f60cf8a3a9ae7083c11e4d6f8af602bc3be877b0e321ea4403914f01a1358e2c484e6906b1b4441a4d2b815e15ec1d54d238352464268fc093089e0e2a68cc6a50d5a1a2a64cc6d30c8532162f7864898eb15ec9434c71825a0552629c19902a518060ce860082ab06640aa4a0784fe28ea21fc23519a502161a490e280a34b3c17c818103121294254851f00a20fd45038c971ade4ba401d80ff07f605946be814d18a210fc6b183871a4602146c281b10742028c54c8a95258e1c1a21fc43f072e2a62503c05107ea281c62983fb1ae5314e967840f0a3e4b449678051069a281c27d84a7030206241fd840118fa05946388c53130931c62538a1498a7326401d809b18a648e463a4c53809e0cb49768074940f4b3c02884a3094e06040c484a508ca281c207840102ca31444408c0d08de30da440c4a7094a2202628c4a3094e129454b8aad08ce2aba503c46500a20fd40c081890a3e325497480ff02ca053425184a525451cc62348a1e8e5f1eb41ef4625881e487a028c51f00a210e69748c8280a3014467a441381c2037c6954051882601a466e92cf25d613bc01f830f0f121f043c687270f061e3c06b8051081e10e467783f11a3110e608180db0e5e33ba028d2cf25a2129c252832d087210dc00680510c4a040c0cc8731110311d42358c0a8e63129c25887dd0e2e0344491472f894e129420ac5bd07d9104e967831b0a3e0db466e92eb09de00fc187878d0e0a1c9c3c18c850d4e128c25386b5094a12a45038a09140a282c4408d1f21de104c06d80e101be35bc69591e10b7e192c2f7927488270c8417c849902064ab43728199025a0dd42098c5318e235bc03a8415012e1cba209c4990826103c6288731088143be2518a0b094a28242538a07007e0c3c3c687270b9a0fc42de83ed1afa036c8f081030bd643bc5084d1f81fe129c252846508d6101408185bd01b60fb268ec5bf0bed346e84481089a33320c0a68cfa9a2f093480c4c85990a34620e0c43f25160702687c6f523713216967834d05f24b4428f8d0f036232149748d1b1a3a13ac2ab924907f60fbc68f8d1701c2103c2d8916fa2de0f7a924cd0f1a3a155c642808b25d200ec689839f25ad346e28f8c8525d203fc68d84a3030206242528c8502ca0534951473981be16cc39c9248a5e70bac8ad52cf894e12a496752ef86c64bba978c725198d4b4625384a925a14bbe25384a913d54bb638287969397273c21789ca98fb4ba463e52eb869a0d246a25003833a400a697c1b109d634ba974cca51a0e340466792e919f64bac66e83f719de33d497684011a194bb6275861f0b62496493192e4a5d733d49708d0d007a0e842ab808b09d60d4c41e830d0dce1e0c3c6829d0f5a1c4412480a319a611c493283f919dd4ba66678557011613ac1fe8cdd007a0e7c67a835325ad4b9e2b08530a5af20f433692d6a5cb19d42eb52e3a3520c32970c2f724b2409441452df804e045a96ec78d0e222e2296dc0ef022d4b668d4830ea5af128c2528497028a4afe95f9030a5834b043c2435f86be338a96ac357102d070e283804d03b6070a969c0d707994b462838505259f33240608ce2a19b067c36882e720924332966d1ad06194b2e54f846b183d46d68da83a8a5931ea41d452c787b20c8437252c581de08aa961c43f24c94b063748530849316fc077824904554afe3c6871101454af691691ad06214aee029850906551bb63d986eca573430431852b78aaa0e5421f837686bf129c254835e8ddf1bbc3c44b7796f229942358b7686bf01741af833ca56b0e4c81852b3894e12942548387070a009c958c4dd07d94abe2df822aa55b02c405a86e4a557458433c52a9894612944e652a7894e129483452a58bd60a6a951c9892546261a868d0d10bb94a8e233898286fb0df4950d2a1146a11dc51b52a188d611c451e41ef816e07ba94fc4a7094a302c2348c12a53b09c4113529b83324a6694284b0a52f1ef43c2529581c216c484e46ff8e161bfa948c6cf0af6066c947d11f05cd4a1e36690e9250b44142d046eb8e161baa93dc6cf05c9447e88f877aa4ef067c368865508d22074939d1610cf5496e2188433163948de00a84cb0631479e02d8041233f035c03d516581e20fb28adc25b052141a61829068a26b081414d504585d60a524f5c05d0679124e36b849322211ed623c809b032a1b048ad919e897712ec187479f8d8a19548b2474d8aaa13cc92d43e1846a41121dbc06722690df64c391e713110c8e36c864a85db46a4299411b86a613bc31481d90a6901560218db3008601146d0928f00aa1e7c11b8dab252608bc0708c5b18be16c400c801707aa101c08d8db107120e2c21e844f0916113424483e10f6e1d34176927b1b710bb611282cf04be097417682ef03220edc35d411b808601146d080e10b620c54019801505fa023408d87b70f621ecc3cd8db909e215541bd83230362369a191c3a500260c8c264411b808601146d0879f252608bc07085b100320bf41ef837d0236103c6d284d709fe36bc0d7822b0a1e0a746db8da709da27aa3cfc043008a368407085b1062a005c00a8db9246e1ed43cf83e107be10f4206838b1b6236cc1bd840f074a4a1a91bc043008a368407085b1006620546d987691b6e))) (q (q (ReplayFast.packedGroup 6 0x50a0e3c053038d435e27a803f21ae177a9ecd3d9133150461448a3aa81f065c9f953eba7d636d2a06c515039d1cd62ac87351011441e36691070b3d502e4d3842f133d4fce9f99398a8132bc441a8b04a80f090c1394d8f9b3a07646c75405962e2bcc13f8ae4a8073bf46dc81d71d8950061cf883ca7ff2bcc41a8b12a7d34fa46dc53fda7e644aa9fdc19f033229229fccd95069236729fbc52f0a5a28fa9fac835132d4fce88c93c4a7e3075c76353ef80a642729f6ce2b03b6385a9f5cf3b03b63b0275dcf2303b63aea9f4cec503b63d029f3c7ff0e914f969f18db71b4a07646d553e3a7c607740eb8ec2a7c73ad40ed8efaa7c313cc2778f40a7bf14540e8506f807241ba9eecf0b1d6e076c6d6462f8a5618ba9bcc52d223d4a663669298a4b7496c9bc53db9e9a3e640ed8dd8a7b3268c21989a6a7af14bc2968c22a7ab3b540ed8eb0a7a700fc837518d8aae022c8c6809ea77b13cc8355385a77a4e129e8c6cd2509447e367911f2259471e8e39180a79f04ac933497d92fa262a9c2d38513f518be365862f05cd4f369a4852925094f2e29485a0a793067c50553c7833e2262503ca0713bd314e096846b18a54f16367859ea20b44142ce53c386963962824c19f0da212cc8249124a7831b3c2cd93bfa23244aa9ded385032e26229ddc0fb08114ee632a812d08e2110a3b8d1cf0ee245a29dbd1d1092d4ed62ad83af070905b6976816d05454ece244868aa23b067488e4fd39cda0e647e94131a65e04c2964d2c90ef9447604d8475223918be40f862ea76340dc21553af8906348a33ec5690cf94eb60bd84b8979b1b2c5e653ab815e02b45a85377a6ee2ed2865c6d12195029636485fd085e02929d4c4850d154e9e48a891b050a24aa197c053065d4e9681b901ea613065c98440f181e2100a9d1d037049210129d0ce5506a239a29cfc557107925f64bf827f12f92f3635f8bcca73b3e1c7cc83491efd4e6e7d18e45073e3e0a9ccc6cf05cd4e5e957903708114e5624489f8816702cc372539389b613842c9539188d62eb2517ca3f147210bc517538f87263a928f2c56923c94e362b49140a7173a2c11a8eeaa71316fc1144bc98d921b2c5e453098d964c229c3c56917654e160cf819912fd4e0e8df8fc2a3c7144c19d51df89964e0a7e1d1df23c537fe7e18fdb06a237fa9c1c4cd0b254e060cb919d26dd4dfe2ad8388a6fb005400b80c49f5317f418e8fa908314dee10791baa6f32ca42168b1e9fbf18847ef4b998caa2e629bbc47117594d862459360a6eb1a943599244a6e71ea43be53718a16152a9b7c19705cd4db626b84dd0b251f1e25081310cb21f1a091c26f04da048c0e85367a6ce09ca1f2c3e5084d4dae0c18082a6d3108c1fa836ca6cf060c15747ed836a06dc13647c78f8e1fb29b2c50b0a911dbe8fa812b0edd4d8e28585469ac716346b1536187d24b1a815cf9b20563dfa9afc3050602108a9aec1b7060a1724273468f846a3b92319c06504e518be319868f0c5d4d6e1f28422a157067c368847321560a0c40e50cb833e432a9acc13122af1e948ab42a18cae0a82375c6eb01454d5e013802101894d560938272a6a71a943598642a18b431425853519d123d0c11a8ee8a69f05e422f534d83422252866c47721994d2e247840aa19711d48654819902620629a4c6cd09653ea60b883aa9bcb3ea46f2534796ce44bc5b5534586264d0e2fa84fca68303dc0c8533f82be391c71c83911c7937e67048df90732367299ec3931f810cbe284832ea6770e44188533981c20f7a99bc12704e14cd67048fb906963f2a999cfd71ce20e4c7dc531f81ee4c7a998c19710394cbe3e387769f8f3f1c7018df5068e37aa7e3cfc71f5a0d3c7da4fc786960d547e347298d861ca28d4d1a906114cb603181d2a65708d473b53299e3639fc11a8edea64f40dc1394f259e1a38b41c98f24a5731b2495c532582820aba050c0a11e4a3c341c78f3ca647019c0e8531580c64c52990c39b1c3d4a4e9498dbaa6130b9c40f86309bdf1ab435293089bcb38046f78de4a63f0a9c115531d802e007c03f531b80b6016413953199cea4c5e11a8eb2a62b09840e951ada35a4c546d683471b5d4c561a783551e014c4e1cc83a8a61b067c98651ad9b663c1c1a58f128007000c8d68308a62303bc114530f86a20d5c7d6530d8da24c2e8be8feaa613123c34553078c423f8a982c0f507d94ae621980a5a57212ca050c0a11e120e5478140a187220e6c7904003814a000c050436586ca0174944530386d60202980c81b10094bfe4038598a5fb4bf478183991c3d4bf61cf83911c454b962828ff885db0bb41864ffb830a3fea41ec4f310794ad627892e4a4e300f4938474d87221d328f2c46923c93fbe0318feea2971b3c8a54c7188d631c28c1c03d2569021627780848e7308d439c411b8a0e046a8abc0b7230504c60989156a2e3066c8b850ad833a42b2827c2d7209d07160ed81c4a27b065c89e482985ee20a2413c2f7104d20260d88808a5ab13bc96a52fb81164be62ab81e6a45313d491452f7888e0e2a8dfc613237d4bd6285850d0d754b5e24592d6a5db17fc12b52d787c64b1e09c845ea55b08dc6dd52a38a5e14a4460528b80ca0cf2943c18302f60592924c513067d47860308190a3730a2c0e751918b8608aa44ac4a9017a) (ReplayFast.packedGroup 6 0x133497b83ef07f6154c1cc92391b8e37146e78dc905fa038402a84f10b620c640b98dc106ce370c0d88dcd081e14148b752f7a472372a3b0c76107420e6497b54d987423b9a3b0c76107320e8407094d91ed20e2c1c49239087a0e941d68dcb1ec23dcca54c04f069e103ca5454d981c21d841cc83fb2a060d14a6c923906ce0d6c6e78dc91b8a37346e185b10712141420783a529f20f7aa81c3fb0ec20c6402a94d9aa060e6477094d91dbd540e0708399009e3b84772838b0712103c1a7843d074a52a6a5483dc8ec30e641d0876125ed54067b4926d1ec14bde97b8ee28ec30c4c27c84fb01fe0e641ea8ee107160e24936843d074a3ba47728edf1dc61d841a68505081e53e6a7c87aea5ef3b9c97b8ee0a9ff00ec76f8ee3009e103c91380e10f2e53f639387050206026c03a54fb86b63d82a7cc6f3064d449e89380cc8cff175433f53b1a76240a2a7bc78d206146162539184a11b1b0484654f588164bdc20452318b62038491854f387260c2a0b4c1f303a1034e2108342819b03340b480d2a8a71b1c3bc877b1036201ca298630a4cf174c2b28676a4131b14096847124cd46860579208888b12c48d084448cfb1b0433e4077809a13bc1ab8076a20b441487454f1851a53be304864aa50b1b349428258a9db135426e822b024553ae4468889006153a650e8285138d0876074821ca9cf136c26985469fd313cc27784f51fd1539614489fca9c713542668548a9c3136c2698548a9bf46fc9919336a6830b7408f934129bb182413754db875a0d92a6cc3ad0711535e0cd8926a9ab155c2b854d3a31648b2a68c1b101161b929f7c1af27dd533e25384a906ba52faa66d1af102d407620792268ec339e4776901d1dc51d6e01f8e7888af115c228840482db09ec10786570baa05b43ad823a82db1d843b3816c895f11dc0cc84ae8b3719e434b859aa997181c21154c98b52192aa63c5ed0bc6139aa62c2df0b1e1aeaa61c2eb1ded53061239028a97f143c19d413f890a020a09ec13f027952f64188678a82b505423e54bb8cc2139c1bf8460a97316ec2de92c6906320c43bf82e8a96f207c31654b5831a109a09ec13d00612d460fe8b50a9670f8c9ad91d9084a1aac30781831ffe139c1c18462a2c7458c17354b1a3360b9aa57c18508c5454e0a091528cc3198433284e6a95b0f8c60a54ab987a08244b454a9a4a20ca2a48c4f52921529e2b48d4aa94b143430584e6a94707f499154a186f205343ce87d308f9527ea42948ea93b0f8c602549b807a0de43cc830ca9331b64a2d54978db6516aa4ac78f247e3552a49c30f252e10d21bcc4a1093a0de287ad0f5061d524618790f5291f16c424e849f07b511ee24e849b08f5523624e849f0b625234188447b8cea11eaa46d0f507b5522e3d9947aa913127c24d9487886e51eca42c7ad0f75520e928947a8aab1f043c94377894212742aa8376a47f128424f923ea9031f0421b4379811a0de2a3fc03f061643d4a3d547d829a11f2a3dc49d093e03841ee547986f2404c3e751a3809e0ca210ec5b7043910669a491a30831042e05b810a8e6b06c439a547785ba182435d54758d9e512aa39c41d1129019e03394729cab14fc29c84e69c9f393c72a83491cd151ce28d833ea8e301c448a546f8c1e10a2a36d293069e4ca2a35ce7d046a3b72a34c4d5099a1532756c5c3044d3a967568ea5071e3aaa2e0c5c50b821aeaa33c51103a551960ca891e9033206484d45b98b7616e435d5137833644daa31c10d022202fa87dc0b721f551862bf81bb10454c2e367819f2615517e302860309cd47de0cd91f6a8bb18240939337084e09cc1459036a8b7181c32154598a8a0c8a93ed27d0fe60dea8fbd1f701a1515e29e945684b31b3412c54578a86416aa2ac6d30d1518ae36382590fb61f7440d88070c56514e34d85a0a8a3383c11a8e1aa6574cac764544f8bc23262a26c60708514af61cf92bca89715f4056918ea8930cec8f194478a2e1aeaa22d2f50a8d3ea62188fa8a8871b6c25c54418a522b7aa1fc1b503f150f60cd93fc882b102c20a8404a877018419e543383360ba2902c5290afa50cc90253cb8d8e4f2a085c57f2302042c0f8475389420b5c2bf875303e13ea62bd86c70a521684402880b0f723ea2a1cd1f7019d3ea63d48fa8a86f15ec9fe54358a564a42a19d3010b4118be144862ea86315741c2542f8d421aac32353a5a74a40a29e6c6c727994c9e09391bf203e4c8c993542d853640a2a15c5eb193145f6365819f1fd610cc8be51478a7e14e482d410b8f521d42028c0511a010416367914705c90016085800502094a6e366929a8b330dc42bd86c10ad211b432a859910161dcc3d48445285305bc1d44f5b81c2037c7ad54278d9a1b0c5e854058a5a1672938c4f324e13fbe0798fee979b1b245e643e58c160f925e4c6c717914d6e305935aa2ab15fc8aa5229807248a29b0c66126c14cde3099336a647146c99151b5894246d25c9d4051726509c5d94b9384fa0a245c9542785022e2a9e8d3d1269149261d99248a84b3cd40ec8ebea847266c50e828913e5508601e8e1ca83f409418452dda5ba0c32965d2cb183150764508899085e224a285c50b09f2152a0f1c1e30e7e1de2a0dc55b070901fe00d802300fd506619891bea82f060c22f54158fa21e1aa09c09308aa)) (q (ReplayFast.packedGroup 6 0x103c72e40b19d060c04a79935f0d660c0c182842503160ee40c186ab08c6134416a8119235e07a423280b10dda059a058cedf29e602c4180935f0d660c0c182842503160ee40c186ab08c6225c448889f225e123c45340b1860253cc9af86b306060c14212818b0772060c355846309a20b5408c81e908ca09fc05a83c9112e2244423819505fe0c0c1b88e23025a127417a80b10f9a1be40578846816b07a4a79827f06024d7c3598303060a10940c583b903061aac23184d105aa04648d784650dd902c609681b30fc2110434b80e9243e46d43db80b1016a004a376c1b305ea0bfc181889b1146225c44892830d92066409683711b9a388c3eb87c50dea110405880b501d21bb490f427f9dbe059e180935f0d660c0c182842503160ee40c186ab08c6134416a85f9235e119444d88611146225c44892830d9212541b888a70caa059c3be87eb0afe21ac940819f04fe0b9a76fc49110c13b4e8a984969d0700bc012802b003a53aa73fc30106060c147e7840f1f811d6e7d7840f1f4d1566232915c89c70dc483244d186020c14215887283d30bfc182875b045e07a48d790b309a21a2420444d189c6134417f83050bee102226fc6090c8d054e0cb812d02a5136632a86c50cf507a63ad84e309a2137c26c8edf1126138c117802f04560a7478d83ff1d06009417f801d06020c0c73f8f011e223b3c710803f011a0e4c2ac81e90e961c3c3c5809f0616031c1a2807d23593a0e17f8303060a103c7828e831e3a389476983470726422c3c04f1b89c608bc017822b053a0c148bb8f1b081e3cc278dc3011e3545de8c182ff06020c0c7808f111d9e45dc710518385fe0c0c182840f1e0a3c747128ed322ef13d48c1908ba1161e0a76fcedf29e542ce017801d29f11d6e859816322ee1d6ca79c4df09b2134427188928eb742cc3ad816327c2092c12291af1db6228c3118eeca2ef007476f824525b53b8e30491fc9dbf0c1476f840f1dc542ce3ad90b2a11345dc8fa475b87fe21bc12382ff1dba53f476f875b1cf20d1c1818e1b1dc2331c84494f29dbf0c0476f54fd860a3b8aa7dc1890d7553e60b18116a9e3182413654d9a0261e0c8c15481a3f617da845c4e9211551ae0ed8ebea81710243448404a7c300bc00e8116a79b13cc2b69025102d223644682ff06064d567838f1f0726389a98ec46726b14c1e0b18408a003067480084b0a5ef1b1c057857b0a5643da973c26303a54a0e2508890a37b138c26882ff060a10148de8402a50307ec43f524f805e0bfc00e8305080a100c2f781168f4b44e43d287e0a44f1b7c88851bd822617da8ddc433279946be303935ea2df1c6406650038136400a8a0c1392379053e061814ea19f182413690cf024543862a294989ef315a48834f739ee62c4a792d2fd1e493dde1448a009eeb0a149864f73949a433458c4f7188ee06648a04e239c4600f47814f6fa8d63c3a7b6c60923fd086626682189ed71acc352864a9ed34f8478684eb1e153d9e79a86211e713d969838fe09ec71b74a784f618d46109a7afd40b13453d76414803d235d3b9e30482729d93111c24b4e9b892e111c2044e998496045a176c03d09de141c1764e979df6187c77f4e95824e0d0a749caf704fe2b9a748c1eb26453a3e715814d1d11346e01f839d1a360c326e7c607084d37360cc846b09613726a63945a9b8f43840024dc58c264d526e1d24f24551dae10791c30ed646ea3b0c04d0ec13706941922699570bac10547f583f2082a3b0c1d700f114d63fa8534879b0f3410483ca889b1574226838a8e4f52043c945d781220ec41c3454789ae133c2a344c9889a50c2263c5a90a9d040e1cf8edd0742131c26485d7020639e22ebd03d07fa13e47bb44c98992040c1d087270bae0ff41a68f728e4f13ac74b83fb07de3a6c74a8e93069a00422ebc4eb08020ff41fb8f791ee600447b744c786ce0d1426481030742131c74c8e971d2a13ac2eb8e9300220fec74d45d782060e841f78e96898f0d9c1a284c9074210041fe8f791eee3dcc278801107ee3dba008c40f0a0a0be430f85b1098e0044006832d0f261e3c37987ff0fe21f9497385d68993040c1cc83a109920d6c39344c9899205cc393ce8f07fa3d82264cf6907fa3a420b9d26d075a0c6400a801719560cfa081c3990206005c0b984c90e4e0c6427c8f6324da3daa393c36706b63d8a264c3a10732040c00b817309920f54393834506d20d6c6e194ff1ebd1c9e1cc8103002e05cc18c8ee124da3b7a264c4c9063254041f78f5d24da3d9a264c4c907de53ea264c35b1eb9131e2d8850509e2103c30f83df0f5e1eb4374880f250105ce0b984f129b20fbc17c8ee31dca03842d8840f012e0f7c6d48ec90f6640340d88557099214147744173a9b20fbc1fd81031eea3dc404b8dcf06d24c72081c3a102060fbc77341039dc63b940b98761099a13541cc83a11b82040c18c8015012e371419f83ad1ed20fec7b6409781c20bf401d804f069e025a081c0e105fa00ec1a2835b1b8a013c04bc40f1b8e131c261832d0f2e1c9c38280130206025c03a4dc59ec20fec7b24dc182e603843b0803b073216c46e28dc09b8f038401d804f081e0f7ca7e87b69b833b7c76481b1011637026e2c4cd09aa0d6c18c8ee1002a0eb419f4dc185fa013c20780130f6e0f7a0b9c3a10ec2) (q (ReplayFast.packedGroup 6 0x215c9c9808b28ee0c6425c86430d060ffc1f883a9059e3fb414e86e7245639f43a58f5b0e1e1bc45c488410ad2210a0a4c8bd05d621ec45e82eb026207ac44e820b221a06d40db8dc504ea04c416b84e509a6138426d829b11f23b9c30482e30232060c0bd87790efa1d7c38c886d11262264422849f2092457421680ad22e21194441817708c605242e6885f222608fa44ec209113a22f413a82eb11f20b8c3bd88070262059c28f852d110622f413a82eb11f20b8c3be87a901ae23ea484c083059d23ee0168023005206d400d885727d20efca75813107420e6441a918111f524168248905121249ec2959452a21b3f0445e50c58262026c8b848bd826206ec86288c5117a213c88a828311960b0410382c3115244344695115a18a04c40dd88bd109e06d488a93e3226222a470e809b119d44c6098884f015a0b0416688cb016a236288ac131037616a4427813103d6082c46982c1058622a4886c8d90aa2233a45ed0c5026206ec10288cb118a0a0c0da909d040a232c10488d30d9e0b943bd8807026215f445e50d9836a4272862c1b7036a53c446d90b38412538484ec0d727c9236e0db81b50036008c03d93e509a653c446d508b836a41969ea8da69f830bac1484faf83b23b527d6d4732511087e2db821e9e63181c1914f1d830e53ea773c1b7036a3b9a78dc19b05cd21ce144887289c711b427141678afa059a788c39329353b7e32f93b29d07066ca3a4e7f815e44da069c51701a539760cf94d69ca7180ca274e4d8da2509a0b9c35b02e502fe00e81eb026202fa711c199218935ce14293089adf066c38987170e9e1dec411869105cd34de3be871922e12436304942a921717cc95249038afa4ff23f0c46b0fc12406455847711cd23fe3be82e290931b14a19913d109123f60f687e891f34f1c43d48978412134c26d83c70a9521a6011801b112d04c643481fd02612396a128ef691c706d4a6188dd83ae3afa46dc4db0b52152246bc52b0b41230e0da82eb27c9230627281b709a613840da84db1b8a2304145941c918306dc0da8dc509ca134c27084db29e2507245dc5eb0c91229e74582311dd504c60988869114e22ec1e848bd8a3e168245dc1ff10d122de05791f6916b067c883465183361b3c32848b3815e21da458c19b273122be951852d121521762f7829090b70a242958652826321a444481ff02612166038887690af06d4425d3ed1b1904c60fd81fd02611f960c581f88df347ec14d43a989ca134ca40413189c2229c014838909a606d400d8131059a0b1c44e91fb0922538405083a906320da414d93e4875322f442588b70fca2142098c4e100520e24098885b11fa23a445980af0336026c067914d0e261a4436287a3121a0ea445d8371120504c62708029071204c445d86f910ae217442488530af615a48a446f98df222bc45a88ab0ad221460cd94368df3026c0ca86f90af602bc8d0908d11d91be647f87b511c504c609882bb0df222c404d8195118223fc47c920911c51be642b885d10b244bc42441319186215c42c884910a6214423786f9026244aa461c8b10136065446088f911c6236c23786cf279d23062bd80af2342033c47291890e2522c645788b1115615ec057837103364b2489548bb8dae121432f80a108b60fd434548a781861644a1f48a3805a008c014801b29d5227e1b887a4913715ec9e24897878a01f2448c465244d223623a915c910b1b84820475b82821d6a43fc58b03f121de36591f690e714ac430486f834a4432435c4630c9218241484865803a17ac3559457193121860cf857b0ca5211e5fe8a8d08e22fca3f2c8bb118215a446147cd8c0a14723e3cb6d106a2d6a3e2c6c524e60b923dbc49708291d8e23b88348ebb14249f7475b836e19a415746f9832e065442946eda29e0b8a329c6cf251d19466b7939889a313d418744ad86a23dea231c6d9248911066e983491bb910ae1a583571f150f66369911487931f2c8ac8822861718241384305807234da180c6530ca21f9217fc6c909590b167be8e42857b0b4c363857b0f8d095e18f83d9213902c63d6921e805f1b1c902402b833a4362012c7a90ee60dc4a149130803b223401782ff003a0c140588403080a03fc015830501620bfc0128405235e044c8de8025235e0c04182842b01620bfc20182bd0b9a095c162909084af0c041828025084a4d7c08c85f9235e10ac1e488d713a62374107830b04ad0f261808305004a109408c842b10e621bc43b820f25da0c2e3b1875d1ae50096058830b004a24041e4849323f246f21e4c0b1005e0bfc00e830508061014015c251022d009605883c9249e0f2405882ff060a226c0128403080a17cc9f040258162348c43f802f004a00ac00e88a3114e21842188885078a0f1c44f88470f6a53aa1e4c0b10792226c24991bc879347ec44d430b81620bfc18284030b9a53cc185924f0bd617bc8a088a710de225c160887f24ee0a0c432430b885e228a181cfc5081e03a42db948507bd0bd61e583d304ff02f41dc41e988764a5c18540b58d8a47da058c0b1016a3a0a0b3c6cf0b4102d617f8301060a059c05a81e9073209fc726416786020c140b38e7f072639942078e5a84ff103c72541e985fe0c0418183050eb502d61cf83910169059e17f8301060a3ec42078fac816b0c0418183051ca6) (ReplayFast.packedGroup 6 0x484212486989ee18fc68e461b8ef6201c360857d228a483c30d85a090c711cc8ae485f8c0e191a42cc65508e21f1242bd45b0d424b5a42ac6cd0b411d56238875490a7404491e484f87c6109230dc5650afa067437880ad0d9a126c16b877d0eea1f7c38c874f04b212c406880cf20fe07c4338803506b2076c04585070fd2186c8af4079a24601e4695484d8046218a424c3471cb121168ab84e2908715f4329484180ca478241fc5430a7a06b241cc09b20a91ffe36085d5050a19e48b0927a8ffb04d40b24691819e1a448c387128a8b1514435475b87c64744244936a8eab04b4879932f26611d26096819908891cf60ce90ec820f108c8df860b04510006000800d020d1c3e925832a8e1b0aac167402588da15ec01246ff8d8215a48e640a3890612e40bd91d080f30344067804f006a023403c86ff01451bc62398f788dcb00dc03c45138a26511a330c2832195007600e8dc88bbb0074a6345d3803a52ea2e2c01d0cc115ce00e94b28a030074a52413d803a04f2273c01d28c504d600e813489cb00748a344e1803a517a262c01d1ca90a7e00e8d628527007484b423d803a430a10fc01d20e9085e00e905a842b007428041ed803a3ff20dfc01d1ff506f600e8ffe8063007401841ad803a139a0a4c46d0af615a43608655004a20bc33b407f9396274a03ed4511c5d00b62e2844907d900a62b986750e1a1c443ff87fd0bba131441b402380fa008c12a8029049a3f02014c02304aa01f401482c71f8100a603e807f005200b40da801b1d3239d2059d25924c64ad2014c02300fa01fc10b80b305920ad4014807d05d609d403f81b510f621d4452885f227a1de43ba873f0ece47d406f85b31d7e07840ef88390ed102ce12a8fc0805306d47634023804601fc0f64023836a01fc70b814900fa01fc0de8fc11dce06d40db8dc505d606fc0148023036e06d47598e7501be02cc90981b5036e3acc75884e5005a0a743ad922b07da1d2475e873d043d02ce0da8e7500763ac40a2928707f64af475b402380fa00a431f85cd1f823b9c08c81b505d601fc016801b01fe045c1ff83f908021be40a28023007a3ada011c07d05d623e413a82150742008c171887a804701f413a807f0046006c3bc877d0ebe08f4059919f211502ce09882d7035a06d404592bd1b8648b46888f5304220a7c38382fd016605da10ac07f036a3d2495e8f08805301fc01681b50036085c10a8117059a058c45280290cea3b02014c02d004600a40da801b1eae0e84a754217836a3b1c0db81b5262d08560da8e74837f052403e807f10da06f630b81b7036a08bc125824d03da06f47594149829222820dece751d8e037c2d984f10ea9052603e82eb04ea01fc0da814911960a4c36582e5049a1de439f81e103be3b1c30f946a829301fc01181b5003605240df807b037a230475f41ed836a3b120dec07d05d604c40f5820b036a16a41e083c510ae06f49f441bfa03201f20dec07f09a600a427081b500360e2418c81bd07320e7c7a841bd80fa0bac13a813110aa02b40de4149841201f4175827500fe04c414d887b0ba61b2c17287750e9e43ec1e1888e80fb06d403e90b300fa01fc0da8eb5029206fc450828910f60afc46d88c4837f01f403f81b51d6a052414388db11a9052613c828104fa274c15f88ea80fb06d40db94f110e201fc0da8eb500fa09e413e8149040a232416482c711da06d484e8205115604c410488e90afa147c44b89012536239a0a4c84d057e214a03ec07f036e008c0da801b018e052413c81ed1d623acc762821500fa0dac1b48363284a3b0c75b81bf1d7108560da807f1d62022c76281b71d66031c09881eb035a4f946d2870f0b5201ac036836106ce082c4718eb920da0afc15882f924e2231c3c182150dc907b603f81b51c2d06fe28282f924e21e0c2748d2f042e48aa0a4c07f036a3ad203fc07f056a01fc0a482c9114905260a482070292082403f813103760b1c0df86f1119622a442788490efa1c6486288ce837f21ec450807f0292082416388490eea06dc0da81bf1b8a217c362876702620b5c27284d309c2136c4498875093e17f432b88fd22d106fe09881bb10e105260a4807f026207ac15f820b037e04c40dd81ed04ea0a641e385d39182241443d41ed8de221c20dfc13103d601fc15f820b058e0b240dd84d309b606fc2a488970de2234446588d9228a22a20dfc13103d601fc15f90d9041505260a4870f00fe04c40dd81eb036e008c0da84db05920b1c15f820b01ae4f949f4908b10ae092c126808b1fda07b446588df1b8a0a2c1a081be83db04c484581ed036a4f94126824b03762104145802309b606d40db81310376422c0f688411b8a0d040df88f311ea22b4295911e837f422c2ab8131037e06dc4578ee91e863a2478b883f114a22842d985d301be4fba420c8cd11524de446941498e1e01fc0da814927ca230c163820904ea21ec8a782e30efa1c640988845110601c43e5470f89a6136c80446f1836e06d414594f08293008c00d820900f901fe01181b5029222f4175807f026207ac10583c510d200b4269802909c2006c2d483c106320e249f492fd29d506f642a88e111de216447b407f8292225c0d38209018e128c0da81b7221a22f41758131037a07ac26981ad00360a6c30486db078e01fc1e193e92116))))) (q (q (q (ReplayFast.packedGroup 6 0x34344608535194a41bc1b28cdc8a6b230421c805127a60d9c66e435f88721a9c35a8643030233ec1f88d0100a20fec66e8cef06be13bc86f443f8872014435386b5087e23ac32185ef1389126614789f0887f128c25492408873128c254834506b24904680432583020fbc67d420189ea23ea0c7c0510ec21bec380878f0e46231466388bd196d062630f93d280a310e4028843f19ea063c1008189009234346718c5f259e329401b83251a024b4444781db06b2187c8504325a99e10220c4c201031e33d421f8051094e12a46868ce318be4b3c652907311e60cf427f8d01068a223c0ed861f0a6a0622100c18f045e060467d80ff02c6180424c8ce2831f33d421c8051030233ec68688c119de103c1928cdd031e1e4c3d983df01c20ff4652418f99ea10fc62f834f087233bc1008cd3031e08bc46292f319910c9667a843f18be0d3c21c8cef081e080466980511a1a23040c7822f030233ec91487830f1e1eb4462901d267233246808ca5064a058c30045b7918e340224ccc8311e64ba221fc43f0872014424c8409201a31f224cc201045e060467d816300824b6c669443f8872014407f843f201a102221fc6a700a21ad4321818f045e4062028c18f045e060467d83f10d1210fc24c80e70b6e21a4680805119de33d466e803f09de0c3c3c1878d0f1e1c144628ce325de06263578c5f03121b922dbc20119a512660c08cfb07f60d140c784a3094e33d4469834506a6233a21fc18119f61a241ff818f040208bc63e88691951039e0c083fb19f5038e62785b1030212649678a31009e3f141ef8329086e01d430e80e301ce02bc0ce8d0e8873060467d83d507e20fcc461418f831e335a1afc18119f60ffc63e4201831e335c10080ff041a06cc0c08cfb0872340421f83f100a233d467785b711da0d7c62f86af009a0d6437287050f1a209c1fd8cdc86bf338c0c08cfb07e233bc17e92d1094e12a41af89eb19ba0d1401f84ef061e1e0c39b88ab1a0d23b61a688ec887303fc1068438904b249c491842f12550806106818f040232bc63e8439919210fa100c18119f60ffc21c8d0d02c60fcc1178cef19ea320c1fe8cdd09ea00f430088f30402338a300c015236d0d960c083fd19f508061a390f50c49063e67a818119f623d41f8818f11fa28c425481d903ae34046778c5f081e0d94671418f91fa09e413a818f094e1ad410081b904e22772100c8f50b9a23f4141818119f6128c25384a509521a245168a2b144227dc51986550d8619ec41788250fbe1d3c30090fb124608044db48f5939623d44808041045e241496d4a3199de103c96749058302058c67d490191fa317c0eb92cf030233ec4e583f319de0a1c13a86a7094e1ad467a8647146123f648089cb030233ec68688fd259e0fcc67782750d4e129c35a8cf50c8e103c3118b1e91eb23d4669490191fa060467d83f1094e33d467792cf081e267a47ec2750d6a063c0dc827111fa060467d89cb0d120fc41178cf519de32941188cd30b7e08a401083fb19ba240427b88f31a3a338c30b8904920323f465289cb045e09d435a818f037209c41188cd30b7e089c353864b1201272e6868237194923f613a86b511fa1a9c32382750d6a063c0dc827111fa23d41178cd312024702482c347118a15547e2490185623fca47ec18107fe33ea47dc23521a5070680987ad038123e647c803f0072316247cccb3006e319247bccef198e3292479c4a7095223ca47ac2331a1923ce287834291df035c98148ed881e2314928921e91d7128c2538fc291d3082404048e78bde191a471c999050627c2470c041022d237e15782ce91b714442a548d9a5a249fa46ac14d1a350e36958838c91a7340431f8fc291a318fc26348cfa5d6129c2548d451a760d644f58c64919b11a452948cb807e371a464c63f1a2d231e46288bd19c5231620786fc91871294253843f20d233ba45ec4a70952143c45e48c18b6216cc44e8cee917b0d8419d48ab8aae333a090c5b3024122769538cd29127009c1f648818a5214b452c46af83b6317a0c0c6af059a12940c0873111851abe44084650d5e1a9c460889c9103230c0c084a3094a22ac44e82c3115e4b2c46188bd1126231444048ab918622f40c084a505820b34454929f255222ac462c42f1ee9230e0c084a3143123062f5868a917b0b24163889c915f4e4453b48ada9d227ca455d1ef184d22a65d684691769229658c846916211cc63988a16913b060425184a5112e308460a84711535225e44b8aa108d22a6244bc46b08ee306a449c181094612945bb443f994a10fc6864189809a013c9674181895212940c0838503110c460278310911f13b468646b98b6216cc6a092a71a51060635c86af0302157a0c4c18919360e5c6b5418987420e546484181899a135425284a925660e1c4478017003e0c648398345030206241d08c8f193e325427883671a02004464b4189911e119464d836725d203fc2034181911e11940c08189080205944498d85198a35e464d8d5d081e0534628489388ca06240c081650946129c1d08c8f192e325420788811459223e4478d4d0742322a447c39b073a326a440c88118a121d612694c090e3005c83c486d88e620d2435d323237d1bbe513842f14410c4620780e1086e1eec3c787ad24a9048627a839b0cea1bbc1884107820e) (ReplayFast.packedGroup 6 0x181c0944c35986a46045ac4d13943e27a40b689da9a232e749868bda9a1f10cc4ff4d0d971e09ba463c9a3118e267a683cb8f04e534062ae83b899f7157c0d643e987d2125a331c6670cc620fa4eec5110f7a277267ac017087118c636386308d931b2435f8c4899df13d49de8f448d4f13dc34086a699d316e42e0840899c71acc352864699bb143ca374c8b85b6104c21f8c8a99a71aac6694cd789c2190a669c55f171d333e3349324827704ec0c880f3055d33262c085dd26e9331e73486211cd933160288340996f1ef40e64cb38342059260dc683183532be77f8edb046a39ea64acc9527f20d5c9e14ca995e24c345824ca582b6028264fce031f6a0d5c7f04c9b8da6176a64bc4a503a532567258e5106a2364a648c2630825323e0d5829904c20642083d03b020d03f607e80309917198c0d64c83a30a183c0d64c7d88ee2992347ce850d1e3ce2424c8491c960d34728484986a62122632cc651e020d347854c6586a60d1c78b4c5f8666147262cd3a11b3131461de80c0989f47ac7b24c439c8e38f41ca8e4298371a1c2094c119c82187c7224bb7a71e3aaa5d6ce111c2a0e44709433f8a260cfa5c7c6110c1a06b25bfc1eb0262163c2c585dd26a52dde2ae841296eb0fec3244b6994c62dc45b7934716d12c7e31b863d08252ade6d98f3506ae3c1a550c359069a365254ccf0f0c3e3c2a084d0d10211296699a930f1bd60d246fa4a319c120d346fa4a2d8a3a085a515c0d306d927ae28c92e693bb074c09a81ed0321272e35586a10c89241e0948190920b402c9614901a1322e2209bc1a1026e059247ec185031603f247dc6d311f3085c34548f787ea109247ac13d08bd23ce2e2845a91d718fc2a6829b05321434a0348d9837a10922aac5550869234e3e08434919f177410148c7885a2662461c5b7045123062d29370917b18fc126904483c7078c173471d8b8a11820e0c0e1029a00ec0e0871d021122ae81b85a320d1227670e8ef9112f053473d488f88ee11a454548698c8e180c1144841a38e473a0dfc48b037d209e1bf8665295e0ee2408c6a30971203e36b848509711f0e05f81f88f7b018c02f81908f2b081414c40fb81f6172493a476989ea438a3abc1bd02224a1a397c389070e157422f47238c0e192a380c0af033a1c5c40391b310a9014602888408dcb01448d3451380a2144a35dc0511d591ae602894c48d6b01449a046af80a24642353c0512889170602885c08b7301442dc461d80a251222edc05128ed170e02892f48b6f01442e144a980a2464a07ac05101e9129e02890a283ef01440fb44a580a24292251c05120e1087e028821e893301443ca443f80a2410a10ac051042910e6028875681d70144075441380a21aea0c8c05103210f7e0cb94b1218d0c9602885c12609080e2708646831f0144420833e83032adc44b40e3807639ea058c4ef061d014667a80b111de080c0c7840f030233ec0288c7d25d20fcc64a405181c6080c1a3818f081e0c9468080511a1a187c1ef4325830233ec1f88cee840702c49778ce2831f063c1018ce9095212941c3801f002e467c058431f8376042a0c7c05103021a9c25184a70d6a12a45bf8c2b031e17bc3238275051e20d45db42038946129c1018d27040601442538b7501621a9c35a85ef11de190a101c4a7094a0dc451540e38406038a0c7c4a3094e12a40c78c2a80230d3430f84ed081e004460842038162128c254836925a5038e6a280e301620d1487f40e7868a131a071c0e30d4e128c25386b501ce3f0c323831f064a1a9c07186b5094e128c0738fc30c8602c4323831f051643e46899027010212a44f58d3b094a2fc45c78b05081e06ec6a08b4907da080c1afc4d7099e152a192c275030220d424c431f80a22712073c0e7094612a451280e701c6353c35c80b100a21a9c25186b5094a12a41b583631a02190c69d84ed0c3e241c18f8c430aa60dcc1c28d3c863f0be42ed880f102a1cdc3e1831f0869039e07180b10d4e1ad4073836b0c85039e058836b01cd063e25384a90ddd039e0718d4f0d7201442548d0109da187c2ed88110dd2236451380e31a9e340430f80b101ce035c49540e7816201a40c080af0e79038e0738cdc8163060467d80e3194a0ffc0718ca518be33d421c80b100a2060467d8d0d1182188c1fe906f19b9038e62f8cf50872060467d80ff01c6063c1f892a70c3a34320c7cc5f016233d4071835f1a02337401b80ff0872014467788f701c2437c0c7871d097e28c439740e398be00dc67a8439016201440c08cfb064a33bc663871d0e3e1e3c3d6864d0f7a1d84071870087bf23049e9435f80a2060467d8cdd09de0d5c86f8cef07e24a9c686820119a502c667a8c5f07be060467d870119ae10e41ef843f06be1abc05886e500a2060467d88f91a1a329466e83f10486104c6778a3111ee42d438e84ef0f1e16da058c18119f602c4380c3fb1a1902c61af86af00a2060467d86e511f234341f8824319de23dc66980b10e391b961278d0c8d5f014425184a700fd0f7e66b843f06be014425184a700fe335c12588c10d5e17342048051194a33bc01b80e111ee1c7439287ad102a0f7c3b4840f19c6533c680461d8c3a334a357c18119f60fcc1f78439113a1876652820119b914d6175829886cb133c2a4435f8c2e0d7c31f843900a2)) (q (ReplayFast.packedGroup 6 0x4d4c1b18369215221c4853820b077a16aca4c82c919d2112c86181ab2382129c06250a781ae07fc1e880c3029e429ca7a42fb9e163b347818eb70a0e0bea8d7c63d0b72484a226c20b07a2053c1d7844d163d42ee90091ae817f035c85488ef0082093c85d80bf26a607e2902cba50a562e8a8e6d28704e50d069028340a38310248e0849721164732920c07b00b642a405f884d052607e291ec1f5217633a291bd291142548ce05f887e945b3464516413d827a3fea913c5691401487e1648496a14f1354853887ea42719ac58f4da59b4a13047a8520f84ba0a9c0c85205a10a144a8f8c5e7035947be4fb842f13fd47860b0815b0321112e205844b081147361f18906a38f171422f51c18bde102a8dec6b319a5436e26590daa30b274c8c28990a36f08ac9b686aea0e703cc83950339f2e40cc7bf51778b0614728b3c6db29dd3df614d82910db63dee304864294cb29a45378a6714da16645324ed9932609dc4cb4e3d82723dea1c7d32b1db10b167be82c522ee0e3c71e5137a26e459a7bdc48b19652ede7bd939c975b2eb45db8399073e3a828dac1cb0f99295e7088a569dc33a0479382351dc1469e8d389c6a323238c1c251478e2253da5b6cb6d261a2d6a688d1911a213846204840b29ea111c95840f781ee03cc70882269a03274c6808ad70a562dba680c52f2881278e8a393d7162a14a458b444b88960fb2470c8e30715172613c89e282b3415c38d91ec80b3010403d805700b242a447090bb109a0a449268609263605642f685e3053e2afc6808b1e82b3513427e93530c861f341dc8159080617241f6837f26b946be96382cea3530a0c13c89d6a34f0a0c4f94b77a6da16e2471c55b16ed1ae647189c483ef1ae498a81f69a8b38546a2519399360a4264bc5db192d46467ff8bdaa31303bc9dd5187a6a61b6c3248c190bb60a428c2c2811381460e9268b1ea2ef3df471c4f7b9ef63e0c1a38f8a9ef70d341a98f7aa2d311d454951378a5e44dc5e75167a26e2be28b1c69722cd45860be83b893cb09f44f2515fa6fe0e241c38665163d456636d83d08ee31dc45745157934a539451f514989aa13342a551139ffe286272ac03d1ca9306635586a10c852a768898a9c8ebb155c3ae4a9f98322a7a1b2c4d706c941c601684a29ecb41c44cd4abf909a01ec7b281ac94af053c1e8488191022afc2978a56a28f2bfc5ef852b17b9450675d8998a26f14b42948afaa19b2a745d88c1d219a309254fca9d0a562a7a898d085094942a600c90a8a22b102c204848307d93066889852b184e2ecc3aa8c18a22730945d88755182d443627792c1061d1d262358748a1eb0e7c87a46ff88da1bfa885c6cf2215209e01e92bc8d931b1c36440d38b12209a032c06501a512960dc84a4a213146420950f98072533287ac557279943ce06b8f72916b15ec45a50ed8d8e4422871c6c724cd1cd623a929a8cff1afc33f42fb85f61cd286fc613264d4366062819099f7213467d50d184a643169198408a1871024205848b07d91d664fd89cf0506268a10ed2650eb20872859cbb508ee29da0f6c26f0fda07b26c2cd851345429666782ce9a1b34340da826aa1470e141c384d52143007c0e85099851226f284bc289144d422e24b844b08113f4e7e98fe2a0ff27e44f389fb135e4c744fa5079857640dca0548a1869e3dea44cc5c1084d220e45088990866220a689cd131439281e50389faa0eb2c4c9868af2a0e703dc0c84eb99d725022838c9f304fa276a0c0c1811cd92b9636c864482db2b6458c8ae515da05b458b506f9ba20e7c6ef505b87323e3a82acc1f261a2eca822c1970d8a458a821ce2707323c7a81dc6c525562072813c6bf0baa18b25b2c49707e62d862e285ca96bf114424b44e396be2d745b284e316c133ee11e8cfa9a1f343c4f85013a022365c1c88d9ea0230e7c1c98dfa805b00b4205500b88e611d45414fff940610b450a4c839906104a7fec4e509453fee04983869fe71ef40e84fc59d36102a7dac2a904821aba7bcc2830512274a7bad32327c93dce6d9946b1e693d9602d87cc9eb71d3c87d4f578d960b927a9c1d519aa075c62d4f5189e6507c2b64f4ba0da37427a4c1b9039e12960ea84a49d7b4a2c75e4633a646143c31983409dcf4a1c0888eb29d7b4c8c8f8833a994b418c652486b90d63712664c58319913aee4f88289141d223e7a581db1ba1211e423888f152611ac5fb4eb996162c1423b8a4a9d67060c04a81ec94a7119c23a8a529cd311cc7344ead8d7e17f43a9c0b70ea53aae27792e30a61241e25389069d331cc450c41bb837643ea742c6cb279d39b6591846f14a939a623c8a549b4b13bc6d24e55807e383a70ace1505060a1c4ff4e159c2a274a62fc60f18bd394698384969c8f076475b4e158512270a709cf7315e5384616d81909c0717aca2a4df581d603d42044dc989aa0d0a6e3cebb1b61370e1238d1c9b4b46a42984d9984ca04a23aec2f90eb93616a0889fa9af32bc48248b0495c72b5c578827715c5353e36c86430d6e353a6b5c4fb0631358e595904915f93576589904915e5353e36c86432932353a15bc40b056e3a6a6a7c6ab0c393536a6f8fc29a8b26444cb8d41850a269a69ecf3503ba36ca69dc1cf246e0732694cbdb17c22a1423b8bdb22ba2e72016c02d0811185628686149a37) (ReplayFast.packedGroup 6 0x266215bc6d90b52192c30386490412231c4cb836d077a17ac4cd831b135221b4362893d159e2c6c78d937322a9043e10382b7104208242d4810f078a1b7c82093e51222508c8a083c10a2e32541f2c09b12ed0ade08786df208216a41e2820703fe16549f282ed041208b44cd8b0915e224e45648a4b01361b2c69b8f1a821f16a40ff8207021e0adc1f2882122824f646f28517075a4d54a1143e59b7e353441042b78b520d14087820703fe16547b493e510420954a6f8f5f1e6a0adc29985071d7d0ade3f890051d7e07146d9410f8b52043c9f293d91ded08b61168f8306b23742116c35306aa37720c0cb1315e62934588846b1069043e2d481ff021e537c669410f8b5208b427e822d0b520ef42d5836d068a16549f2810f13360604050840319123d42087c22d021e16a41de85ab06da0d142ca93e513360bb499f8c891ebe3d4415b8409212e3b7c24a83870bae33d215bc5a9077a16ac2d3836d03fe0824426833518be425c3ea841319063d445158e51089e0e0c86c422d8b524f944cd822d027b04f477e839b1df108b69f283450b2a0ffc9cd87851ddd06064cd8f5f206504f67c28f81074238e208ac51319f5043e2d4836d068a0ef4718810f022a100c2d5859527ca266c6448f510141045608785a90b4e0d147188c5f06da16ac9f2899b04a217cc2f385f5045e213420283e307ce106c645822d058e3b640c08f80821f16a409e84fd027a16a42d38e3118be0db419a85ab109a4f944cd82b7021e045408980311e9e182c1f282c916ca06342db4f4f835a4cfc1c1921e856f434499f82b9056d04f62d485a71c62317c2fa85e707fe0fc409e4e318b52334e9f28c119ebe3bda09ec5a927ca04f477b8f5f0d6e52d23c2ccd318220c3c3c286e90a66141c7a78e30827b21340d685a9077a16ac1b693e513363bdc7af8335212e04f4471933e827b07fc104884d14564cfc023813d032202440625097840e08240b081aa9e9b53c4569489990663d32280ccdd035a140444c503b92360a24495502ba12e27d276ecedd04663c3a576cdbb046636a2450cad915da293458c87291625118e23188a11ba109ee13d91849f33333c24b4ed99dfa39ec76d84f321a5177e8df85de96b72d6c5788ad7050a2c2269ac5ef15a71f3476c8ad29a4342644d74c8999b232246908d3521ea318a7aac4cb2079050e01081429ea30f8c20d91909e9f0e7c7a74f4d89064212789c3fb1a45279650089e513513c1688a936d06492c0e585912f16053c0e2528ff28a2f019c28b4de186b23782760c57b0de13ade2878cc496b73de45d2828716b5164e20985c30b2539260ed8f4e882b105477b4b8f971e09c228bd33706764a2c28b82709b7f4f6c75b8e491b7d363e2c88d8e91cf18244734eb783b2075c7004e4983ba075c7aa42ed9bb23e647bf8357205637647a68f991c823dfc0ed82ec9c8b34f477b4e339b660d447894d8f818607e24e0c9c11b1e07740eb8e329c231024205841b276d3146628836c8287007c0a187bc9b4b2e3c1364da38246427a687c1d71d81334e27784f31f45304601c803f1b452afe5068a9f8a56283a52bc4f70a91277e8df86f6938339146c881db1c6123b60a1805091a71e2430f88d291bb0a044ef45dfa65a10a22ecc5df097e1762429cc111c9120261cf8e1c818303041b6427b934e09ec4c947cda352270c13e89c08e6b15f439a47b78f7a44fa3a6d13f004253b237bcff7265a5132372c481076d17264cc8a0f050e2712240d01f1fee108c21285192659118e1aa83471ba5115e3048322889b1b642ed4125a9be073499181cf024a51ba20ac8dd1b650bee839822a8327343c4fd40bf850e172203dc0a5175501669cc82e71792311a019c03305ba0a4414c85ef00660b7414c80d70d6e0b7c0408463041500ce02c8d1700b20a6c12580590536035c0408363053246fc1b48345215221c4477827508120ad420583d5017e0f1488a84b7096a120c248848f1c22082c2d6923d02863da40f5807b0dca00cc792830f13361e0c54f84e91e46202476a40bf81ae02041b18059053246fc8548369005a0a6c438884d11de384405f85a70b56104c9a18cd2817f295c105407b9ed20bea02cc0d701020d8c42688ef00b20f148fd820b16fe01ec2f785eb23060a448da85dd0cce0b3a03dc0d701020f1410586db06d242a4477918728b6190c30180bf2229016606b808106c642a447780590c6e18f42f785e30bda0a4403d80412172490498d820b255e169c21f8abe80f7035c040836300b217bc14891bf06d242a443888ef089a082c1de915f1e4a01642f585ef01ae42a404083690c6e18f41b18291237e23bc438844d0416169c3db82cf068a185c2ca83bd22be460c7da931b00f600cc0628f690bda17344268da50dee0c243c187890f1e1f4c0c985dd228617142a9841507e23d447628f2f118a3c620c9c1450c9e185c13a84ff0f9a42148868261087a115c2458f3b1e460644240874d032640ec4f946f79b4a1bdc8a185c5082a0fc47828eb71dba3c044768f0a8def3da4842843d1e1a1bdc7668f0310a615b26d2cf371e6a369478347b7857240fc3db444d8bde0a442f6884d03fe2dfc8da844d2306171420a405981ae02041b18369215221c447790a7052215148df820b07a2016452b50a78516092c47780d70102))) (q (q (ReplayFast.packedGroup 6 0x18a47ef4ec39bda3b0a719ce331e8213c47a14e3389da13ac7a24b8594de11d45c24ded9c6637b2761ce331e693a9e60f90ed180d308e251854e9653308c2188c0e94fb2a3c23c8bfe814b08240528a7d1e692bee52a8acf15ee3e645934a7d94fa4c345e740a5995202945948af7164e3d5c57ac52928a502969fd930d15ea2bec89b80a4979f44dc9024a7d9d4e29f45e74ea78a5e14ac5fc4d63a3022d5a014c4f100512c1e0cb86528e07491483a8d63261a15a457c40019fda3d0476a8f171e863ba47618db70aae06c417c850909e216cc000873280e72c1c2b48b0a80031c943818073009e00047534e339c660d641a68dae95bf15a457e4add95b62b645708add15bd36566ca8ded9e2e0d3c6db4d95869a0d646f680551b29118660c846096072c045838a4b16062bfa898d131161611e45254f998afa447a53ec52d17f522be25588af08ea29f272ece5d1f3149165938b130ad22caa2a2c47108ee2c8a192c32526ae0fb208ac115040e151414d51dd9cba3e644fd51cba7d608b642583a127d1045612582c7040e00cc2d4836d0b56169c9268ce909fa0f14204840b059208b48ee8e9b005a04528a7c10b1449434e1cd83911d51378e6f58de30732364a62fc58318bd041e8df8106978f13bc18448a9915211cc5e34f99833a246a449c8930715230e86988c29d5b055c08b4bb3a29e25fa5d5cf99059d2e565da8bab17522e545d98b3b0cae3ab2615c49b093e12846154ac1a3962b046135241837a513291ec2c1058e0a6a68fc6a31a3d2e5e32b8655172d03f609a80fc97832f042368bae978f22a42338bc69733195c5cc4b619cd22d8452d51db9312476c4c55109839e503484291089583472c5608475189529ae239847914d51476209851d0b892d8623a8b2a87d3125c1f48b609a9b35346da521f89c2192c29e88ce91fb07e447e87c294fb29f42338a7aa427025c7c951c994560c2a7dac6a11f6943f636690fc8667183c1994f8589563e123c2c48b0f091c8e36d8722a3831194050425785fa095a380c57b0e0127760da89dc9dcf062c77348eb89ee23aa387c2f90e1d3eb67d69220a0f30b2483c46a78d0a1a9a7dac6ad1f69313e13a8c4ea36b0d842144ff59fea47d20dec183031606f2849c08b245a424c0f351a9802e4b7a8c3c111021a00c2623ca2b04dd108621081908c1b135c3068122979f311c9868bcea233119c51b4dd98d4637627bacf7506d942661b083b8968342645a0500388ea400a135c26d04d63e8635193ac9f3b3e847cb861f1f3929de83982248087010c6e343338666108a4aed37714ed24c64ae893108e22562886d119221a2a0a8c2c57b0afa26d28c1c1f304e545be0a7820a9da73b4c1675039a07226027c3cff7029e3e1a8afd31f02c944c64408479165944662378479178d44362368a7aa1eb0d6c8df4adda25e2b7286cc2a7059d43565a191811779129e0ae8157094d33de67b814d1941097e12f82a90825434e16d8224a1a328642198a1c8e1b0b3c16d870c85df0bbc37150b982860742386c1910e1a104a75ecdc51d7903c620180f107d910be4dc842f137903c6078840aa167291404d8acaa14f2ae423c8c48885f10bc4db5097807200fc6d0500ba01642ca846c7bd04c24362843c2191a0e0a5278dc5290b3a4c04318406185ba0cec75e861d25160cf426b80611e3526162188984924710c4491506f84ba097c78d8f1d032140ee18d8d2a81830eec0605039931210b44c24f87a6460734a06805f077135767c38d5ca06747245214f879cd2358a7c2c6c90d861b346264f81851e082a736c99b1a4e3dca529ca531cd9347e352851c87970f3c88b83ca9917347c6454f7f8afa04127a7c4d109ea43520dec09503793c6e0c882ad05f53b6689881d0876b089435d822720e60ed49b64b2f9b1e082a596cb2f16593846708939899071a8c6414ebf8a561672759c52b20a13a1609c845c99071aac3598c8281f303e4a094e739b763d0c0ed8ec69ca3026c0664b318aa22cc2718c57b2119384688c859c9bcf0a3c0194dd98d561acc35b8c8281ef03dc1144abb9b1a0774715497392e6026c55d4a4d8512262a2b6ca4d0ad936fe8438deb0742364a6a6c1dd1e7523b6524809b126d0d061a0801f004223b269bc6230c5239ca69ac5bf29e112b619d833d08831354935442b895a10ac2204d21a076244267ace8513292c262318dd916123dfa669c5f32071325601080c520e5322e1d8819099131b14a5e4bb7875a02825b2c39f1bcd2c261a58f8694b341bc6c844ad9f0612b46e84a4da04a0c32515c18b1d6523364cd89c7050e28723c2c3eb258d09ee0ca8926817f09ec05f91848bcf11dc466453393e227ec21689f68a2728cc51e842f1485106e50991551365043e20d810f0b5207fc10393230a2614cc2f38de52281179e29985a9021e07fc2899323024a081c20d81b9041245047e18a590782508c2f3860b933e10c44d345e7a07640ac690807121f6042c3a8839922dd14ce77b85a9021e07fc9918bb70a26049420d8fc30782280c77e933f1c3a428c1d084831df1144e36c8f6b211e176c7a4441b821e16a41b682ed83fe4c8a15bc5e50be206b2116c409083a3842087c22d021e1b642d48f6b211e176c32482071a6908b608785a9040e07fc2ca82ed27ca16a411682b7078a) (ReplayFast.packedGroup 6 0x1b2c3164d63a0ea053a68dc4f911b533a675290d31d460e547504c0b893e1274605424f849e0a52625d22d23165352604cffb02c92d4e2bd857d16a52ebe74b86290c463d0a5cbc29b172b3dec1484b5f8282333c7f7819081ef41bc07b4b2d8bb6346a594cfc7168a0d3c1aa8fa70732392a590c4b90dbe0f3a58ac5690b392bd657a88b086e30dc489141098b66037c0844b0d8d8215a48f64b07a7e61df438c87a92626033a44cc8991a4522ae1b092888707100c455906907064d72581c7ed04da16fc0d6459391c6164a53ec2d905ba2082528d1a7133528c6175803294533d346a249eb99c64d924f1c03d259a45ea4aec20500652206844913c8f7b4efc0b347719432067c4f945e7822205922a2c5e714aa2cac58e83e30a89179e2f3847708d62c841f18b248bcf294452d83e30bcd031624391108147120c1f180a309721aac9a7405780ae031239ccce922291c0e19b842885df0d5417744d395263f245424455a21a2572177c3471be5087613181ce83831ef44f540a594921dc457e407b862a011a000c2c70001010e5778b1b159e4d645914001848214d40fe886b00860efc1e3800109fa011c0fe8535057e0b24120827500f60db499181c1004602949f58e9b14563efa0e0c20913523d7c3818e6926aa3a6c7ee407ba70a08244cd8d27219a41542958baf261a01ea021c1fd0a6a0904435800103fa0afc164820901aa036402183c308160bbc6fa400183fa14d415f82c9056a090411782750412035406c8001078e0efc1ad90f5270a0704232849707de10f422a84d30e72087479b842f145e3dfc2be910713f5087613a845508ca082410e8a2f0ad214ac50088351895087612a8e270206087479447398e7243cc7f04739a70a09d41048881202610bc517857d0e71220610486e3270a09d4130826303222d7c78e8f350aea28bc39cc653244d134e1048d2720aa43347368bc90a56514c0dc82e5172911561048f5f045b1c0c79b41c1841207044cd89a91ebe39a43818fdc838308240528f3d1e664fac7148d27085e28bc0dc83990ad2042c51440a5a70a082456091d513f601643be877b0f52201c05281c10a56429a0e0c2091c0a28941b790ed1ac502961048d271d4e4332000c0d901aa0004435804384ea3f0c052400187863af4104886b00020bbc1f78483038208b402183190996133485c838505a7212c9f483991b8d010e00a80171db20e1c425804327d108b67f68209160e278c518822d0632005476c8d951ee508b61048c09172e031c26591df210642e4209906510963dcc2fc85571202284c4f98b2905a612842bd86c5202d07061048b0d160628c40148569135100a610489a480033af410481c10632005400b800100523cf49f58e2904c207440c884d518fa3cec79089e28053082401488811c0a0e2426a81d1045900a610480c713c600a413081d10322135463e8b2c805300a49f4400184122c3458a8017002a082406391311c0a0e2426a81d10001070675e82550412132c26684d3062e070407a8a7d1e0a11545968f331e7a38a479d89e30732040c75487391fa92cb61048b2d11023816702839707423f5a702ce61072a39c2596c209160e278c6048a311e6a19d47e6834f1c1529f61048b0d14fa2c567998f3d134a26642b48fb1165a381253ec4cb0412031c89880011fe611546fc8f35133228c41ca8fa8838309541048e371e0a31f40e08f3d1e763cac9f58e2913c642e4081843d0439070610481c11cde2206440847924962c5453e524b8a5e14b462641c18412031c4f1802903813c1610480c71fe64fac42593e90742278c0144e3784122c3471b8c7d1e0a3f6679e8e291e430e647904f05a26239be0e083a1072a398271bc255041206445158385087a3c1479e8f2b043a040c71b4e579b3639bc1a88e569e0b44c471583a11e8137d62418df51e093af69918ebc9f9f0f8c1be4fc988f211b45454fbfa37a09ca7d8c34f06b23f227d4c34f06b23efa757c1971385399634d92b8984f13e418c4c259cca3ec41c98fce981330246128c271f52304a5d1cba3151e2fd49048bfe83833f647eb8e7103823aba8cdc3951cbd43ce7388e091f963f6404b8eae946343cc5188f36a1e73cdc1ac834f1f9543063038c98805338ac7a180291d112dc610489fc945b1a2c85b8a2c96df2dc45b7856916cd404e1048f3721e61c0a34ac6950c59010e1cc80429bc74a4c9a881db263239ca600c35506a636da5bcc37d27d52d168098de2962f43043184b0d961a2bfa58ac52b18012c3e11782ce81270ebc0498b791e392c1e5ef8b4513c62e745ee8a850afa0a245834b0d962e2c545878fa9161922064408a4b152214ac5474af98aae2be2835c0a10301409626d84d30a95408e9c58f4499df33bc8354fe9a336054a7ddd1df26e135365d1904917f132465fe9049174d31f60498388970b353477c4b7988b20e2a57dc1f5192113b67f484ed1f7613c47dc44ed89d613b47de4af989e215c4812902294d72be45358b8495f32df463e8b7885df12d4177473595f645745248ac715f21cd45794f99980a2ea43aa8c08983b113c7fd4baf953630745d78f99169d48166d683591e15478e24b80f09b93007c6e440f981f2100a83ac3b703f2363c8f14f059e0a1022838c63f20e1115604984550719242690089089fbf)) (q (ReplayFast.packedGroup 6 0x3bf2684c19b2871340e6f282ef9a060d4c1774d039a060d3c1a68de89a0737847d5433d80a20cf266cccd919b933f62e6949699ef01449444cf18826197c631472d8d821cb20f8c1f120c23fba46bc6cb296e235a4c2c985130133ae73883591cd51fde3fb84e925f63b2a151c12b0545337e2788efe99a3334470e4cdd9c8e3c2a66cc69519a20e7c66acf4103b23b12668ce2b03b2385a34ac8091df9015602a8694800301540004ccb80aa4d32210c0550841129e02a84a6990701546414c9780aa325a4eec05513b9164e02a859296bf01545af40f780aa03da662c055241d1ce602a873895f7015457d4a7780aa29da12fc05504bd328602a8ff2993b0154838432580aa0c92611c0551845147602a851c992b015488443b580aa0ed2645c0551915140602a8500868301541a04c9380aa3c0a647c0551ea1323602a91ae85f7015417d4c8780aa3ada0a1c0550285238602a88e098ff01548394c7b80aa4782635c055236d238e02a88e298c701548c84b7780aa2dda62dc0551ff9241e02a89069837015460d46a780aa1a9a62ac05519892f3e02a8c8e867f015419f4b1f80aa2c7a0c7c055031d014602a80508d77015435d4bb380aa3eb2357c0550d5d170602a85c08b7301542dc461d80aa187244ac0551129170e02a85c28b6f01542db40f580aa03d2251c0550945087e02a821e8933015424c421580aa085221cc055087103ae02a80ea88270154209419180aa06425d7c0d721cd2c1e8e883e3282d2c1623b8199239e417c8ba4a7d80aa4db42e0495d80aa46dc0138c9491d7066c2bd80af160e22c245ed40916162bfc2398b04913f2f3c89b8af08fdf46ec2948e648d6f065c4f94277938e09dc4ed46a99a26271a283d3e72435088600c822103d90d768688a02860b380c2f5865f0cb603c216fc4f906b90b7602292da85b3051c33c41d588de227a0e2cbaf1ece3bda0c6c5070389061e1b3850a80ab061c02a8a7d19a901560c380552445061e02a924c82ff26048f4898880ab015416f817f031a061c16c81d5037223ac16e840682ff48647a98055030e0b7c0c686a902fe1adc62d41878d5205fc02a8305097233c40c387ef117a32cc63f820909f20b7c0c6854b19ba33dc81c48bd87ee0c1202ad219060a13e416f81d5031a1adc4ae83fb07de0c646788427002a488402a8c5518f632746498c8d176622f202ac2df060a13e490c8319002a1adc0c683ef084e488467883fb12ba075402a8ceb1942342466f8cd1117b16c4284834f11790156182805518d5316e67884b9084e231a5d9c0df01c2321c91a8c9292bb0ff418248bd881e402216fc6b7060a0d6c0c6842919e20d9c1b481d505be0b644ae922314fa34cc63181db1ebe0f1c45e495d860a0d9c92648bd878a082a1abcf2117650c1645e8cfd19b20d5c826803d060a257492b8cf10b2a0d4c6818ccb073e404a182c30518b541361ab830505b200cc62a4357a09a3352182cc7f19b222f49088cfd03aa076c1ab804d1a060e7c182411b82360d4c96c504d917a488c53e42dd85ba092c7e048bda43222f2809c5570ad922f666c8c7f209a404c45e504d873e340a45ec03d199622f45c484f5228d22f601e81d505ba316c6658d09171222f43848cd50c9a1d846785013818e1fba3dbd2470f6d402692992249b4714446d14fef8d9e4dba7f0ce071fca0d647ee4fd5940601c448f40018412153c0004fcd879a04541e84fb5a0ce000265bc1bd085251bc3558cfa806f00ec01b803f1b25235e0cb925e831316cc0c4469584c232da0f8c57d03e11a3636388d6828f1a3434a40dda16e3262025c08b09e60bdc2ab814b028e00d441e856d102e43e43608783019213a497d857d0b42202c0bb80dd009653427b8cd6302e63c5a796c36921fd3c8e12392ae9ac73c8c1cc8e2a98bf0fbc7964b998b4e0f4a17ec2fd17311d8601c876085b7030c6b1413b85b604ea0e0c6b703810c461a783108e071b5c7b8416980be05a2307c60f0e0514ee29d8c5e9cbb12ac72e427b833209ea358c6b11f690ea624983a88643347484342578642095a7d8c2dd211901667f580588e9b1d3484f4c478fda311a2b6c4f30ad93eb60288fac9f53069c7d3c48328853dc632f93a89e9b05bc88e4f2985aa1afc2ff869e9e4306540cb891a9d731ae475c4f1d8a2e46fa42ac0d10e362152782c5ed0a861922625c67518953ab68478f6b0abd3aa682685d290770774314883a802708440094ea7845e0a6a5fecbfd08f211cc5464bfda2d22ff2752c33729953a3e7478f3a9a6306140be8164979b0edc6c7943b20e92e660d98d309657132c0e847318e6211cc88c4537a17a538c6d241c583b614dc0e246c9979a081c36448a5807a4afa434cb990f89119e2338b2b08da2c4a233c467114901be03788689c8f391c77740779b563bec77780771d691086210841281db03b4756470f8b621c3a07bc5b701ed3a8e4f7828913cd3a8695786489d2f32145694e6f83d6074210ec6ab0d46129410e44df8dba0a3426f4c97a11e3dac64b4e6d880640f42034c839906108a734ca2b237a09c2730c10f0a9d0d76287835d0a951d861aa87609c970a2ca6e4d1b86ce346a71bc50f2011382e32b8f709c0b449c4584df5a66e4c8c9d84df3875a0db2001ceef000638726e3d1dd019d27760f989dc9b2b) (q (ReplayFast.packedGroup 6 0xe646c44317801613ec91c8c7302e6355c1fa82428453002c27d923918e608a46b281731aae0c5c3cb8711245a3492114c3790fe648ea074c00b09f6320491c822906b60d9c39383fb07ea03a462b8c6718da520c1bd40e981d2090c6aa94891aa5090e18b84370f26522c6b640e9806a002c27d849d093e126c65e8cb5198232fc65d83171b8203a43c984bf0b5a329c3e087d3107610d423f8cad0c2e19b412185f68e4f3204114800b07f6002c27d923919020d6c00584a1093a127c24d83f50f32315c65f8cbb197a32d407494a9194e036c1238f23020e480461b83bb185108a600584fb2472127424f83fb06320fd400c801b0e4e1e6462b8cbf197632f40748ca7048e16fc79182292402407c5f740e989421274074926529521ec465a879b02e632e41cb83788f3305346bd94891ae11c9e00583fb09f6128424e849f09362a1c5468a89151621bc19b817311e5155627b8e3689a3336c200800a86f748fc18b8c7686ef0ffc00540b186a602c2197c349010b39ac04243178942127c8d1400b801632020c7c34506aa0d1c63b8c67075a143c60e818e81c30ddc3cc933a8017342c0058d0509e2038401e839f291a40c473887890fa620f418b8d5f1ae2126c6b68bc71aea16a4197848317b60f4c1aa80d718d90cbe250849d17b230141a383ad1aa50c5e6858d0501c200f4278839f20621e243e9883d19f2342c682800b01c213c41cf8e710aaa339a070ccdb01c20f547908d051a1620f43e987fb24b23332070c37b19ce336c682800b1a16127c24d81730f761efc3e883cd0702038460683a1062e355c68584071af6490c41b4317893e126c24584890e4d03861e680d329960cbc212842301c2060c355845f07fa32f44418c83062e2362197cd53065e34540da84d11aea13e46ec44d189a235b23e8c1730fa221be8ec86a301451f463818d051a16128424f87d1144120de2688d868fa3127c1e083c30fa220dc4ab896d0ad225aa41bc49f106e304c33a848319f120de04d8ab30ad22ac23e8c487034a4b1c35084b88f7f128424e849f09361efc6058c3718520f041e18c3912ce15a404d8c3b059a2ab23dfc4a1093a288c24e81730f3a1efc1e18cf907fa10940c18a17124a21bc04d89868f7f0e8450b40e1894212740708cf319c252a42688c5d201a33fa3ddc7930f661f4ca47883d1e411e7624e849b14691c9e61f8aaf0ad2026ca5545558d3a12740b581750d26126c22384f5182a2f641e183c112b2305c8c78b1086f7342c682837b19b511ee24e849f093652b4606437b89420dec3ce87b3291e33b41cc84a106f61e743e9847b19f10cbe250849f065d023604684a1093a0e5ca3c8eb689a3127c24d834d0aa910de250849f09360d3c027872706510cee250849d29b6143c1d68c7906760d541f18be4801734141a28d0b093e126c005835b06ce0da46798837086e187c21a87bb0f7e1e3c3e8923f107a134221bc4a1093e356463b804f06521e4c3e08436907b0e8423d48378942127c41b8793107a3b146ac483d893e126c30f923f086a527c6a94837893e126c3d987c1291e10d430f8d7489a30fbc6ab400b99b613441b08d0b09e20d1424e849b007a3b441cf8de51e221e243e9800b1aa213d423d83bb1aae111c60a400b868a00f46f287870ff21e0c3c78d0b09e23c441cf8ed109a20dac250849f06520c9c1a5800b098231a44f1883d106e05143368c7309ea0eec76444d19a1613c41a284a1093a127c24d88d31a9200f476884d1073e37947888d590f061e1c6b3878f0ff20c9c26088371b0e111c27a83bb1829234e1a28d0b19b600f42688de511a652543c144379afe127c24d84369e4333e4676c3ef19d93c0e7358de489eb128424e849f293a300a268ced1068a342c27a8f11007a128424e836109a23c843c48d8b1ace1f4c1cf847b075a3c0c6c34f219a1613d4788803d0942127426888d30f12360c6b087d3073e11ec1d68d7b1e07111c6024ed1868a342c01e94911aee37943c1878f1da2354c1b08d7511a635b2768c345247e0d2c6ba836b18d93b16194804f18ed155630f8555247d2f1e24f849b0c3e0d4c21a9297178d234e24f849b11a53ade24e849b072e51f2750c49d093631a46398397294139c61c994d906f137666ec91d89cd740d491f48d386a6234c2684e658a2e340a723c6db10bd385e1e684c9096a0cfa6f4c03d1bcb13cc937434b8942127c027834b06510dde1c8837698bf16a416f46b595a653746a2430b84ea508c7b2860928b10bf6160820a82b7035c0ad8205058e1f320adc20505720b1c70a860903fa0c2c0d0820904ea469c17e87b71b461d340ad8f91263e02841b3835e85fb035416391a70572385430481fd034209d435a82fd1d42048a17ec1a105720b1c70a830b03fa4c8c063814504ea135c17d8de505fa07746c68db907422dd45c242fd9b6e09d48038ed51e823ba47158f1701160e8404e804f170a1c1c17e8c5e9bcb37947a08e2b073e3c2a6f2c1dd1b1a36b41cf8db89bc3022c0468ed09a670be497245c785720bea185c275059a378410481a11a660c2c08f818b0c1253c40fe9403058e0ae48d382fb29da40dc1af85c7077e0d9c97e838509164b1a699c2751a66500a6f0c27527c934ce1049157284615a47bb8a4284fb08244fe820904fa2782689ceef073e) (ReplayFast.packedGroup 6 0x21405884b5190241041bd40e781620214241808d01c20d140588085096e0d4c0c781a3190205ac1cf8d5a816303841a8808d016232f40738353068e0d546608cb529b6315a073c0e7190202341a880b1197e0e74074849d17b1039e1a880b1011a32040738cc1198620a43c1878f02ea32d41a588ef18ad05d61a880b11902023465f839d01c20eb412140e7990202341a880b1197e0e7465e80e901c20214250849f06a605d465a80a3075a2f8a058cc81011a03a4058839f010a090c1e083c301cd090e1a8808d060e13d420240e79902023407480b1073e021407083cf075a090c640808d01d202c41cf80851a4627cc1a8849f1816303c18b80e7152d090e24e80a3142d03a607080850942127c1dd80e909ea090c60140b186763204046803d093a126c0748d891b06362c2e9941501610cee070808d093a126c0748d891b06174c23e87cf0fa61eb43c4947b0f0235dc1a3833b1ab505d604684ef190200f41a48e6b0619038664080e106a20de2070c0850906320404680e1090a05ae042808d19021a74250849d02d605d43498c0509220f041dd83c306f6305c4ac835306aa43da070cc81011a00f46b080e11b0502161c9849d09360ddc0428ab5094230b464083bf08f630521c9c49d0936128404284951859021624d8a190e4e0ddc0468c8109360e4c1cf809b010a082434c83bd08b62542042cc810e4e026c046839f06ee0d44005849f0936111c426869912d20f4c1a28331091a330c6ad837f010a362c27b8dd8888f128424d8a25190202341cf849f09360efc22e848d17e2126c47884d106a20234005844706fe0eb46ad8cc31906021427b8d8a88bb320422e808c8e4f0ddc24d89888d33128424d8aa7180e026c4b044d189361342073cc810d3a05346ab80e7223d174e1a88c81198605346c4437789360ddc268c0e9143112560468c81093a126c60a8bf308bb0e4c1cf845b9ad20eb46ad83471b050dde245879c86a313441a883770016127c24d83ff07f2125422d845d0d56060c8e88c0c89a30d441bb800b093a126c1ff849518290d461bb800b093a0ffc24a8a1701460d4224ac08d19020e4c1ce8d64891b0234640848587260e7c6b4437786ee03a4005849d09360fe41a88243090a0eb421184250d56060c22f8c14890b0ddc074800b07f20d4412184a10936301a121c4a1093a11fc1d68c050147028c351824288ff108c7d0842486a3127c50a40e9811a32041cf839d1b11039e640808d007a0d24781408d81ce002c66d84fb01d20d14640921707f6023467f800b08020d641a68c5718ce05cc750408d801613ec1a283fb242e100465e8c6f1af635fc04683511ac205cc6aa447b813625ba21ac5691e79039e0058cdb09f603a41a2849f093610d447783f5184e0fec00b801b01ce17bc31f863b0c6a178c2f588e111c648042ee84c50712236c752847b187e30f458e94030ad2303223dc00b1e2647e416740e781ce03a221accdb0016100464083fb06f3339c651808d19f1090e3508b068453170c2a641a3875a017470b40e981d2352c64080e909a208a40d1824306f210d41de847b08fe127424d848b092a31142b48c4088ff127424d848b182911ee07481a3045210d41988379190213441218d47250e10946a583a108f510d61bc8c8109a203a411481a30486128424d8c070936128424e8c2d1a960e842458d4686f3320426880e90452068c12184a1093a0eec1e284931a960c5c6178c050ad230c2121ccb10942127412183bb078e0f141bc8a95180a05342418d4686f3128424e8379154a2aa46a583a10ad2351c2428aaa86f3002c250814d0136351c4b18689294e2592121c4a1093a126c1218c2d1a860f8ca448d3e8487002c2e68699093a05ac0ba869309360efc1988d3906f2256c60a8a9b029a351c3448c2107c619ec1218ff086f30ef4005849b06f22ae46a583a10ad2351c3448abc86f30ef41df800b0936053404d8d4712e21a24a538974834708a4640849f0936068c1bc8aaf18560efc606809b12d10de6250849f078e0eec5518c030136257a0d1c22901d2128424e849f03460de41dd848718510de624e849f093630dc615848d077a303461f94a71879068e11480e909a2351c0d184a1093e0eec0d28c03194a0592114c4d11902128424e849f093608a45f78bf117c60f0c5eb894d01362a2418bc487027206940b2422989a203a46588c8104520de46a3814d062e2a121bcc22919020de41bdc4a1093a120c5458be517b20f0c04d894e86f313440748cb1093a127c24d8bf307c6350ca438d3e8453127424d82290922122c5f9422981d2351c2688c81093a08a40d2816502722f6418bc3a11a9508a624d8a0a81d3134400584a1093a127c24d84fb01d208a4232837906f60c5c5f98be717e223c4a5c81390ba60a7c0b2833722c10c5e232928700160d6c18b437b81d24a1c250849d093e06940b2813906f60d6c1dd9111240e30a21bdc00b093a127c5f783f51ec241021bcc0e908ca4a1c005849d093e05cc1bc81a502ca418c09c83bb11ee2fba1bcc17301d21194943849d093e126c1bc8bf3109e2fc21bcc17308ca4a1c005831791ee068e2328c810d3a127424f849b186e3034615813907420ef41df8165187a25a40d1943d177d08a6268800b07f603a40a28c81197e00ec11483171aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20cc0bd90b1042e0d2c247835b0d3d085e10b883302f642c4426848f0dae17cc47c90b7236a4d1210bc83302f642c4426849301460eec8d48601070e11642f883f9056e085c21386b30abd1166419817b2162213424786d7077623e485b8313085222ac27e4415a1220a5473d434b909a123c36b849f2695028e24180a286773f544cd42dfa10a170a0c3c5a906760d9c27c86f505be1b6c0c38f13285e0d2a0c3c33b06ce13e437a82df0db60c6400d81872292236c27091fd07f6510c88b817d0fe90b7e37a833b06ce13e418c801b0032005c00a851f07a60f341d782df2292236c13f84e107161c9c20a81fd040a1cd41fd83f5093218ec2f791d92402116427190211b4a04a239ad03d07a638f43ae8d5d0e691d763698ede882b147c27c836706761bd416f88db0632006c8a484e1002e0f341e983af04fe0e2c393921708291c9e81e83d31c7a47648ff9113040a4e1429981fd0e4e45744dc87bd14711c9e81c847917fa10b6519842d14791bd61b3854e8d631b2c3628c4c8c7f26144c5433b86ce0cec26343b38b66037c3ae433b98be190431c863f06760d9c27c8319242e40f428f85a911b6061c8a4854b0766128a2d8d47113210ece32784ff0032005417586b10b620ecc15a828b210a476409484e3165e0f3a271c0d901aa3ea40c883cd01260bd21d9c2eb04ea005c1678ccf07160bd41d986f503fa0f0c88b8a6515ba1194757870116d21a4c2718b87208a2d8a271d405101620343b9877f1fde138a380cb7b16ba1ef459946f5a2de0f3a1d9d3290d1e51b481182f9076516c682082b907a638f484243b3871e0b3c667838b09a60ecc5498bf717fe2e9c5f0812d032e1b3c3de865327022d342bd809b03fa363c4a543b389a61bd45ce8bdd17b20ecc3e285b1130615940cb92090f7a3fe237ac56917460e64770433b86ce13e418c801b002a1bd4287924924420cec2a646f586ce23441b384f90632006c00b8701098e1b4c25186f51dbe19741c5470186ce0ebc6f78b988deb316c17a83d9106645841e7449d986643ec5ab446788ce2c4424e8b248d5f358c7f242a988260aa435744d38dea134c238846f17c11bd65ec8fc917ed1bce8c9829a8d6b08ac35a469f87ea11fa34ec029135225dc4cd904b13451a668de826c8d2727442b489d488a326a44d28569133511262248451084601444554685833a2152322c0ad01a2440c8c045d3a9a640ba2cdcefd1de60e6470e450b86b22662284c5530ad913d607490da811b18d4471808c89a300f401c8d8c842b1d3410a44bf9b564ab46d044bb9eee26a2250d0ef28320d7216cc6c10942206c16c862d105a1a6c97f44a18d822014415859a893f0c4c47c43b397c22f643aa8a84838f14240e343af875e0f0c24f43af840a082435686a50aea1acc06b851f03fa127c81284c70a160d441d783b30c8e128425f853322264704594915d279212ec5fc44bfa37e4904148824b008d12869aa82090ee2128450c44bb8a3e4f043de911f0ad2297c1668b5889434f448248bb0893f08240fe8fba893b11cc591449b8806170407844958c8a272c246c6091e9112162d3841286a712141aa83531c1112167dc83591bd511f6600920488f72a8472c834f1b391176103829088b704949f24447943a10c450a437987fa10043454293a0863cda124c9231255089e7cd8f97074239020dbcc431dfa0e841ed40f384863eca041c2470bd6020c89a83788107092422385eb0be216fc123931f0d121a1434081b7044e0fd41049117040a020c149901f059a0aec0fe822b1a8a00840798349171e538c9f28f5f1336294c7cb444781ae0de21eec0d706da036406a83bf00a23a540c84379844e092615d824920f101de9f2807686ef036406a8c7e8527091c15d922e844f0ddc2df82470576089c14980e904d20de41618b2e86ef16fc12382bb044e08ac14980e909f6009c98f8689206e06dc1bb42938d1213ec2df8247057608ac1bc81b7053e17ac1498227004203cc1e88d2305360f7221bc397074237ea1eec6b327be09c21edcddb1f123e4c1888e9c87273e547c68ddf06223a7a1bdc98b12fe0a144bd43798b7e091c15d822b044e40dc27d931f0d1206dc11e80e900320c6401381b7077a0dde39791bc86a313dc1a5c5c30a950d2625281d0868f07ac09882928677181c10f432fa3de27ea005c00b1e51012e005804a8653002c84a43278016405a121c00b241905de00581768347002c37a418f80161a7a0bac00b0fd505ae00587e881d31a14340841281cf40ec38040e191522f02058c8a917822802046c4f70b7206b2042c4f70a1e4972005cc81011a0d440058085197a51ec3d987891052360a042c00b010a039c640808d007a128424e849f068e02c41ee83db001a12fc90a83288163023404280e7068e320401e84a1093e1ebc3d986f30f1212ec193400b810a039c00580b107e20d440468cbb1ada10dc197834718da35d41b580e8810b002c07080b107e2023464084a1075a02146bb839f1425021604280e1075a02c426484b5096e3074028833f068a0d440468c8102d632f46c1839f28fd05ae04280b106a20234640817519860e7c241816a82eb021407083ad0162132425a84b7183a014419f83452911039e6aa808d06a232d40738085190203a41dd8d5b29120e7c27a8d5281d3) (ReplayFast.packedGroup 6 0x17ac43285590d15047644483370ec228644f98feb0efa1f7c11e8cc9142a1b643d487790eca16a422c846523aa1cc428e864918323dec08a87852276276c18a836f023a0ef40dc8a130f8646044d9451d91120cdc66486d90ec228644f98feb0eea1d3c3be87a90b52082448f85ed077a284c0ff89b30836266ca3090fb23020c6c4ed81b906de46f428e44598efa1f7c4f9876114321b44104891f033612c211ec33713e61d8450c86d10b52082448f819b1112438411e8459096108f630390e10db2219472985e9047a104a22cc8890e6217b41f1833308b10cde3b08a19140627cc19b8a1d284645f219bc2090ec216a419d8781079a02044f986d9066e09d45288f650c1217bc57243379432280c444930d106a3ffc177945b0c0e17b4a15833708b11e06104891f0ec2286450189f30da216a444483e704ea45f49868835116e28747ff8a130db2516c30385ed07ea50ac75284588ec3082448f89f303361e0450e899b2846497c3be87190ec11e0610483c114260f143c089f3123e0cec0cd90570f271c5c3bd82e28f0316a413a91671ec91166398845923a91d861e28a031cfe0f04509475581020cec6ee4311862238ea39ac2090ea90f9e1f382090e6a1d561e280808e6b0f9c1e2820907b6081c19d94231b550f9e4cd8207030e0f6ca118ef71a4e0d741b481ff08b50f6e0c38c85030e108439a9167078e0eec1e283690c9210041ad83f507f612ac8fc8d23130609dc77b8e7b07b605341f347358e6a08140c384210c9210041b48c8507f622ec5288e7b13362e1470e814d130638f474c4735830e10841b4908f109a1cd436c84fd03fe3d249f2899a8e6b0f44426818708420d6c1b48c850c920fd41fd88bb080213ec847873514a239ec4cd8b851c3a05344c192c71d311cd645d86dd0582487c4c180d325422e144cd4421830e192427d83f50bde485c18c85eb07f6005c00d873508421b7432586072226391416082b11141108632485eb0b9a423c3aa86a314a23bdc8898dcf160e1d5c21047559ed6423c32585db0c0e09dc8898ef68e6b192427d831900320fec2f585ef211e47ec8b38f1328864e240bc88de867f0eb41e68c1d099212dc25a8051067d1cb62b4872c8e4f07ac8a1470583d644fa354c3f11da51a7e11b8e8a823713bc08d46919092393a33ec2e922561ac22fac8e1014109de13b89f282ef022404381768bcf508c7718f648b7b132c26a81cb1b4916361198e1a8b1313542658d1f19ad14e6302853922ed161e36c915889a313446d680351c3d16162d4914881c7038c70e456fa6a616242c685dc8ab7387c01d8e7c8a8f161c2c1858521424dfa27eccc90899138e1ae8ef689b33f0c77b449f870a37241c3447f8b0e16149ab44598b8a4b5a22ac6c510621362212c98f22aa267220fc35926a901ce0398afe841f26444cd89a9132625dc4ca8479041e3fd433e441d8a8e439220ad2290f1a1c143b043a9a7ca4f6219ac59d0e36394203fc07f1ded0b162de83f107da06b42ad871c80c715bc031913f052b387476581eb03fe3bf497d874b0f1620a468d8eee849f055c0ae8190842f026c0cd80af0d2245320b6c3bb042e0cd40b694430bde0fc4455901f1f821c8a0b6c21706b60d8c14a841d049e0fe41f88ce91a4605b41268875172639ea127c41d052a085c1ad8363203e093c1ff82c5175a0ea2162c415049a39ec5d68b92849f407c691849f049e00c480f8d231042107410b835b0b9a028c162841f08430d2c4c1441f883a12e43518427030621342f381bc883b085c01880a3077650c47fd941b070a175c2108219032212d420e8251093d0a5610b80a3077603fc14a94311ff6506c2eb8421032212d420e849e87cf27cc50d891f2342284a14ac21706c603fc1ad8335077622ac7b485cd0062028c1a28f2502da0ea41178295049a3bbc1a588ca852b085c1b183a92845085e10b83c501460eec14a83870666532c23f83fb078e295c438836c852b085c42682950bea320c21186b30d56157a14ac21708fe0feca6591bf0062028c1dd845504320e1414a80bf14624cfa14ac217299600c423f8491237e116415886a8842f10941e391bf26b600c41dd83f507e2107c6919443042e439414a936900d20f9a10bc3f12886348c1fc83f507aa0f1c8df83c50062028c1dd824d09c62e4c73d84fd13062a747cc8ef9029a085a27ec3f1084a0fe494344e3904204f2212c42508520fc440843a9857e05b601883a91a4605b422ac3f107f64d6ca6590e506d905b61d48d2307e2407c370884d07f600c405183bb02da181c6e78c6300f606f20b6c335077622ac14b81fb05623dd40b643a9806211540d291fb09220ea427183f50b7a43941b68335008e1ff2271c491093f11fc1ad840488ab115422cc3f1203e2b4c01889830b9a028c1a544558062260c2e680a307761154a21860702f610a419a88ab0e4609d41a544558062260c2e680a3115a0d2e4f98a1f10b2285a15bc9f3143e1d5450b421788aa46844984031906605ec858821706960f142f582b700620eec8bc83c70be611641f3806914ae0db21f3c8ad13e6287448f88b3142500c610b848f056e10141f38833109a05f40bc86d707760d8c19a8c8f012a01ec0184459842e123c15b883302f642c41a580830be617ac8bc942d052b424414a813c856f)) (q (ReplayFast.packedGroup 6 0x1dec38c87a902d6415c6958411142a0cec695831b01ce0c5418985728177002c04c877113e6286408e8a1b106a4a6439e81dd133502e6005809913e6286444480c9030a02e405d915d08ca461c65940c98342047400580071426066450d809913e6286444481fd1366266c823815b13b63fac41a877d08ca1cc43d48139230206441b78ee6800f066404c89f30016286444480070192119439881392092332c6598111077e444c3ab83810379032600380a7813227cc0058a191336056c41a40078016047448f8199143e286c2b0814501321dc44f98a190d82221c4459125215a1de43be87750c3619c439f87190ece26cc15c8d8f13d206e44cd82c7138e294400380a701a201b4035909305420a94072812f0dd5029e06481de800f4534066816f015602a400382a523e6079c10891aa81330afc15889e90332287c0058a19138e1ca41608982801704740538a03001609d40a980990dc206a415f81fb0562266c0f189c704f20eec4ed895d0c123d8c29e81228133066450f82a3130627cc89e8777102602640058275023a286c36085e714a2173433d8657056a27a20a9c0a7078e280a04cc0a71406054c1e38099123d054e2328d232846002a04cc199143e0a8c4c180a71406119469189f3227a1df43d48471142e002c13a811d1436222436d8f050776510c90f8a1302f21354891836f0e39002e1518983014e280c0cc8a1f0016185c1e3891f042a086c1178153142e11c404c41538436002c2f78199143e0a8c4c1821513e644f43be87a9014e280c1e3891f023a286c2419443077605e450992912246147c1b784608133066450f89f3227a1ddc409877d0e56047450d86c1142e0adc1a586552412054c81680992461086e1518199042a0b3c50f898313e644f43be87a90e32029c501800b078e519448f811d1436086c50980af252234ac891851f06360dbc8d983db1efa17341fd85a30695086e05383bb1405085600580a714060f1c48f811d0776066450f8a1b0546260c509857b015e0afc4e38d2308ca06a436d8889056227a432b8483142e1e941b7821513b61dac8e18a150eda05b440394970a3e403a10ac2b10c120a3426f8f631e0a07ec29e821512ba1a62005ca1d0546260c0538a030332287c08e8a1b110e222c1e383bb123e5194509857b015e086c4f98d2308ca120c50b8655025a1e941ba837313364bdc876806d1016200c40387730f52204c00584430756438c4ed831b237e28541eb8256843702bc2bd86c105a244f445b9291281e216c684877d0eea1494290856101321ea41d5821b0df6193439b83010bf605aa151c0a71406047450d899b110a27cc8fd83c707762874a11891f286a284a11ec2750bcd078e15f88cc814f0a8c0f1942303c6029c15186db14a2239c7b241e3814e08f448f82a313e6066c08e8a1b11621df438c8ef703c626cc3e583590f79078e0cc8a1f123e047450d86511426066c1a286c113360cec29681e30372363a053c2a304ea0c2c8fd8983047a27cc0cc8a1f123e047450d827503360d14360899b067614b474191f703c6447c4d980a7037215d40fc430b847a247c08e8a1b054627cc458877b100e1df439587791036066450f86c1110e222c50e852915ea4f2c2ce84470d3615e42bb8565014618b48138a170b9e19d44e3873306160adc904815301324bc2185c2c713050a8e37082a32082260a151c23d123e519408e8a1b0332287c36081fb1336512c4d9423d847a08144f9423d823a286c1e18a130af60b8411e898323f628749e5880d0efe508c7ab423d85a20b8408e8a1b0786284c2bd8199143e1b0435b913d223e1dd428f8529143a1b6c7d49117142e119432a845502d617342fc864283330b0c4f9811d1436266c0cc8a1d284614ac11e85cd0be60a8c1668a190ee2260c439862f11ae284c2ff84a113b508f6164811d1436266c0cc8a1d058627cc11e8a03054628644398a13077e0a8c50c82c3033227cc08e8a1b28460b344c18fef0efa1f7c367891f261a42b46e68d2708ca285c85b875a854708f450182c30332508c08e8a1b1336287429589f3078e247c1dd9236847b0b0c08e8a1b0332508c14d82cd13061adc4cd8a1d0a560d143f7854f143246943aa419985860b2436981990bd6217c50a82bb13d23db411e41998bd60b0c1648a511336047450d8199140614b44f986cf059a0aec93d898313d21dec40382a30aea1682151c19914060b0c4f9811d1436266c528927b0ef6201c8858a130eea1d9c35b82910c12271c29686d30d9e176c60d864f0cbe0a8c50b820d061611ac50c83c310660cec0bd910f03c50c2e1ef83e11e7d09de2bd83268333066415d89e883330b342f5888910ca1d747018a1708ca0b240cc82c313e506664e38983061628640cc811d143642b489687750ece09dc8e189da86171b4c44485eb091e2194345427784ee0b344c142778592271c892877d0e563db413a87730c12047450d88890bd650ac432875d0a3e128c50b88610aea196463887e118a64f04080927c847b276c4f9811d1436271c13b937b241649ea08ec207023a0c2c19b411d93e61d8450c930d0b521d8450c8337023a349c4f98feb0efa1ea43688209123e22241de8a13116e01a40ff89b30836460418d836f06da4d6c18a8313196d04763b08a1913e60cdc44486d9023a) (ReplayFast.packedGroup 6 0x1d320b0c635119213dc46d8271023e53c431d88c10bde0aa2046c635119213dc2028161011a236c3f2827082c30d1c0fa8d348263030c84c408d880a14f404688c903fa18d431d88ef06ce04c41368c4729ba05a40fa804702f642641ff85ce826307ec31d84f70c6a07ac098853d0a82023446485bf048e20fc1a382a9263e0d2c00c802727460b3c734816113b902360f581310c6a18ec46484f7011a238c0fa8b02880b07ac09888c90b8210143318498880b23bc202449989421262202c4f70c6a07ac09885c10a7a150431d81fb0bbe07d4a3386f7093216e401085c507da519c29e932d02d217bc23082cf18f610122efc5c1119207ec27b863503d604c429e854103fa18ec2f785dd094248bc6c7887f02fa177c2f084e7059d178603d88fc8bbf0fc42e7c4b907a1170627b88db03fa363c1e745bd805250222d8d4690cba12622acc5ff09f115062f08347043d14fe41c88fe89f3365440f925e880b0d9c202445993da28f451a846d08b110466d29090873702bc2bd9015227100de01b8e7c8723081ca114277800e061c52c419998c213dc28f81871ba23bdc6ef84f3033216a446d8dbd072218ec2aa83511ba62c243278bdd061217ac3c18be10f1e1b0437e92bb082209da1c8c1871cc106666ef81871ba20e6c1c88ddb1baa061c0cc8295867e2c220ccc1871ba213dc19f8dd31bbe16a446d8dbd1b2237a43c1878f1dee23141f88dd680bf017c0cc82c305920a6c29f854304160ebc02f82c905860a6c0cc913f059a180401084f9213e0aec86f8c9c83330b2402f82c3099e13340da8199107e0a6a0ccc05f03fe0a540fa8c230cbe017c2a78263183613e42888541014206622a0c6d324da177c24d42958592017c161829080bf156403182c90a820a5489f805f08c115062a082958ab20a522a0c5590b6215040da84cf099a20fc16182c9057644fc84f8df5004208ac097820b078e01fa2d8c5a90592153c2d881fd07a6153c24785ce8ab30b0c16484cd0a2216a42de84c70b6207f40fa85c10b9e1b4c34184b70bb615641e745cfa16e47f22e0c2c9058616a42de84c70b6207f41e945bd899e13340da883f1a8916c626786d3227e427c8678021057608aa272cd4509b108a636a84f709ca1a0411444e5909a139424c426f80c609ba2c7c025101647b22c6c47520010f7e04d83de8b17093407482ce885b10b450840b5815a02d22b2cb39261a2d222adc1431db115667c3932d191514de29688428a4b125c5bc4521906a295228ec18522fd111e36e844689c31b7410144df92fe29344bb44a7815e15ec3424225844a1aea250c58b19c6163c2ee42a3832e11ac9344225844a0a8c53b447f8082467c253860088fb0dcc238c649134d10964c789970afa4f1440587df0f5210941e18007134600a40cf907688c3093c300445f920a4ada22cc6570f8905ae23c8838825f32bc0b5812e888f138432544439c1e08dc717441d832a026c3964113851214ac42d82e70d3652da014c3e9059a0fa41608029135211cc4d14029935200a41f48113083a265a215c29b1ded107620e91fb134e0b1c4d28569122226440cd87ff0d2e4fca20ed1fb08370b1c6a2411391220fa2014c9a900520fa42398209164e491416382c10eb22bdc7bf841a805326a41f4846508da26848fd89a7078e08140d08209014604e44cf8451133217f421880291a8a044c0b240299e3600a21f4c977063a11e44d4431d87d20c744d1441b83fa2b3a18ed1a506390e9e6a2842a863b1194691846512ee11bc20d831d1342028c4cf899713320c044d380a7086217f46b982c913210c764cb81971342028c4cc8911133e026c40781790782446c4ce836f015e0c748b983a688370f1c48883c522f2026c4d28997077646844ce43e988ea25da1f2d13d265e44ca1f0c6c31e9a474a1efc479233a4cc21ebcdbf1b362d9470343ab83f62cca1c0d0651096174c9f4437589ba18544714373a3d6313c77b41f78d4e10720e0c1c103ed0d2e333855e866f1b1c759405583060152193ce550ab50c9626d85bc86171b3c35843018bd61d7215bc3c7075d0a960418dc28443009c11042a3841211fa150c4d707d109e62e0832484af538429b4231965a104a02cc2e100b107de0fb8c928437335477e421584ea28a2108c47b18b1024e471809283c73c1490f41bf88fa2ada0dec8c304d20aa20b5c233046e39e20a9ce7b1d12076473a412f9d1a3bb41188cae823b05ec0c582fa81f70bac073ce1d0b1a38ba072c3e5122103268b193fc817704b488e40b988e64e32053c9a5134e14a44cc4099a7ee2afa005c5b11389001e0058a190332001c8ea809922ba27ca003c00b01321dc44f98a19023a286c0cc8a1f0d82222400380b90342029c2328731027244940b287770ef604440898813100e06fc4e3889b0322284c9fe859d0d2e15f428f86790ffe26cc2e68a1d1b1e19241308fc0814f029c05cc00b013227cc50c891f215a002c08e891f000e02644f98a191436066450f86c108ca1cc409c9125287a412442887770ef6186c34b8a131026201c4d986790b3a363c2e6861f0a3e28743248c1910ae00cc22f913b22260b1c07d8df3138e0fdc8114007813227cc168800b0ee2286408e8a1b0332287c3608889000e284c2bd80b9123e02bc05d87310ce24494824877d0eea))) (q (q (ReplayFast.packedGroup 6 0x7f4a5181d104fe135485d838a8463231c014901f15a63be20d3c0d7030e39140d384210c9200a41fd8f32834f035c0c38e451dee081410489a5030e13bc8a04039890602da000c001040a08c401c8f652846459c00083c7040a3d941048270807308c410283d915a608241e3803901ae0f0c000854f030e138c0d382c913ca3f1c269856904f90f6610483c700720004138c2ad0a9d00e611881a7040a082413883d90072455c277c40f1e690f6611881a700020f1c10283c301ae0f647328820881f14a429689a687b3069c00083c70786035c36d87231a06423c30e42718462069c00083c7040a0f0c06b82711a06145c74b882084e308c40d38001078e08141e180d70072208428b8dec8073000436d803884630f64118800707b2035c00081a704e20d6452c42318412001c20789a501ae00040d382ab089237742948231134d11261ac834f1ee23e8a207c0d70002069c15583c7078611241ac834f081e3e2a224cddd069a374c207c06727c90f660008ef684e3000406b81a7055637741388f828557061c0af41a7800e08241e382ab0a9e0aac00081a7078e08141049141133220cc5068099142215a47d1433d9c5a0e7478642b799de02147b442ab855600041e3820513b20ab68b38609010a47f2155c001011a08c636d8001030e00e627b8648800307f40d383c7040a0f0c000803904620adc25182ab0522437c8df8ebd055a33da155c1a70002510c10483c704620d7c01c860707860adc2518449229220cc15a866a846300040d3944300720814a4b83f1203e217201cc0070786000436d81a7288600e41f78fa9016e3c9201cc1a70002510c36d81fd078e0f0c06b820907b247ec7d48541016e08c401c83fb0c86087400382ab0a1e0cf42b48a10867b0f1c06b93e913310aae6f68292807300e4003423180023ea48fd83d90db6069c1e383c3046100e61e181a700021b6ca218fa9016e15048fd83d903fa0f1c06b820926aa2d142a483590a1e00e4118c61d067a0aac1a040b7899230741c393b50bae064400f8027046100e610281fd078e000430b8275078612ac06b820926aa2d142a4803900e615a40ed8ba717da2d3405b8a9280733094786803909de524c207933d1cb515266b193328a8300047d483c7078608248a48187070a0582287cbe9151e2fd45a5884517fd0006102829b0496093400044f787f6445a000c3c7040a035c000829a83e315a406440b7816e07c2271d4bf0aaa391a269c9a50ad23f1a257c24b0535128645684e28933171447a4455885a45742348a088823232435685a50b960d1c6554405808a092c07682eb0802326460c88de87bf0e842e94375811646ac97d426f9f1a025c7ca426d84de09b2142c285144d0d4609583de866711e406442df873e3d72157c47908de28da152d30d103a4e6462442959012500a0afc15f1c723644138c3551ded057e1a2813d052a057a12bc8a71df9088655d8e1c83ef4fc477f416d8d26001a074cee504663ce2046cd131c3902161a8808d0b52021427b90bd1192173415280e903ee539ca34854d26c61a9c0b68da50a1a1b8c209864f04423f0c6ec82b505bd088677b8a072092280425782c712f907de46484f7011a16a485e81f7266e0d444108007119223bc1388221077e07f40fb836701d2023427b82a506a216a4042813d267e095c2328c1d0992011c8ae82af10f615cc83f4271919213dc04685a9217a07dc99b836701d20d442e6851f140e09c409e83f10666295a138ca070ee227cc60f85591721095e46483ff027908862d480e907a213dc04690bd06a22cba0fbc08d06a207dc27b82a504e107de074835109ee02342d490bd1192147c77b832f145e49ec3bd880702ce10bc0fe8d8f07a105b62d4808d03ed03a646484f7011a03a4152835104420d9c003816d04e204f20b6c4b702d903a604685a90dea095c2d4808d09ee4d942a490dd0a1a03a212bc08d09ee0a942d488c904ae023427b82a506a209c442682210776023446484f7000e04f499f84b509920dd42e191f086a30b0c2d4808d057e4372162c56908e6441213bcd1d04321042138c5a9011a232427b82571041088604684c68333007c00b919e811b16a404641699422282422a89f0824715f40568684811b023417882b11192081442686350c76048c0f188e306ce05867928006824718ec27b854b06a222641e9411fa30a4a62046c11f011a2324105812302d20b1c56983bf06ce001c09e816109924cfa0b4c5ef0c6a23248ff811f15a6048c046820b059e232406b8277078e031c31a863b0bc6213441f855311c61aa414e85a306fa3d647cf8e431f1e00d41cc890082470234105811f213e18ec27b854b06a2193c287863509ee230407485ef15a6048c15c91fb02d1048e06b81230c6a03a431d85cd059e40fc26989f10f8a28420b4c8c91dee035c0cc85ef0a1e18d431d82df23b20b3c0a28e3d118e1004a018ecb1c3a209c83641618c6a18ec46483bf0b264cfa091c8c9030e2c2208fc8c90c7618d404681610a7a048c3f685bf107e17bc47184f702d2082c1df822118d61d3408f82708443048c2df931f01061fb410594df04420d2c15c82c522a6062c06c8ca083170f1c3f691c9062a125c1be80a114a23be20b4c6351192048c2df816904e205ec0c582b105f505a631a88c90562) (ReplayFast.packedGroup 6 0x596000813302ca4fcc0cf8a3c82cb15ec2be8b548267082452040e1800208244368a39009300040248104813b00044cd8997005220d44d14075803a061c03a864926a6306404e407581c2269c03a80e1134e02f40118015077e00041048d27145e0b341029385065e04cc9f981fd16a504ce8158d8509be11d445a40e1817a008c00e801506b6061c00082090c2e47ac6278795237e3d7c517852b0d8e08142ce832f05360b2c406938524c102f600a835b077e000410480e1017a04cc87a89a7134a266c18a8313005204dc0b288bf16362b9c2b985ff16460af415d8aee82cb266c014820510424fd209bc20908a104ce05e80e1004600047af40e1802a0d6c0c380d7000e038409994cb026e212c1d083ef27d504de00a835b01c204cca6583bf036a277c26a831507c60e14920413380ea0382094c20513fd03860038023002a0efc0008209017a28bc2b48513059a08149c2832f23b6223451d8a250af6216a05ec205003a061c32493531832027413a80070002082405e8a41147221b45b840bd803a061c32493531832027413a8007000215a45008a3d106a11948ea8731258e0fdc71e409d840a0272058c3991bed01d61028015030e035c87a829904e101262bd857d16a1008e06b8187003a008c30b81c5040a0f62011cf37030e00740248c1926a608140118ef70002035c10480751ee6269404e9245261a2b7c579409d85921bca03ac1fd0092036406a8015003a061c1df80231dee01540c880752372135463e9043000d01d600e8187002a07f477b821d1932036402a81b9040a0efc000829104b601d42028bab0d1e09fc799407581aa03640c88c7b20c604e403a4049840a00740c380231dee035c1ec402381ae09d469e8470803b00741668401030e0b24344820500024e140fe80d70bd644d46a28ef70046116c44e89768047000406b82091ebe349c517832f085e08845c283a11205007602480d703fa0814000801d270a036406a8015077e061c18a83fb07ea17bc167920106fa38a404e82750c6e18f41488c630162008c9f58a2b03721c342ba8007040a0efc0008209017a280421a8b70817b4574171877d0eea1dec3d4874f100e12749e283990ad230d2058c20500024e14104899b134a26a44cb83c301910276102818701ae08241ed8b85134a26a40f88996809307f400e82050b9a061c00080d707ea345c1fd809d0092407c22d882113362d8477c409d9e663bdc72283e9284501261028001270a035c1048a2f065e3d7c367811315822e1200ec20509f600541df80010412007437181fd058e2ddc2fb401d828a03641028401002a0d6c1df8345030e035c1fd83f51c7a178c2f791c5026e4a1c604915f03fa00741ed86b51886089c0db8049170a4fd2024c3a11df9007610285cd04ea18dc31e829104e606e476c8049003a01d67998f3700ea0e848cd4075840a0004104877100ea03845da4075854a41243ba8c071eb62d3a00ec2050002035c00e80b1000e00043988458803b3fb40638e291bc2027438387090f5a193403a8df11b9618946fe4015830e00041e680bd034e08141e381330c6e0fec1fa84fb080217bc2f5863d0632005400c801b0ade036407b801d02ca04dc9438e3d012607f41488ed91f7d007600083cd0ade18f458f85eb0c6e08140d081291d4a0074333858a8253081413a800101ae04a4130827d1ee63ccc5b08e128343081400083cd017a036407b8dcf112a024c1dc83b704e60a42099c1a1045a0f1c0d3820501ae08c41488609030e30649a986f304ea0004099827d237e049c80f93b71f9e528c9f5427d8002444c210842c826703640d0822d034e08140c383c718324d4c06b82310de60a4413a8001079a02f4104827d222614cc216886d0266098412e93e910960e842b493eb17060ff46f1413380020f3405e81a7040a08c41488187078e4d4c06c827d0342008c44a84a90266055c63d8406826704e409983ed206e13742678d072946147213ec1270845068611681a7040a08c41488001079a02f4463812704fa0684211c4a903fa437a13ec423045b069c1028187078e30649a982310de609d40008209045a069c102818701ae08c4148827500020f3405e8f7304c2096c06c8895294609f45b6868f008a055c21c427d81ae3b0a118c1a701ae0f1c0c3828b04fa12041188f728903069c10489a504fa0b24000820504ea120401483c31e6d1206589930b15e509f616481a7040a09d4000827d222610b41638421800214cc4368209270a40e42108479019228e213ec4d3078e069c14580d7030e000430382c704fa51346e793b71fee3f3c9f5427d858e134c1e381a70516061c60c80d700020f340c1848107de3f3c13e4481a99612041d691510a49134e1638423834e09d4102800101ae0f1c0c388c7218222f4303840d0412269460c84e309de108c1f784d289df060c1e683ad22a226a424b818106fa15a47f044e38c0e10346e793b709a715147f083c327fd108600082090ad21d8c51c43c7834e08140c380d7078e0f6614d84af1f690f1e0d38205049a0a6a1e1c9a50ad2491441a8afc84ff29ac71e89cc84fb4fac118c1fd1a75069e06b81870002069c11893d91f8609c60fe845a8463069c06b818700020f3410284210c923dac84783fb07ea13ec2f785eb0632005400b823127ca)) (q (ReplayFast.packedGroup 6 0x4e4c82c936d01ea058c773824e81eb42948f1402d83fa036406a80a5040a016400a820903ca03d408f829b052208b432080f7077e0d8453e815f237e430c016844b11bd03de1028059023e0a6c1168641052207f406c80d5075e07bc07b886a845b057c0fe820500b2047c148886b045a035c14d93530c1209d400a840b08ca035406c81e501ea00041e682312186135c26e827d03061474a51827284fb31546508d032812378c3e34231840a016408f829b1832005420580a50002422c46f422d81ae081402c811f053630641488609002a035406c81e501ea07f4052836d2946057c435827303060f7426b90c311bd057e1028059023e0a4400a840b03ca036406a80a5000240dc12e82b92116064208fc01503fa081402c800101ae031c08f86491a8a057c1b694a300ed057e77b864909b2116c9ec411f80b2081408f8ad3025300540468006823f147c06a80d903ca03d40fe801529be07bc08f8e3d218641a4306411f802a102c23280a500023a6c08f815f000d047e1028001270a0efc0fe80590eb2047c09441ef802a102c06a80d903ca03d4052800104120d7c1d7844b21862ecc74d82f483cb0054204412b89ae144494e4129840a000402c8209147226945b8883505062742052c059014a04ac89a40a580b208140958d45025207940528059040a351406b899b1dee05540fe808508b50796344812882bf005499f41558002349a095c5eb0253081402c81291a8a04ac09482751ed904ae094820500b22b4a094c2cd057607bc0f283bf040a27c4003822d03de057c102801501ae04ac118812904fa38347de83551fc504ae102815f00b2185c219842a825307bc102815f046208140009385041204a44fe897f13ce0c043669077025627e43ec865920ba1d241cc815484fb08140009385041204a44fe897f13ce0c043669077025627e43eb8e230cb243aa138c30114f508c6457847506022a02116c1ef040a01644e141ef83ca0efc0af820500b20054000883508ca42dc20182bb206e07f40f78291053621ac18241efa3fe04f425041e583de081402c81e50da608b414886091dbe318a116c6d3000e0c0405280d9016d07960af800703de081402c829b059a005406b820903ca02942648c1d0d0e12241c28a5929c64f8c0fe80d91925089e09e800683df001c00a8f2483cb081418e93f482bf001c16680010412079407f8a3902be08140008059053607bc2ba86d3172e147c4c4911f13f507be02c82050de600540f7415f802a4cfc1028059002a057c1808489053604f20afc1e501fe081402c8015276a057c37981ef8d06102a0afc15f0576005409e84650002035c0fe90a300860a547a5415f802a000406b83bf02be282a0f2c20500020b349c28059002a035c10481e51cf646a477b933f027a11942448387077e0eb42318bf917422a345f98fe927310796166820500b20054148829b0c121b4c18081e50bb64ed479241e586021b4c341840b037746a42fa41b5812631f20c6c345067e340a05ec001134501661648058814b005409e409f9bd2205c6c8409d8c42269a03ac0152381016603a82b5057e02f404e86cd00b20b1c00a80d7018e07f42688ac715fa2ba40528a49117215f40f28477239e382c582904b25361f5c04f876704861c1c8fa85b50a0634ba03ac0bd031a45140c680bd058e01d48ae418d80b20b1c52d8059017a223458c405983fa0162089d00b09624a643ee857b100e2ef458a8ba8811f4e1c5e94059817a0b1c0008209013a1b34047818d040a4e140da8059106a1dec40381bb02263afc19b8675137d06ee0008ac0836b1b340009385201606d20c6c08f017a0b1c102818d20160b1c05e809d011e08140c68001270a1b340dac4b10fba201c4d7833713fd0636144903322b9023e05e82c7031a023c4df914512f1023e047809d04ea0b1c0008205270a02f42be91d5036a4a620c6c2c7000208149c2809d017a06342be8a01036f1bc4003418d840a26ba047c0bd013a089c41a81b7077e0b1c0008205270a023c5a18b3d1d822cea047c0bd013a089c41a86cd058e0004102938509621f7440387d70f461d3c0db83bf068a185c00a80d7018e15f48289107011e149c2be86f121aa2ef41b781bb21f606345a2408f8a3e260c5da8ba9108206ec87d81ef171606e4047828b111e0b7c4e04227858e475405e41b7858e00041029385017a027436681b709621f744038835045a089c5d3422d8d9a00049c284b10fba201c41a8227167215f43788d28844f43f44d741b7a3ae00049c28a01142214dc4df413397a22cfc53f8841177102761638205017a04cc04e8b70817b081400089fb000202f451e41b58a3e321205ec0bd058e00049c281b513120ccc00341b5817a069e2b4800682cb000451e40bd8412000451c409da3ae457203ac4731305012679e8e29073e3c22011c0d901aa08241bb8cc518d50076508898113e21d8c5054015813a01d405e8023003a00541ad83bf030e00041048165237e349c5178513040a0cbc0d0827510da01220d0c20500020dcc0fe8b531afa4fcc3788d8482cb081414c88211df9038690e8f44813b061c00a801d017a01d4324820504ea0efc06b809d27d206e4324827503fa087432186bd01c22dc40b2859f10021d3c4fa90fb135d05965b8857b13e903860b280e1000d) (q (ReplayFast.packedGroup 6 0x824034887103fe021c99f83870712199496b40bd858e23a41b580b506d20d14426859503fe0c8c3248605228611fc071808d1336177410d850919b902d610385a70b5602966a28ad3211e176a044c3bd11d1021e77b8825065e144c05a842e80ef1b2c43b88b7015a2d1a03ac57f0791019649b915d1279016604d9198805b026c1bd4023815a02bc5a3401d99121a5c9fe8b9a803717fc0ba4015807a4b72001d33704823712000c0d901aa00740018139032200040fe80550036021400a80d700464fa44258007073e0e842458f088047266c0008275040a00a40114001840a0164000802d02521d64528802922ba265a016c01d003602140fe80150002035c0ad8ef71eea116c1108d132225000e0fe820500b201940018125266e2b4c016806503fa000c00d808501ae116a001c01d0036021406c80d5040a016400a80d700060db4a518075042a16fc2e3407581ae005400d808500060db4a518065213a00b2001c065003a006c04280d901aa081402c80150002035c0018d0329460ae427285e305f6085477b93e5118d000e032801d028a006c2e681fd014a081402c80150002082406386b91dee231c299842d27921b14173877b100e0ae422a8bf310d22fe4043846d0a4e000a032c007040a016414d801b0c6e18f400e80a500ca01d49da88e305723232032c27503fa00041048065106a01dc51c88350ad23dfc4dc4077814a0592032c205014a280400d85cd03fa081410489fd0ad21b044fc89af0caa15f483e8676805b0294102800108ce008e9fa80bc803b006c04281fd01b20354052820500b2005400080d7003a008c01683bf06da528c032807706fa125c9f5808904ea0a6c31e818118c60282044c0d7002a006c042800100b2081405280d501b207f400e8023005a0db4a51807706fa125c9f5808915a604f40c0408980ee035c000801500b2081405280d501b207f400d8085003a008c01683bf06da0194a518183024e0f7424f818b21b501de06b8015003602140008059040a029406a80d903fa0074011802d06da528c1678209018e19a4667813b271209747ba89a500ee1d644bb8a51111a412c57e402d859e3ae40168669199e2d7c09d938904ba4f92016ceb9108e125c5c2805527d5008e06b8015003602140df401d802a08140528059059e006c04280d901aa000406b8191054e05040168023042a022475c8d03003a0602044c205014a01641678141054e005400083bf1ff62eac835402d840a029402c82cf01b203540c8814100024e1400d80850b9a005406b94a306da340c423816880474f9414d82910c6e09ca00ec3cd092e2eda00dc20500b20224148802d01ae0a6c304801d01d6049c0c180f5003607f410493e9134a041c26d85890636109200ec20500b2022400d80d7004600b40fe80d901aa029400a8001294601541b68d03049e007207ac0f501ed041e102805901120a4400d802301b2005400080d707ba31544638d03195103ae06c80d5014a081402c80ea81eb081402c808905360a44304802d01b2035405280eb00b2081404482910036035c425801509a213b401680a50002031c12e80f520ca4fac04583a1231a19d416f8f0e81d7064412790d904e5022602c82050036008c0fe800101ae3bdc3248089024a0ea406b801b00b2081401181fd0112049407580151eea03de052813681d7377c7d18e4908f9022600d864900b208140118ef7014a000410484e5065e144c5178155077e15a40d0402384ea19246a2401b83fa081402c82090036153c011808904ea2b4c10a86091b450226011805903fa081400a80d7011221ac1488ef701d63bbc1aa8daa81d7081406b805903fa008c044886b0522005415b80c71c3a3bbc6d5808d01ed022601182090036153c06b801500b2147c0fe80a5040a00040448ef7052218e431991ad0aca32446a686c120a220343bf927b13e10226044801b0002008c104854f00b207f4102801501ae444c15582910c7218cc8d640898002081400d8533014a10b436282090a3e07f49e482e70ef6201c043886d2225021e5fc81671691008e104801b06be153c02c802d03fa036406a8205002a000406b80c726220bec30482a703221edc08c812704ba321c32386bd00463bdc5848533118e0b449e482e71e96500c70e877505be022404381a28047036402c802d0412006c1af80d505f60a9c9888191024e321c00a820501ae46b435c401b80360efc0fe820500b203ac094829b0522190401140eb80b20d8400d8107077e00b428f80d901aa03ac0fe80a5040a005400080d71a8a1d6452885430a7a044c05083d70706100c1c6903705722d7c8ea8d0f0d39044e10280a5041239340fe8059000211940b183f322ba4e14769811306de04ca00dc345002a016401682b70a3e07f405282050002035c10480c700360a4456980f5027a1dc43808eef01ce36ac07bd0f901163b2a07ac1631755006e1b091bf003603d203fcd4500fd03d60fe860d005a0364052820500b2005400080f502ae058c3db94f1042a3bdc09e81548037016401680d901aa03ac05282050536190430480f70826047c08b801b0cc60b3a08fc20500b20a6c320860901ee104c29e8543077e1f5400a802d01aa04440b1824f0142228c51540f78a7a0d848df83bf00b200b40fe80d5014a081400a80010412) (ReplayFast.packedGroup 6 0x10040b983f51cf6484c7c4417f813615a40bf41478d7e14ac0a3869b0d2e206431641478d7e168440288031036204c0a344058c3e48a494b843a872b33ac7318e351cbe117c73340b18162366c6cb83951b3d02c621b80b11fc10e5e6b18e2b0d5e0e5c7eb412d825a15221f7c3e7021d0fb604d832887d30a5470143e5a52a105a1ebc47501360f5c88e43cb8a560ed694293490d362c5a194c0af1c610bd616482f5068a0ca406a42f585ea17ac3698703106637bc247817b216e1a2c321865d00bf0a4402f818709350d5634d865285eb17ac32485a9068a17ac369942f0d16123c06a405f85761b4c17a805f28b90ca616485a90bd61b4c5ca8648814f01c410240998132029a18dd0b303ed031e23780c680b3065402c41b591c606d2150c19b13e104c62c8813080ab05ec02a40438052010a11ac4cf054101be077806e821308d40844225844a0ed216acaed1b5507d62d5848483ab062c03889a8837715a44fe412d883e2d1200dc01b077627c4096904106ae25fc00381d51402123c051801b077627c4096904106ae25fc00381d5140204dc04d84b902f6183c0dd89ff0c0e5134a1583ad030e02820ddc5950c2e07d437a9121216e102c16481ba83eb14a4715412d80360eec4f880a313f21b5c500812d06ae25fc00381d5826e15a404d9195132d04b64f886db13fe14a436b8a010b2a1244003856908da3f747f288ef0dea381c1aa8fb68037028c4fc89f503aa1b5c36d8a0113fe006c24880070ad211b40a485990c3e3f7200dc0a313f2075436b8a010caa1b6c4ff86a30d7a27d42bd8137015e0d5c4bf812d00360f5480f842713ae046416a85ff06510756820897f03ea280409b89f5014627e4057865503aa001a0fac5950062123c1e5401b814627e435e86d70db628044ff8655277215ec09b87c90ee61e9c695831b237e275c16a801a837b07d40de40e981d23bda1eec60b1331072e0e58208805700ac12c43db90a634dc66343d99f3a3f7c7f386231fb505460a883d782de40021e9cf0f046e39f2083c6dd020d0f466fc83690a91051e0a3909a879f16ec33381ac879315a437f907b1d7d0d460fa8208806f425c01b433f8646457417193ab0efa1c6419f40f595fe05d45258ad7032a0ad415f82c915d62bc41a88b0a8003000407a4065800201921e3c84d093103f642680fc878721348e34277909a09da1dfc0010821039600080e48017000400543af909a111a1d4c84d09c10e360008caa870f213427e43838002161a101c84d04050926000824885fb000417e437b909a28b21abc00106ad0dde0008fcc86e700047c0435d909a3aa21a4c00116410cfe0008dc680af000402b433b909a23e2199c84d11f50c8e00091dc8643000472e427b800209ea13cc00104f10a8642682a083c721340f1431d909a0c82182c00112e50bee0008fb085eb213428042df800223b2165c00106750af60008d20856f000485442ab80022092153c84d0cc50a960008bce85472134467429f909a20fa14ac84d10c909fe00086ec84fb21342ee4273909a15ca12ec84d09cd04d6426813484632134262422d80024e9a114c00126f9087e426829e842b0004857420b909a087a104c001041506ae00081aa840b000449441fd800224520fbc001126507be000893683cb000448c41ad909a06b20d1c001127506860008960833f00044904197800225020c5c00112590606000893e82ff00044aa4175800224e20b4c0011289059e000893c82cb0004488415f8002244a0adc001124d0556000891682830004495413b800224ba09cc001121d04de000891a826700044a3412980020f42093c0011291047e0008924822700044a14107810a192a02fc08500bd03de9f2808503ee36ea07ac9a515b22b8449a8a47083a2b5206bc0d71c8d03ae62183a120b5038e000911507a1020636c8323211e07fc246407785063502011c023040e27c2011c0e3141603641e082e10002020c1ab802304ea2604171877d0e32020403b833a8103394404040d980022472041c0e30105008e07180230107465c505402381c6008c5054081a0ae2f5203bc0591409008e1e0808105c2185c8a0800106ae497c3be87191dee3c740ff863f123a01dc011809b06750206040800101b2020c4a940d98102038c06c808317f5036606c91fb141d03660cd80e305c203ac8a08bfb07821e4c06c40eb8102020e36c94c881030b8430491410c261a8c00084d90102283c5088ef720820d5c31f925f0efa24740b5876081030b8430491410c12184c26c849301021acc35586a31dee18fc4cc848f19a642dc114808303fe09ac5c283490442180444b40e3895603d498680f701d63f0c30980e301ee03ac166811281ef038c07b85a9121903de07182e101ee041c089c19f0da203d4173877d0fbe4c3441a80e309563f0c0bf875b054611d45ec410785960a6a07bc0f5261a12ac3098fc281eb0b8413a914101d716a422b40e3942212ac17080e3228221b41ae930c81c70b8436c860901c609d435c85a919c9038e508883510da11a45ec8a1110da12ac17091b11a2103665488bdf00b22faa011c023019d035e042872281ab00041e940c7832e48241f283990f3d02f600083ce8097022c1cf84f30096278a044c00f1149021e00380bd058e23a41b580b506d2022416682070e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x35e41d680e5042101fe00b801f07ce0ef487f8e4500520eb46ff401f802e0ef487f85a9075a3b0c00b85a907820ef413a801f00fe0a3c0488ca903fe43fc7b9821d010d024600f807f051e005c1e08275077a0b2450880870c0e14cc688886d1415021e00f85a900fe1b64126864280ff16a400b845d077a008c1d690ff1d85019e79d834d1e6501960c288de80870d641a78f710849007e00b83b1075a16a410383c1077a43fc14c829b00464e0c00f89a71ee6098c2d58093058e0a9200fc207078209d400f8043261a015609b8071132d010e4d1807102b5007e10383c104ea0ef487f8e010a5e268c9868996802f16a4003801f002e019c103803303fe010c16482c706de16ac1e281ab00ca472c02a8439043a06d421e82fa803f16a4003801700860b24163820706de01fc2648465002e081c02182c706ae019c019824b049a09040ff82c904ea08bc1b783c503ea125c10e9345022a01ec42593e920ca3dcc0b98e330206155c0458273010e007c21781e70c2e141c739408786ae27d441a8aa70a7e068200fc27523020c7c3d587a30efe1f5c1718a01065e45b41458b8c802f019c1e686df002e14d400f8039896e00e200fc067008609342d483cd002e14d4a4b84ad03fe10e41b78275040e0b1c0038033239600a40ba8e5706360b7c13f877d0f5246040438a4e802f16a4033820700860b1c0ff8007079a1b7c019824100463af468180171b8a02448e5810a802f08744718389002e007c5958318821700a40728e568123019c1038033008616a40ff82411d7a0f340118d030992307425b81f504ca02440c884cd04520c62043c0291072068a033c08700ce16a408b810b06d24f92085c5a900ce045c1e281ff00860b241638207010e0f9c1b781b908720da487a82211c8a020421782ab065e144c085809b10c62a9a08bc04305920b1c103808707ce019c1b7807f878a0196014806500fe295457b82171635021e08781990712157426a855326fe021c39a806900ce0d142d4804306de081c16481ff0646450c08b8cd90052019403f8b1b0c8a2b3a08bc117072211347b241178b2a1074a10856d1df9019e87f810f040e43fc2d4804306de0f9c0b981170372049430b8067004607fc16382b50592059c0d28e1d084614bc22041a58c2e0af426f84bb00e2026c23c8cf5132d059e1f38dab057a137c04d821080cf019c08b4125822e0f9c87f85a9008602044d381ff058e0884722845b1a7618fc011809b0491045e1f390ff0b524f9401483cd00860b1c08b83fb0c92269c07283da822f0d240bc81170c920f644d341179ad60fd400b872e816b43fc0c3810e808716a402190ff022e049418383e7016a06940b38022834b045c09280b5008643fc1f3830703fe34ec9f2802902ea059e2138422824b010c08b90ff021d010e0038043022e02d41b4808c816b16a4092407fa2ba29241f08afc808716a408b80b50085019e0ff8438808716a403386ab0d46045c6d583c5008607fc103807f07ce05cc77b8e1d02ce4f94851843904d2333c1678edf03de0de41fa841104de39ea0b3c02902ce0b7c04d852080ff045c08740678086081c2d581f518c606d426484531211010e2d49063022e021c033810f07de4f9402180b50052021c6d5842102e9010e04393e507de00a41e2820703fe0ae403280b51dee021c6d593e507de00a408780430c92265c1fd833f08223cf2021cf5f008614ec24583e306260f0a033c11700ce07fc17682b908724ec403f83c5024a02046084125822e02d203fc117010e07fc21c82ed079a0494681802280cf019c1e6807f022e021c0ff8f7480cf01fc08b8087040e0f1403381ff0872008c15683a680ff045c1b7807f078a07fc092c1a520c6428c6508f55062d01fe1f3808703720204722820703fe0b34092807f0a2610bc19790ab229d045e103830304ea1654019829b05221b643048c6311c60e2400b80270552045c8fd848b26c20c040a283cd04620e1c3278f7b0b9a10042688f69088e4fa4425906507be4faa223c9971352266c01487c48553081c14d86d9052218244718389004e318c18184470bb633c481f82a9099247341674447840e0a6c36c82910c12238c2c1827d0b4a111a048c38918fa007c01380911b32064221ec09103210c0e10381ff043a0c0c47186d905350c0e0ff8389003e074427f913f00aa10e412d809118fa06448518ccf087a087417682070a8e00cc80c86170db233c425282cf0992114c0d2815d079a0d14181444993aa11cc00343038b2a112400380971c523cec79e810309d614c43f887ad24ca3caa04bc30307423a2c6dc8f19012e3cba181ce251c360c0c71044499e66001c79b83a11c4d111e103829b05221b647bd40438052010c41a907e88830c6c0858a4f0136068a21cc1cf088207320f7c4c9183a16ac0d58c9282cf07bc41a816682eb0dbc0ba82070542502457881ff07822b2458091810f561dfc17144378156034221ac6d905163d22216c359016110ae6c683991b61109e20e83591ded04260a6867502110d361ac834d1be10a164e4828513e9086658f8218884b0d3c0b98fca872f0fec1cb44239bba4e6c210c4491ded00b6016822c883f08bc300441d883a3bba008cefb1dfe3bc40088ef4883b3cb46d5403b829a00ec91644138cae406a208c3a101d6) (ReplayFast.packedGroup 6 0x1c94282870b0dd2205429885d90ad248b4766403f9d1208dc7a1403b9c3a01a420e80411cf63bf401f834509e60c3c3c3878309d21e3438883071a263bdc02e80890b9a021477d8ecb0ff213cc01f85570dce40bc01d8827171215c42cb814b0086104a044c3071a2639ec01f8efd09e60c3c3c487c11dfe3b2c373882715f21ca42ea843a80bb01041a28efd00ba01a420e82b71cf613cc01f830f0f063bfc27482011db602247658121a5f60afc1034089860e02249cb405d80d2107415b80411cf600fc1a28efd09e60c3c3c187ad1dee01741f88ef502423b6c31283631de1048612392af01130a743738eca80bb0c1c6898e7b1dfa13cc77c889d01122352020cef700d210741a280411dfa13cc8f3919f00ba048c75a8ef106121e0c3c788c502aa3bd41fc8eff284211fc12283f31db6048477c4155845e11fa091c695083902d605a8155024626b210ec8dd13450866a78826b091e09da10bc37f00c108267588faf1d9504262788108840f07ac08b42059b1e045a0ffc56d097a13042ea8eaa814f103c0f34017802e029a0fac01706a1072e00b81ca83df005c5064001802e0002071c01701c5007600b801c82db005c0b641e7802e269204cc017013101ce00b807283bb005c33e41d1802e0c2a0ddc01716dd06d600b8450834b005c17e41a3802e0dca0d0c01713d5061600b889e82eb005c7c24173802e34020b4c01706bd059e00b9156825b005c1b24129802e538a092c0171791045e00b8208822b005c371410f802e0812085c01714d903d600b89ba81cb005c5c040dd802e28fa06ac01702d1032e00b8a7e817b005c4e840b5802e2782052c0171785028600b8b86813b005c4fe4097802e02f2049c01716f502466f487870ff21e34388878309d20e7c27892e1002a48ac91694d501961dba043c0170719020e00b80d48103005c0dd8a0080ff005c0038a3d0ad228e2030c0170251010e05680a925f1008e34f8f44804317ac06e4017808600841178275002e0f140308023058e03d2011c0210086008c00b83c50b520f046f3807f0bde353c6f640618042010c01185a91bce001c2f78c19010207fc21a40178042008c2f78017004616a401081ff0086379c0038c19086a020200bc02300c2169c1de85a900420b240ff8043051e0c8c36c800704ea005c04186431352265c2fc86030c0a1b144369345035a0b9c4dc8b1b06961dd42bf824315dd020e01185ef0041018602180210046379c147800700fe16a413a801700c2005c010804300460a2c1e68f871bce02040034061918e16f4a4c80830259008e0108043040e07fc14c8023048221aa011c07f00c21b7c8208043040e0a6401981ff000e16a40439323078a18fc0118249013611ea043c0610086081c019800700fe02041e283dc810316a400b82d280c3010c10381ff000e01fc13a8061065e0aac2178081037235bc8b8809b247a476a040c007002e010c10380330b5201fc03082d31ebd01860218207053200848df82ed0005008610381ff002e021c0488021010e010c14d86d900fe16a41488f7b00660fc480f8081078212dc011806105dd008602182910536182436c80210b523dec2f583c50b4e40fc04982b9092d024e00b808701230284003408780860a4414d86090db2008421f85a91ef6005c048834507f609f41ad853904b6021a048c04305220a6c36c85a91ef600cc011800701070fec03f85a9002e024a010c04305361b6403f85a905223dec2f58033002e437c1678021012214cc889808107f6020c049c42d072d0246021829b0db216a41488f7b0bd64104167408180fe005c79291128043010c14d86d90b520a447bd85eb059e051486f85cd0c1200cc13a80170b2a00847b484d118a207d432784471e4a0e02010c04305361b642d482911ef60fec021829b0db216a41488f7b0bd60b3c04080330b9a09d413e85810432193c223802103a2472c003402180860a6c36c85a905223dec1ad8017068a00849578087800e3f64021829b0db201fc2d482911ef60fd420086170066025a040c04305361b642d482911ef617ac1fa801709aa160c1fd8e85191901fe0038017052501d60388e008087010c1f780170b36010c087807f0a3e005c03a86d90c963dac324908f0c0a16e427d8cfa80eb020403a807f03ba00a41e289a70c4e18a44d1816505fe1f8c3bf82072866265a03fc017010e061c03f40878b521522040c0810086043a040c075002e061c04081dd0a1600a404383fb1fa2399c1cc8fdc810f3f4c324809c8103061c00b807f9ac63d0203ac017008610ac6dc4043800e07fc2d385ab0e6a081c87f83bd06c60dac1b48069002e4cfc1e89355014a321431482bd104236144d391bf0dde2d040ec8075065d007e1658daa802f010c00f8017077a02d2021c01f002e0ef487f83c100fe081c043810f07ce010c6d5808127ca0eb40488f31118d024692d89a7237e10cc749408183fe005c1de90ff003e01fc08782ed01020f049c18d3a810f007c00b83bd21fe043c00b801f077a081c1e083e7010e00a4a048023228232145714087802e0ef400f90ff27ca07fc0118d3a80ff007c00b83bd21fe043c00b83bd010e0f04048820700fe35e2043c087003e0fec77b8649040e106a048c017077a007c87f8e44810f007c1f38017077a0f0487f82071c8a)) (q (ReplayFast.packedGroup 6 0x4e4010800b057e0172010c05f027201cc0c5807902b6043c033815f02ca008402ec137034e452a010c10f00020504143805d004101e6039818b00be04e403c809305620792049c72901130afc005407980be04e48a2813680e701cc0034067800e019c0c58073801e056c02f813906020b0c09b82c9045a432a033c05f0272043c003856908f207ec09b83570191017e087805f05820c8c166818b02b60ae40f286570172001a02fc88500be003c0c582c70016043c09b91fb0282069c3ff405f801e062c087865703ca0acc0038569058e47ec11681370d2e041202cc1e7000e20e42b4882f0cfd010e02c871b21d900862ea8146801702f400380670086008400589c30776017c0fe855100e607ec59a407383fa019c04d805f032a0ca2033c0430042002c4e18d2309061b8482083bb0002274c02f86bf03fa260c5338a690ad215ec0a4865506e2166430f87a70c3236040c740218086002c4e193af00422b64010805f0016270c0fe804303f62b0c4428551148d0086021800f00be002c4e1800113a607f429584c7004206ec5b38b6b08da3f942488a6303f62cc2010c1fd0086002c4e18001098e274c295805f00e243fc0108e090ad20eaa02fc0430016270c37090410086003c53781fd032a010c00589c30002274c00780a103f62b8459b80ad066e202c38c80cf01362df2005c043001e275402f800b03fa25ec3da800680bf002c0fe8043001e0284085913d0efa05ac049400b8016010c1dd8043001e275402f807301ca2dcc2b4806680e7017c4e986c5028a002c1a281fd033602bc05e857b10a250cc42d85690efa1c643d4807880bf010c8fc846500e602f40fe819b05c2032402f856914a101ce0fe819b01ca07c45b9406783fa03940cd82e113a60a14708852b15b5017e0fe88eb000d002e4c880bd03fa010c007819b001605cc7bc816d1c21002e0fe8043001e017c458877b100e002c7028007013601cc0338a6e80e747ec021406783fa1ed42b4940514c5017e13a804305c20ab43e6405d88ca348a021c1fd0086045c16189d500ba010c4d5405d8582017c05680bd0afa273c0ce86cd148e512c02e8a630ea2202c411904f0d1a16840ed81d914c2274c146802c80bf273c0ce80bd0d9a473c8b5899080bb02f44e787df00ba43a2021c1fb008501761618a6a8087017423289cf00ce010c0a2846b14d60c0417a83e916d5010e033805d08ca017c17a804280cf017c16689c3139e35144bd90cb000d017e4e7844900bb273c0fd90ad1385015e8478085285d010e16683e914c500fe03584368063026c2c6402d807636aa013cdab007643fa010c083001e07ac0b681172202002c26381731c11000601080010d56041ca1740018042348c000802706ce2dd2013c1a900421b8406b8d2300020eec1568027057e0b040fd82b11e9200b401880850a8606848fe84090c06038c1f582788063003c9f2820f03cd00b61b48199056e001c02b8907183a3c92013c1a90dc200840008d2307763e9c0f183ff285e338c05b855e8003348c0d4802123f63e9c016800107fe192487f8585057e46a41c5803f1e4a0b2a000c2bf03523e9c3708021055a003c0fd82b1192a47ec06b8341005a00c40008027010a33644728c6516cd009e3248ce30e7243fc2c2802729ea002c01fcb45000d00c637081a9004207ec15682b1044a04bc01081a9020e181437085ed0546021484785cd005a0ab4691800f1e920ac41128ead04ae440407b818d00e500b60108f13030e1922010c28f1f820a34156401f8d664d9a008c52f014d003e00785f30bd645e46a28011000d006602483a12641004600785eb22f217cc14d800f0022123c255803b1dee36ac00c840106b60fd473d839308220c4471f4019891e04f2008c48f0022006400f813d001e17cc247801905764e8c36b84b902f6007c00882c30bca17c404b821f0bd6124c848802d16b608648148d0d076e16c4348401f801e004416190ff0be617ac456801e80330044161800f0be217942f585f3091e1b5c2498d6b07ea485c25c801902f20aec115813f000e0d5c0108b5b13e2260406c8a0908de14fa010c3f5030e0c1c04b83a500420eb41cb80b1084e0d64016839480430844033802d0742109c7d14011891e348c485800f891e1b5c345865d05860b2468c90b71dbe12e40bd800f23fa017c010400f891e1b5c25c817d02f6003c1dd868b0cb6197416182c90576346485b8edf0926081480c8011006210a419c93a503a500c61db83b90716224c8d484068023132c307851b1cda224c1dc400f891e1b5c345865b0cba0b0c1648edf012e0e14018829501e2061c1ad831306f60cec80c81cb21223bf40758006801b004477e400586d20714719803b068a00147858e891e8600fc3b490b527a60d8c3c1800d01b6130c2d68f170f1e0cac19683a5081a038a002c3690c9200ec00283d30046003c020c39f0885003e01d822f025e102481b82b1115900161b18369038a19244e98e33068a00141938e7d1d16383c18787831cee13a4090400586d207143248e33068a00147878e2f042a232a002c369038a0c9c719803b068a00147168e1f1c4e38843b490b521ae046c9e98783001e0034339866f0b5e13a43c787910ea64be470c400586d2071432483271c660d1410a88cb000a3c3478087210e3e) (ReplayFast.packedGroup 6 0x35c01cc3610082061c0fd80850092018415680390016039c0538ad31dfa0e7c0034039858e021467180570a86061c02483830406157c1b78061055a003c0fd801b0a3e0d5c01c8227047a279436282e9004201d43be816b219100e60428ce300ae150c1c182030abe00e403040498082061c0fd80850a7a150c0a780c31b1e0eec03782c9058e023c3048e4b0306012411a84971d92034c14f404980360d741be915d00922862047c2c7056a021429e818728ce4cb40d581910286113c07c406f830e008c042853d0016039c053808f003618241368a510eb20e748ae4041830e07ec0428ce300ae008c0778041048a01bc0618d8f077606f4369809904ce093c1678223053e0dfc8f140998046091429e808fa8ce4cb4230406f80c20e0c156806e808304c406283830b6d008e01182b5057e0b1c08b8187010a008c03982c906c2010415690c4808301847e2814e8047002c04281870046001c0208e1d073e3bba020c04107a502064ff898b148622044f7407583ce00841cd899c80e32844036c56905950166286811d025500c636481d102ea2f2a00cc04900320cf2017cecd1e123c346258e1e802f460c1274011804200c40178011068a131c02f8017081e0afc036801b001e0754038841b00b101c600781b51f4501b600d805f002e103c00782750042066c0da8e108023004415f802e80230044018801b068a12ac04c802100ba03740cd8007019615a44c5841b1c2100461a290ff098e00446db405989be1ed44cd402f80b20d1487f802f203236aa02cc02f001600c4007801700be103c4d38059003600840ea819b0baa01b202cc00b00621b8402f89a7001e00840ea8d232082119402c8976805f002c1a290ff0062003c26382751a8a02fc0fd8099056237d46db801700be07544d3898f133e1754017406d86aa13e202fc0710041005e00b81e680630d1404140258536351409e401b803600c40038021033a017c239809d0102009202fc01b14010096378869721e1006e0108025059a00c400d805f0602029202fc2710d9a0f5c003401b804a0b34018801b132e4e1416482bb0016027417a86cd00be29d405d800680bf1b341f4829508ca001c87487d722d61d9c3d18371017629cc52e8a792386164464d8a70807f1b042b4847900bd00c600d89fa804b027400d899713fe14ac01289fb004227d463a8031000d009600d89fb000e006c4ff8125013a265c2958323004200c483b910522d600944d7403188ea11cc4bf82cd140100960108025000e006c4ff8125013a265c2958323010200fca0c8331217e0a640a782cd06de25fc23a803101364a6c0b78e430d2e11149ca403f810202742b1856710fa21e4010801b13fe04944cb852b06460cbc4fb825927a202dc31585fd0fb61f742bc82cd09be1ee438b84750062400c04d803f02e202a403683e502a1015615a800a804b027400d90ff032606142638997004a04cc03a8ba4804b006c4fd801b024a0c8c87f8193030a131c25993d10fb61a6c40d863122820154700401b8036009402a89f08037006c04e8025001e265c003808f0a3e14b40c08a1105421b042b48159173e47ec53a809b1ca2154423c87150e322ce43d0881310160e8c2cf836f0d2e0b6c67e8676811f009404e80070036003c04781811422032c8fd8a74811f0274003800f0146023c0658a00811f028c00d808f000e009404e8307001e049c2b480cd21fe0282066c00f024e001c23c809d0ad200944cb801b280a202c3b9808f060e23bc7038fc7012e120c08b81131b1e4ee41ea86e48147006c05191fb0275028e00d808f004a02744cb80a311de47ec0038307001e2a0c2b494051f8e202c04b8719075a404406640a3804a43fc00d8007013a003c8fd80a31505006e4ff802521fe006a065c5690669006e01284c7030a027470089f10862006c4fb40a38ad23822047c0a3132e009404e808f0195033e08b81f503962bec1e7858a8197003c003818713e214b40408e088147023c36d809d001e41040038deb0ad2049c541809b1b25023e87f8025800e0eec04e800f1402028c4fc800f0146009404783c9132d023e5e9808f178a2eec360858e804b0eec8fd80a3001e033c065809b01aa049c0cb80250225032e0658a8314f2009453d40cf801e47ec067813b01962a0c53c83570651033e8fd800f06ae008404e8a0107da27d2062c543053e0d1c2af40a3813a028c1ab800f004228044bf809b06520eec4fa40a3890e031435092c723f227fc007936101460b1c5008997001e020400585d51c2a0a6c01d802d001e033c7d2851f07ea03049f140cf8016385414d85d51f4a43947d140c7858e002a012c025161902f60148006816f0c844cb83cb13fd02c6126824b04823d0c74482011dd101460288342815f0bac01640118c2e0042053cedd1ddd02861a98c9e8047008c77e40798996135428885150a320ebc27a407384a604bc005405f82d6202c4179128804b0094405405d9486003c51d40218042062c02e82c3026d01760b280210316001c02e815b00be04e433080678592002a010c10f000e01740ad805f027209ec01091e5023d0176007818b00ba00040a08007021e15a4010811f00be04e489786ff033e20b41dd88072406036202ec0070042047c02f8139018e04da010c10f00e6062c033815f00be))) (q (q (ReplayFast.packedGroup 6 0x724029902900524f941ab801b01820fd427d82210042173403d83fb000e2e141e3809b074200744c6404180524f940f588211fee36ac77e8ecb1db639ec778806b0362023a006c2c7056a045c01981c5134e4f941108041048a016c19281c900a607144d393e5205203040228e45268a0fdc1fe8b85078e0d6c0069423055e137a02dce3303d620847fb8efb1dfa3b2c77f8edb1de216cc699404180e60834040403385d6005c041807f23f600cc00b8082806701fc020822f001e0b3c36d811705223df45bf85db04be17b4031401785d600cc1758016805f00bc7874017802e016c0308df302c1016e0328041045e1be200bc0170802016a00bc06500b60fec6989287002e0c4c020822f059a0c7403a811680b7024c00bc065008208bc08b829b052207ac0f9860904b6098400b8c7b00b618f4034406f845e01f47b79023071e01bc6f4866d0f060b3c274928c80df01f47b79023071e0e7c9cf406585d6045c0f5806500de0d1401493e91096419497d874b0f1637a49ee83fb0127045c6c78041045e3df4030407596fe07e2032c2eb022e006c0378041045e09d413f87790ebe01d407f823f04721734106829b07d24d4c60c806503f101d608b81eb00de3fb401493e927d6212c83283a10aae4bec84987451d1e053439d8da1038639d2037c2eb008201d4037801b03ea03fc117827504fe1de43af823f04721734106829b18323f047be8c9b175501be17581f500ea0104117807f22b601bc31b8b1f07f6162c1b686670a3609f2037c11703d60104117935125263df40374075868a0104117827505d6006c13f87790e7e1d7c04983e9012a03fc11c823f036608342e685b31832237c01480ed008a01d204ac041045e0bac049811703d63f0412d860900b618f42f680ce80b708bc7be805a81270bac03fcea7008101d62e6801909a238cc0dc81df03c201d479b8e2d1e1a3b5c30f840501163d3c8a288a480eb173400c8e3300ea0bdc96a87830f0e1fe40ff85230a561cdc2b08f4e80eb17347838a991e12387c0598ecc80b74d44811805b00df0d1403e9023071e4bec3a580090f1637a47b7835b265249e41d2806080b73fb46dd8da11b1a36a40848db48083010401440538042001c04d897f131a218c4c440419462002c126824b048201040df805300ea016c04c8007073e040c73e8f07243a3c3a02dc0b11e15014e0df8dbb1b6636dc6d48da1031236b2020c275058e0afc00d827f0ef21cfc02081eb05920934125824100b6001c03080831b1e0d6c0dc805303c201d404c83a1106a01fa02dc275058e0afc00d827f0ef21cfc0f582c9049a092c120800700de025c6c781b903c2077c04c805b130201d40bf81ee80df3fb413a835b0776014c03a806f01320e641d08103013a024c60e84b7012902767408f1f243a3c9a04ccf371dd60384745409583b60e840818093096a13240e08f731ce6487473a40939e663cfc90e8e8680df38cc7a08ed5011601ba029cfed1b1a077c6dc8da91b42369c6d781af00a6023e06f82f906e901d67078e2f1c3638ac90e8e2680df07847a18ee91d123b541d98f1680d30fd427d82eb03e607d40e581c904c216e40d6831511c604d404a80fc80c742041e7405b80be00a202bc28901010126096802302d1010e9f28028807b008c642403983f600aa014c0390052268c00d80bd22b900a6014803983f600c2014c01b001e00840cd89a903ce06d400380290191005602190ff06d21b7487f864b0bf20d140fd804900720824045821b0aae00ac0348f6919b2337401e89e3002a37a48099401032a02b406887830afa1b0438984e901e5012636e805b192d010e15f86dd03f64f9424a8f6300f2073a01cc2eb19a100c616181e70062268c01c802b0afa06dc4d44031800e0084370800f0056079c4d48551208225da015c031022e0b0c4df8007022e00ac07a8001137200e4021402b805626f2021c6f10d2e02e2015c0070042045c07a852b005626e416282c3137d00ae015805f1362010c1dd89b4808703d4010811700860b044bc402b8c2e00ac00889b0805701244dc861700c603d42958049005610bca0c8057005a010414b402b81ea00844338039068a018c1d2852b00920964315928500560ed43ed87dd0d3615dc2bc81710156015c3dc88070b3a13c4a0c89b708321c3c20b406381ea14ac02489b90042129c4da4057843a0a0405a4049822e01040058287009202bc30b801103dd012602080490a56002c143800b0baa069c16c4049801e26fa020c2bf022d00e60ce80208063045c0188acf00722214522403980622b3c01c801b000207dc0ca8145001e2b440f38acb06360ca4566801107762b2201cc1f703ce00c4567800f15a21ed45654031822e0b0c56882c1148a024c1588ac4804b008c0c3808519de00e43529041034a0974127811902c6008c042800b028a04b41a28187059a0ae416092c50036351401280310646029c07382d105ca278c0bb877c8073044408681a5058209743e18d4500c6093a011c085004600e41638ce305720b040ae8163288606940c3825d080607e481b806e8073008c042853d0a86061c02b8ce300820d840248117007251344ef87e48073061c2a180850046015c02080490072045a024cce305861b741d4885f09ba157c10b9165092e100a020c001022e) (ReplayFast.packedGroup 5 0x1c31c853d0a86002435681f5077e013c1f9801f06662c3a004c5430a7a18e410584a3054e2c3a003c4af000700140c38003008e031c0a288c9009e48f4040853d0a8600248118f6f00fa209c1c74003800a23240c38007006e150c29e8003068a002c03780471a5a002612d84092312016c9ae40079d4e000e00d8003000a23240c380290c8218e413a851f04fe1de403a873f03c206e401583770816120c63181608007001446482990052061c103812d0252006c13a851f04fe1de439f81e1037200ac00180610812102c241800711263c92002c0090582001400680690129003600b8043002e001404a80090072019420f8e91001a39bc1b68611062a01fc0f6400580120b0400b8009000a005401440058012024c00b8063000a00ec04a834500620a1c4c5807911ca054c08082b105860da44f78cd91486337439481e880f301e43934063802e00a49f28009005200e400b8063001200e415882f105860bcc0478029002e0054748809907f613ec6918b8500f609cc7228d270a2611e48ed40998012005c0148221002a071410a898a812b0224004409380720022047c1eb0ab500961178024806307ac0184059845e016203cc22f00f1021e1179052801707ac04340038006002a015cd8f005502060f581a480ff08bc16e4077979a00aa03ac1eb0346002a035c1eb194101a61178bae80cb08bc8d4406383d63dd202ec22f0b91016e919802a809f08bc7e04045845e4c7a01fc22f258900f6125800a801b07ac0e64009801200cc01d800d0016008600d82830051007603b801a801b00cc01e800900660b1c164803b003600a40b382bd09be0a24521803f284500260048033059a0b24007866d11764e14019801b022e351401482e303d63bec77e8ecb1c3a1df427585570fee1f7c2b594d50a560e8483b8304801300340048f69068a00cc00d8117005207ac11082831dde344c77e80211d95002600e800d006619241fa801b022e00a40f58221050639146d58efb1dfa3b2c77a92fb06b61d2c7788009203900760068345006600747b480418036045c03b81eb006b3bf47658e1d011a3bbc010d2fb0e86027a00ec35b003a0454006822f0066045c6a2802903d636ac77d8efd1d96387477893e509d606c497d8557006a0be402785050e8e0dd43f380db042606f476d401d801a045c2558345006607ac00d81d100ee36ac77d8efd1d963bdc70e82e509d606c497d80350ef21d2c3af80090f1637a4777835b1de20be40278505203a0dd47fc8ef504260fd411d81c50ba20172006c00b006600f400582c7056a003412882471fda045c019802100524f941108041064a)) (q (ReplayFast.packedGroup 4 0x3632002c03300060bac2638641040e006c28f8275010600143a0877b208209fa002c02900060012003c003010500160f081b90056025a001c00506d6001404280090072001c0058003000a009402480ff030e0d14158803f09a203ec07482d5014e00a420f870501ee500c0068233082a02447a340078006002c0028007005201cc0048039009212fc15882f1008a075c02c806b1cea08dc7634007801200e416b8003000a061c28f800680170224004c00906d60012004c005010a002c004400d89a233bc1a2802d1dfa3bbc77f808d1c3a3b2c04f8eb505ee06c4373809101161e340268012801300140c38cef001203fc0018023018e01540338357068a006c10381dd0efa1cac01a80290036137c7518289218e290c23c942280130024005c0050006008c0c38345003a3bf40428cdf00810026002808500360b440338055018e00140018023030e147c039820d0052015c003c345005a39ec77e8eef1d96012c70e400385d600141b58003007a00140c388c919de03fc13a851f068a081c00d84d1000e05140ab816305720574027923d005247e400c82550a7a0c8c01782e3061a1de43c187870e7e1d7c80287f903c208fc0e381b90056021c0288f191e2a388492c8ece800f001400d8003007a03fc464827504fe1de43af8239041a) (q (ReplayFast.packedGroup 2 0xa400280090042009c02f81ef1dfa020c0078070801300a400180050012004400580891d75002e0f784c700522a7c77d40098112019c0028003018e00240f78a110016282c15689d9004e01b477e400b803645144c04009818e081c0338029000643fc002805f1b66002406b8077235a061c6f6400980a6) (ReplayFast.packedGroup 0 0xa000c0048001002201740054001801a0004003400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31048 : (runProg 6 (evenMask 217) (s31048,get4 s31048 0) p31048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1216 88),(R (R Z5011 u12 12) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2182 106),Z5788,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3037 63),(R Z6875 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4081 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R Z2373 u42 42),(R (R (R Z6035 u18 18) u70 70) u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u94 Z3210 94),(R (R Z7045 u18 18) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z476,Z4680,Z476,Z476⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,(R (R Z7248 u18 18) u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4911 u12 12) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,Z5563,Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z6681 u108 108) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,Z7648,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1273,(R (R Z5030 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2235,(R Z5813 u102 102),Z2235,Z2235⟩,⟨Z3086,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4114 u12 12) u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1469 u30 30),(R Z5164 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6102 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7129,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4743 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,(R Z5302 u84 84),Z1783,Z1783⟩,⟨Z2652,(R Z6302 u85 85),Z2652,Z2652⟩,⟨Z3415,(R (R Z7268 u18 18) u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,Z5713,Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6731 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3672,Z7684,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1315 94),(R (R Z5055 u12 12) u76 76),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2317,Z5863,Z2317,Z2317⟩,⟨Z3115,(R (R Z6977 u70 70) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z343 79),(R Z4242 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5192,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2514 49),Z6159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R (R Z7184 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4851,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨Z2685,Z6548,Z2685,Z2685⟩,⟨Z3512,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z936,(R (R Z4966 u12 12) u76 76),Z936,Z936⟩,⟨(R u104 Z2064 104),Z5743,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),(R Z6780 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3729,(R Z7774 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4052 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,Z5102,Z1375,Z1375⟩,⟨Z2345,Z5981,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z7013 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4518 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,(R Z5234 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4879,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z1850 104),Z5537,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2755,(R Z6611 u108 108),Z2755,Z2755⟩,⟨Z3572,Z7601,Z3572,Z3572⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z4988 u12 12) u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2108 u42 42),(R Z5760 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,Z6839,Z2992,Z2992⟩,⟨Z3763,(R (R Z7846 u108 108) u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5016 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5795 u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z6881 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4086 u12 12) u76 76) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1412,Z5151,Z1412,Z1412⟩,⟨(R u106 Z2380 106),(R Z6054 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3222 94),(R (R Z7050 u18 18) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z484 u42 42),Z4714,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1733 u42 42),(R Z5275 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2610 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R (R Z7253 u18 18) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4917 u12 12) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R Z5589 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6695 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3637,Z7656,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1285,(R (R Z5035 u12 12) u76 76),Z1285,Z1285⟩,⟨(R Z2240 u108 108),Z5823,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R (R (R Z6913 u18 18) u70 70) u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z302 15),Z4138,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1480 94),Z5169,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),Z7148,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4748 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1787,(R Z5308 u84 84),Z1787,Z1787⟩,⟨Z2664,Z6412,Z2664,Z2664⟩,⟨Z3452,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R Z5717 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6751 u18 18) u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3686,(R Z7736 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,⟨Z1324,(R Z5062 u84 84),Z1324,Z1324⟩,⟨Z2327,Z5870,Z2327,Z2327⟩,⟨(R Z3121 u108 108),(R Z6981 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z354,Z4378,Z354,Z354⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5212 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2524 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7189 u18 18) u82 82) u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z680,Z4858,Z680,Z680⟩,⟨Z1821,Z5469,Z1821,Z1821⟩,⟨(R Z2695 u84 84),Z6559,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3522,(R Z7303 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z960,(R (R Z4971 u12 12) u76 76),Z960,Z960⟩,⟨(R u104 Z2076 104),Z5747,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2958 113),(R Z6813 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3738,Z7791,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4062 u12 12) u76 76),Z141,Z141⟩,⟨Z1382,Z5110,Z1382,Z1382⟩,⟨Z2351,Z5999,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4542,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5247 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2541,(R (R Z6204 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3320,(R (R Z7224 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4890,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1857 104),Z5543,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2767,(R Z6623 u118 118),Z2767,Z2767⟩,⟨Z3591,Z7608,Z3591,Z3591⟩⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z4993 u12 12) u76 76) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),Z5765,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3002,Z6845,Z3002,Z3002⟩,⟨Z3769,(R Z7852 u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1241,(R (R Z5020 u12 12) u76 76),Z1241,Z1241⟩,⟨Z2197,(R Z5805 u102 102),Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R Z6891 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4092 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5155,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u106 Z2387 106),(R Z6072 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3234 63),Z7099,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4734 u12 12) u76 76) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1737 u42 42),(R (R Z5280 u84 84) u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R (R Z7257 u18 18) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,(R Z5621 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2852 127),(R Z6719 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,(R Z7665 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1291,(R (R Z5045 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨Z3096,(R Z6920 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z315 15),Z4170,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5180,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2478 u40 40),Z6131,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R (R (R Z7173 u18 18) u82 82) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4759 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5421,Z1796,Z1796⟩,⟨Z2668,(R Z6474 u108 108),Z2668,Z2668⟩,⟨Z3462,(R (R Z7282 u18 18) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4956 u12 12) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R Z5722 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),(R (R Z6756 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,(R Z7757 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1333 94),(R Z5067 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2331,Z5930,Z2331,Z2331⟩,⟨(R u63 Z3125 63),(R Z6998 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4454,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5221 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7194 u18 18) u82 82) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,Z4864,Z693,Z693⟩,⟨Z1828,Z5484,Z1828,Z1828⟩,⟨(R Z2699 u84 84),Z6571,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3542,Z7354,Z3542,Z3542⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4976 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5751,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2972,Z6819,Z2972,Z2972⟩,⟨Z3745,(R Z7808 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4070 u12 12) u76 76),Z160,Z160⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨Z2358,(R Z6012 u108 108),Z2358,Z2358⟩,⟨Z3185,(R (R Z7034 u70 70) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z441 65),Z4574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5258 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2546 49),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R (R Z7229 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),Z4898,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,Z5550,Z1873,Z1873⟩,⟨(R Z2778 u22 22),Z6659,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3596,Z7622,Z3596,Z3596⟩⟩,⟨⟨(R Z1154 u24 24),(R (R Z5002 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2168 106),Z5775,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3008 106),Z6852,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1251,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1251,Z1251⟩,⟨Z2214,(R Z5809 u102 102),Z2214,Z2214⟩,⟨Z3073,(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),Z3073,Z3073⟩⟩,⟨⟨Z258,(R (R Z4106 u12 12) u76 76),Z258,Z258⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5160 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,(R Z6088 u70 70),Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z7104,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z512,(R (R Z4739 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1761 u102 102),(R (R Z5284 u84 84) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6276 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,Z5698,Z1934,Z1934⟩,⟨(R Z2880 u40 40),(R (R Z6726 u70 70) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3661,(R Z7679 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R Z5051 u12 12) u76 76),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5854,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3106,(R Z6972 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z328 79),(R Z4211 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5187,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2503 u108 108),Z6139,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3260 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4774 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5454,Z1809,Z1809⟩,⟨Z2678,Z6535,Z2678,Z2678⟩,⟨Z3498,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z4962 u12 12) u76 76),Z917,Z917⟩,⟨Z2029,Z5729,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R Z7766 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1366,(R Z5071 u84 84),Z1366,Z1366⟩,⟨Z2341,Z5960,Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z7006 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4466,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5226 u84 84) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7201 u18 18) u82 82) u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R Z4871 u102 102),Z704,Z704⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u49 Z2719 49),Z6591,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,(R Z7430 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z979,(R (R Z4981 u12 12) u76 76),Z979,Z979⟩,⟨Z2096,(R Z5756 u102 102),Z2096,Z2096⟩,⟨(R Z2988 u42 42),(R Z6824 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3759,(R Z7840 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4077 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1396,Z5140,Z1396,Z1396⟩,⟨Z2368,(R Z6023 u118 118),Z2368,Z2368⟩,⟨(R Z3199 u30 30),(R (R Z7040 u18 18) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z450 65),Z4630,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5265 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3342,(R (R Z7234 u18 18) u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4906 u12 12) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,(R Z5555 u102 102),Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z6668 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,Z7629,Z3616,Z3616⟩⟩,⟨⟨(R Z1181 u85 85),(R (R Z5007 u12 12) u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2172 106),Z5783,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,Z6860,Z3018,Z3018⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5790 u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4082 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1405,Z5147,Z1405,Z1405⟩,⟨(R u106 Z2375 106),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u94 Z3213 94),(R (R Z7047 u18 18) u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4698,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5272 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,(R (R Z7249 u18 18) u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4912 u12 12) u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,Z5581,Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1274,(R (R Z5031 u12 12) u76 76),Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R Z5814 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3087,(R (R (R Z6909 u18 18) u70 70) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4116 u12 12) u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1470 u30 30),Z5166,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6103 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4745 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1784,(R Z5303 u84 84),Z1784,Z1784⟩,⟨Z2654,(R (R Z6332 u85 85) u108 108),Z2654,Z2654⟩,⟨Z3417,(R (R Z7269 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1948 u40 40),Z5714,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6736,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,(R Z7685 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1318,(R (R Z5056 u12 12) u76 76),Z1318,Z1318⟩,⟨Z2318,Z5864,Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R Z6978 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4250 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5208 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2515 49),(R Z6163 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4854,Z669,Z669⟩,⟨Z1817,Z5463,Z1817,Z1817⟩,⟨Z2687,(R Z6551 u108 108),Z2687,Z2687⟩,⟨Z3517,(R (R Z7291 u18 18) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z940,(R (R Z4968 u12 12) u76 76),Z940,Z940⟩,⟨(R u104 Z2065 104),Z5744,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),Z6809,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3730,(R Z7787 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4054 u12 12) u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,Z5105,Z1376,Z1376⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R Z7022 u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4522,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5237 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2537 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,(R (R Z7221 u18 18) u82 82),Z3316,Z3316⟩⟩,⟨⟨(R u94 Z716 94),Z4880,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z1851 104),Z5539,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2756,(R Z6612 u108 108),Z2756,Z2756⟩,⟨Z3574,Z7602,Z3574,Z3574⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z4989 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2110 106),Z5762,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2994 106),Z6840,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3764,(R (R Z7848 u108 108) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5802 u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6882,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1424,Z5152,Z1424,Z1424⟩,⟨(R u106 Z2381 106),(R Z6064 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R (R (R Z7051 u18 18) u82 82) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4722,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1734 u42 42),(R Z5276 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R (R Z7254 u18 18) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4919 u12 12) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R Z5599 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6703 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,Z7657,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1286,(R (R Z5042 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨Z3092,(R (R (R Z6914 u18 18) u70 70) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z305 15),Z4146,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1483 94),Z5171,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7150 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4749 u12 12) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,(R Z5309 u84 84),Z1788,Z1788⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z3456,(R (R Z7279 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4952 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2002 u40 40),(R Z5719 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6752 u18 18) u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3688,Z7738,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3982 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 Z1326 94),(R Z5063 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2328,Z5871,Z2328,Z2328⟩,⟨(R Z3122 u108 108),(R Z6992 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z364,Z4426,Z364,Z364⟩,⟨(R u94 Z1545 94),(R (R Z5213 u84 84) u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2525 113),(R (R (R Z6174 u18 18) u82 82) u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7190 u18 18) u82 82) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4860,Z682,Z682⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨(R Z2696 u84 84),(R Z6563 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3524,Z7333,Z3524,Z3524⟩⟩,⟨⟨Z961,(R (R Z4973 u12 12) u76 76),Z961,Z961⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5748,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2961,Z6814,Z2961,Z2961⟩,⟨Z3739,(R Z7794 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4064 u12 12) u76 76),Z147,Z147⟩,⟨Z1388,Z5111,Z1388,Z1388⟩,⟨Z2352,Z6006,Z2352,Z2352⟩,⟨Z3175,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5248 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2542 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4891,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1863 104),Z5546,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2775 u22 22),(R Z6624 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3593,Z7609,Z3593,Z3593⟩⟩,⟨⟨Z1129,(R (R Z4996 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z5766,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3003 106),(R Z6846 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1245,(R (R (R Z5021 u12 12) u76 76) u102 102),Z1245,Z1245⟩,⟨Z2198,(R Z5806 u102 102),Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R Z6893 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4098 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1442 u84 84),Z5156,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2390,(R Z6078 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z7101,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4736 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u106 Z1752 106),(R (R Z5281 u84 84) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z758,(R (R (R Z4924 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1931,(R Z5623 u102 102),Z1931,Z1931⟩,⟨Z2855,(R Z6721 u70 70),Z2855,Z2855⟩,⟨Z3647,Z7674,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1292,(R (R Z5046 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2259,Z5832,Z2259,Z2259⟩,⟨Z3097,(R Z6929 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z317 15),Z4178,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1529 94),Z5182,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2479 u40 40),Z6132,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4769 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1799,(R Z5422 u102 102),Z1799,Z1799⟩,⟨Z2670,Z6482,Z2670,Z2670⟩,⟨Z3464,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5723 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,(R Z7760 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1338 u82 82),(R Z5068 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2338,(R Z5934 u108 108),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R Z7001 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4458,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7196 u18 18) u82 82) u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4866,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1832,Z5486,Z1832,Z1832⟩,⟨Z2700,Z6579,Z2700,Z2700⟩,⟨Z3543,Z7356,Z3543,Z3543⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4977 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5752,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2976,Z6820,Z2976,Z2976⟩,⟨Z3746,(R Z7811 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4072 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1393,Z5127,Z1393,Z1393⟩,⟨Z2362,Z6015,Z2362,Z2362⟩,⟨Z3188,(R Z7035 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z446 65),Z4578,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5259 u84 84) u102 102),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2547 49),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z7230 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z738 15),Z4899,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1885,(R Z5551 u102 102),Z1885,Z1885⟩,⟨(R Z2779 u22 22),Z6660,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3613,(R Z7623 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2169 106),Z5779,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3010 106),Z6853,(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,(R (R (R Z5026 u12 12) u76 76) u102 102),Z1254,Z1254⟩,⟨Z2229,(R Z5810 u102 102),Z2229,Z2229⟩,⟨Z3079,(R (R (R Z6904 u18 18) u70 70) u82 82),Z3079,Z3079⟩⟩,⟨⟨Z262,(R (R Z4108 u12 12) u76 76),Z262,Z262⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5161 u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6096 u70 70) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z7106,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4740 u12 12) u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1765,(R Z5288 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,(R (R Z7264 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z4928 u12 12) u76 76) u84 84) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,Z5699,Z1941,Z1941⟩,⟨(R Z2881 u24 24),(R Z6727 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,(R (R Z7680 u108 108) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z5052 u12 12) u76 76),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5856,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3108,(R Z6973 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4218 u84 84) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5188,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2509 49),Z6147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4776 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z5455 u102 102),Z1812,Z1812⟩,⟨Z2679,Z6536,Z2679,Z2679⟩,⟨Z3500,(R (R Z7287 u18 18) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z922,(R (R Z4963 u12 12) u76 76),Z922,Z922⟩,⟨(R u104 Z2061 104),Z5730,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3725,Z7767,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,(R Z5072 u84 84),Z1369,Z1369⟩,⟨Z2342,(R (R Z5962 u18 18) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5227 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4872 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z1845 104),Z5532,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2738 113),(R Z6595 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3563,Z7591,Z3563,Z3563⟩⟩,⟨⟨Z980,(R (R (R Z4982 u12 12) u76 76) u102 102),Z980,Z980⟩,⟨(R Z2104 u42 42),(R Z5757 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2989 u42 42),Z6825,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3760,(R Z7843 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4078 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1398,Z5143,Z1398,Z1398⟩,⟨(R Z2369 u42 42),(R Z6030 u70 70),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3200 u30 30),(R (R Z7041 u18 18) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4634,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,(R (R Z7235 u18 18) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4907 u12 12) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R Z5556 u102 102),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6675 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,Z7643,Z3617,Z3617⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5008 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2179 106),Z5784,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3019 63),(R Z6861 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5013 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5791 u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3049 127),Z6878,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z194,(R (R Z4084 u12 12) u76 76),Z194,Z194⟩,⟨Z1407,(R Z5148 u102 102),Z1407,Z1407⟩,⟨Z2377,(R Z6040 u70 70),Z2377,Z2377⟩,⟨(R u94 Z3216 94),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4710,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5273 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R (R Z7251 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4915 u12 12) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),Z5583,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z6684 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,(R Z7650 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1282,(R (R Z5032 u12 12) u76 76),Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R Z5815 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3088,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4118 u12 12) u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1471 u30 30),Z5167,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6104 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7135 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4746 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1785,(R Z5306 u84 84),Z1785,Z1785⟩,⟨Z2658,(R Z6335 u85 85),Z2658,Z2658⟩,⟨Z3418,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R (R Z6748 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3682,(R Z7687 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3974 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1320 94),(R Z5058 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2319,Z5865,Z2319,Z2319⟩,⟨Z3119,(R Z6979 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z349,Z4370,Z349,Z349⟩,⟨(R u94 Z1542 94),(R Z5210 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2518 49),(R Z6164 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4856,Z671,Z671⟩,⟨Z1818,(R Z5464 u102 102),Z1818,Z1818⟩,⟨Z2690,(R Z6552 u108 108),Z2690,Z2690⟩,⟨Z3519,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z941,(R (R Z4969 u12 12) u76 76),Z941,Z941⟩,⟨(R u104 Z2073 104),Z5745,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2955 113),Z6810,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3733,(R Z7788 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4056 u12 12) u76 76) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1377,(R Z5106 u102 102),Z1377,Z1377⟩,⟨Z2348,Z5992,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4534,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5238 u84 84) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u70 70),Z4882,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1854,Z5541,Z1854,Z1854⟩,⟨Z2764,Z6615,Z2764,Z2764⟩,⟨Z3575,Z7604,Z3575,Z3575⟩⟩,⟨⟨Z1037,(R (R Z4990 u12 12) u76 76),Z1037,Z1037⟩,⟨(R u106 Z2112 106),Z5763,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2997 106),(R Z6843 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3765,(R Z7849 u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1235,(R (R Z5018 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2189,(R Z5803 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6883 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1427,Z5153,Z1427,Z1427⟩,⟨Z2384,(R Z6066 u70 70),Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4726,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1735,(R (R Z5277 u84 84) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2622 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4920 u12 12) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R (R Z6714 u18 18) u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7658 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1287,(R (R Z5043 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2247,Z5828,Z2247,Z2247⟩,⟨Z3093,(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z308 15),Z4150,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨(R Z2475 u40 40),Z6123,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3254 127),(R Z7168 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4750 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,(R Z5311 u84 84),Z1789,Z1789⟩,⟨Z2666,Z6458,Z2666,Z2666⟩,⟨Z3458,(R (R Z7280 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4953 u12 12) u76 76),Z811,Z811⟩,⟨(R u104 Z2004 104),(R Z5720 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R (R Z6754 u18 18) u82 82),Z2912,Z2912⟩,⟨Z3697,(R Z7739 u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1327 94),(R (R Z5064 u84 84) u102 102),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2329,Z5872,Z2329,Z2329⟩,⟨(R Z3123 u108 108),(R Z6995 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4430,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5214 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z6175 u18 18) u82 82) u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7192 u18 18) u82 82) u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z4862,Z689,Z689⟩,⟨Z1826,Z5472,Z1826,Z1826⟩,⟨(R Z2697 u84 84),(R Z6564 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3525,(R Z7338 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4974 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5749,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2965,Z6815,Z2965,Z2965⟩,⟨Z3741,Z7795,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4066 u12 12) u76 76),Z153,Z153⟩,⟨Z1389,Z5112,Z1389,Z1389⟩,⟨Z2356,Z6007,Z2356,Z2356⟩,⟨Z3177,(R (R Z7030 u70 70) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1644 94),(R (R Z5249 u84 84) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2543 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R Z7226 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),Z4893,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1868 u108 108),Z5547,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2776 u22 22),(R Z6655 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3594,Z7611,Z3594,Z3594⟩⟩,⟨⟨Z1142,(R (R Z4998 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2135,Z5767,Z2135,Z2135⟩,⟨(R u106 Z3005 106),Z6850,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1247,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1247,Z1247⟩,⟨Z2204,(R Z5807 u102 102),Z2204,Z2204⟩,⟨Z3068,(R (R Z6899 u70 70) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4100 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1443 u76 76),(R Z5157 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u106 Z2393 106),(R Z6080 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3237 63),(R Z7102 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4737 u12 12) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1753 106),(R (R Z5282 u84 84) u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2633 113),Z6271,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R (R Z7261 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,(R Z5654 u102 102),Z1932,Z1932⟩,⟨Z2859,(R Z6722 u70 70),Z2859,Z2859⟩,⟨Z3649,(R Z7676 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1298,(R (R Z5047 u12 12) u76 76),Z1298,Z1298⟩,⟨(R Z2263 u42 42),Z5834,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3099,(R (R Z6966 u70 70) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z318 15),Z4186,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5183,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u104 Z2494 104),Z6135,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3258 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4770 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1800,Z5423,Z1800,Z1800⟩,⟨Z2671,(R Z6486 u118 118),Z2671,Z2671⟩,⟨Z3465,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4958 u12 12) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2013 104),(R Z5724 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2927 49),(R (R Z6760 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3704,(R (R Z7761 u108 108) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z113,(R Z4014 u102 102),Z113,Z113⟩,⟨Z1341,(R Z5069 u84 84),Z1341,Z1341⟩,⟨Z2339,(R Z5954 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R Z7004 u70 70) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4462,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5223 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7199 u18 18) u82 82) u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4867,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1833,Z5487,Z1833,Z1833⟩,⟨(R u49 Z2706 49),(R Z6583 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,(R Z7389 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z969,(R (R Z4978 u12 12) u76 76),Z969,Z969⟩,⟨Z2083,(R Z5753 u102 102),Z2083,Z2083⟩,⟨Z2978,Z6821,Z2978,Z2978⟩,⟨Z3756,Z7814,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4074 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2363,Z6016,Z2363,Z2363⟩,⟨Z3194,(R (R Z7037 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4582,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1659,(R Z5262 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2549 49),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R (R Z7232 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z739 15),Z4900,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,(R Z5553 u102 102),Z1886,Z1886⟩,⟨Z2806,Z6663,Z2806,Z2806⟩,⟨Z3614,(R Z7626 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5004 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2170 106),Z5780,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3011 106),(R Z6854 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1259,Z1259⟩,⟨Z2230,(R Z5811 u102 102),Z2230,Z2230⟩,⟨Z3083,(R (R (R Z6905 u18 18) u70 70) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4110 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1447,(R Z5162 u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z7114,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4741 u12 12) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1770,(R Z5299 u84 84),Z1770,Z1770⟩,⟨Z2645,(R Z6288 u118 118),Z2645,Z2645⟩,⟨Z3412,(R (R Z7266 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5708 u102 102),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6728 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3666,Z7682,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1311 u30 30),(R (R Z5053 u12 12) u76 76),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨Z3110,(R Z6974 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),(R Z4222 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1536 94),Z5189,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2510 49),(R Z6151 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z7182 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z4780 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,Z5456,Z1813,Z1813⟩,⟨Z2681,Z6540,Z2681,Z2681⟩,⟨Z3505,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z923,(R (R Z4964 u12 12) u76 76),Z923,Z923⟩,⟨(R u104 Z2062 104),Z5731,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2946 113),Z6767,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3726,(R Z7768 u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1370,Z5091,Z1370,Z1370⟩,⟨Z2343,(R (R Z5963 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z7010 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4508,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5230 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3297 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4875 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1847,(R Z5533 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2743 113),(R Z6596 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3564,Z7599,Z3564,Z3564⟩⟩,⟨⟨Z990,(R (R Z4985 u12 12) u76 76),Z990,Z990⟩,⟨(R Z2105 u42 42),(R Z5758 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2990 u42 42),Z6826,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3761,(R (R Z7844 u108 108) u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4079 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1399,Z5144,Z1399,Z1399⟩,⟨(R Z2370 u42 42),(R Z6032 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3201 u30 30),(R (R Z7043 u18 18) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z455,Z4638,Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6222 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3352,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4908 u12 12) u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R Z5558 u102 102),Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6676 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,Z7644,Z3618,Z3618⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5009 u12 12) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2180 106),Z5785,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3024 63),Z6870,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5015 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5792 u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3050 127),(R Z6879 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z5149,Z1409,Z1409⟩,⟨Z2378,(R Z6050 u70 70),Z2378,Z2378⟩,⟨(R u94 Z3219 94),(R (R Z7049 u18 18) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4713,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1712,(R Z5274 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R (R (R Z7252 u18 18) u82 82) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4916 u12 12) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),Z5585,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6691,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3635,(R Z7655 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1283,(R (R Z5034 u12 12) u76 76),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R Z5816 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3089,(R (R (R (R Z6912 u18 18) u70 70) u82 82) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z300,(R (R Z4120 u12 12) u76 76),Z300,Z300⟩,⟨(R u94 Z1479 94),Z5168,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7142,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4747 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,(R Z5307 u84 84),Z1786,Z1786⟩,⟨Z2660,Z6402,Z2660,Z2660⟩,⟨Z3420,(R (R Z7271 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1999 u40 40),Z5716,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z6749 u18 18) u82 82) u85 85),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3684,Z7733,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z3976 u12 12) u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u94 Z1321 94),(R Z5059 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2326,Z5869,Z2326,Z2326⟩,⟨(R Z3120 u108 108),(R (R Z6980 u70 70) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z353,Z4374,Z353,Z353⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5211 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2522 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,Z4857,Z676,Z676⟩,⟨Z1820,Z5465,Z1820,Z1820⟩,⟨Z2694,Z6555,Z2694,Z2694⟩,⟨Z3521,(R Z7294 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z943,(R (R (R Z4970 u12 12) u76 76) u102 102),Z943,Z943⟩,⟨(R u104 Z2074 104),Z5746,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2956 113),Z6812,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3735,(R (R Z7789 u108 108) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4061 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,Z5107,Z1381,Z1381⟩,⟨Z2350,Z5995,Z2350,Z2350⟩,⟨(R u127 Z3165 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4538,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1629 u30 30),(R Z5243 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2540 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7223 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4889,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1856 104),(R Z5542 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2765,Z6619,Z2765,Z2765⟩,⟨Z3589,Z7606,Z3589,Z3589⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4991 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2113 106),Z5764,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3001 106),Z6844,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3767,Z7850,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1236,(R (R Z5019 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2191,(R Z5804 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4090 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1433,Z5154,Z1433,Z1433⟩,⟨(R u106 Z2386 106),(R Z6068 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3233 63),Z7098,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4733 u12 12) u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1736 u42 42),(R (R Z5279 u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2623 113),(R Z6236 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R (R Z7256 u18 18) u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1929,Z5613,Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R Z6715 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,Z7663,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R (R Z5044 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨Z3095,(R (R (R Z6916 u18 18) u70 70) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1499 u85 85),Z5179,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2477,Z6124,Z2477,Z2477⟩,⟨(R u127 Z3255 127),(R Z7170 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4757,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1791,(R Z5312 u84 84),Z1791,Z1791⟩,⟨Z2667,Z6470,Z2667,Z2667⟩,⟨Z3460,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4955 u12 12) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5721 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2914 49),(R (R Z6755 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3699,Z7742,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R Z5065 u84 84),Z1330,Z1330⟩,⟨Z2330,(R (R Z5886 u18 18) u82 82),Z2330,Z2330⟩,⟨Z3124,(R (R Z6996 u70 70) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4434 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1549 94),(R Z5218 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2527 113),(R (R (R Z6176 u18 18) u82 82) u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7193 u18 18) u82 82) u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4863,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1827,(R Z5477 u102 102),Z1827,Z1827⟩,⟨(R Z2698 u84 84),Z6568,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3536,(R Z7341 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4975 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5750,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2966,Z6817,Z2966,Z2966⟩,⟨Z3742,(R Z7806 u118 118),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4068 u12 12) u76 76),Z154,Z154⟩,⟨Z1390,Z5114,Z1390,Z1390⟩,⟨Z2357,(R Z6011 u108 108),Z2357,Z2357⟩,⟨Z3182,(R Z7031 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z440 65),(R Z4554 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1645 94),(R Z5254 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2544 49),(R (R Z6212 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R (R Z7228 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),Z4894,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5548,Z1871,Z1871⟩,⟨(R Z2777 u22 22),(R Z6656 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3595,Z7619,Z3595,Z3595⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z5000 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2167 106),Z5774,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3007 106),(R Z6851 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1248,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1248,Z1248⟩,⟨Z2212,(R Z5808 u102 102),Z2212,Z2212⟩,⟨Z3071,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z249,(R (R Z4104 u12 12) u76 76),Z249,Z249⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5159 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2398 u102 102),(R (R Z6084 u70 70) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),Z7103,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4738 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u106 Z1758 106),(R (R Z5283 u84 84) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2634 113),Z6272,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,(R (R Z7262 u18 18) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1933,(R Z5675 u102 102),Z1933,Z1933⟩,⟨Z2870,(R Z6723 u70 70),Z2870,Z2870⟩,⟨Z3651,(R Z7678 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,(R (R Z5050 u12 12) u76 76),Z1304,Z1304⟩,⟨(R (R Z2264 u12 12) u42 42),Z5853,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3101,(R Z6967 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R Z4210 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1533 94),Z5186,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u104 Z2495 104),Z6136,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3259 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4773 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5430,Z1808,Z1808⟩,⟨Z2673,Z6490,Z2673,Z2673⟩,⟨Z3467,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4960 u12 12) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z5726,Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3706,(R Z7764 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1364,(R Z5070 u84 84),Z1364,Z1364⟩,⟨Z2340,Z5959,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R Z7005 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4464,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5225 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4870 u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1834,Z5503,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6587,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,Z7394,Z3559,Z3559⟩⟩,⟨⟨Z978,(R (R Z4980 u12 12) u76 76),Z978,Z978⟩,⟨Z2095,(R Z5755 u102 102),Z2095,Z2095⟩,⟨(R Z2986 u42 42),Z6823,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3758,(R Z7815 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4076 u12 12) u76 76),Z164,Z164⟩,⟨Z1395,(R Z5139 u102 102),Z1395,Z1395⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3198,(R (R (R Z7038 u18 18) u82 82) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),(R Z4614 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5264 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3339,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4904 u12 12) u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,(R Z5554 u102 102),Z1892,Z1892⟩,⟨(R u63 Z2808 63),(R Z6667 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,Z7627,Z3615,Z3615⟩⟩,⟨⟨Z1174,(R (R Z5006 u12 12) u76 76),Z1174,Z1174⟩,⟨(R u106 Z2171 106),Z5782,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3013,Z6859,Z3013,Z3013⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1261,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1261,Z1261⟩,⟨Z2231,(R Z5812 u102 102),Z2231,Z2231⟩,⟨Z3085,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4112 u12 12) u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1464,(R Z5163 u102 102),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6100 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7116 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1782,(R Z5301 u84 84),Z1782,Z1782⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3413,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,Z5709,Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6729 u70 70) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3668,(R Z7683 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3899 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R Z5054 u12 12) u76 76),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨Z2300,Z5859,Z2300,Z2300⟩,⟨Z3112,(R Z6976 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z340 79),(R Z4238 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5190,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2511 49),Z6155,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4849,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5461,Z1814,Z1814⟩,⟨Z2684,Z6547,Z2684,Z2684⟩,⟨Z3510,(R (R Z7289 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z924,(R (R Z4965 u12 12) u76 76),Z924,Z924⟩,⟨(R u104 Z2063 104),Z5739,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),(R Z6774 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3727,Z7773,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4050 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,Z5098,Z1371,Z1371⟩,⟨Z2344,(R (R Z5964 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R (R Z7011 u70 70) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5232 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,Z4877,Z710,Z710⟩,⟨Z1848,Z5534,Z1848,Z1848⟩,⟨(R (R Z2750 u85 85) u118 118),Z6607,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3566,(R Z7600 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z4987 u12 12) u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2107 u42 42),(R Z5759 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6827 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3762,(R Z7845 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4080 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨(R Z2371 u42 42),(R (R (R Z6034 u18 18) u70 70) u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3203 u30 30),(R (R Z7044 u18 18) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z459,Z4646,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5268 u84 84) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R (R Z6223 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3353,(R (R Z7237 u18 18) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4910 u12 12) u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z5560,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6679 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R Z7647 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5010 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2181 106),Z5787,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3025 63),(R Z6874 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31048 ok31048)
