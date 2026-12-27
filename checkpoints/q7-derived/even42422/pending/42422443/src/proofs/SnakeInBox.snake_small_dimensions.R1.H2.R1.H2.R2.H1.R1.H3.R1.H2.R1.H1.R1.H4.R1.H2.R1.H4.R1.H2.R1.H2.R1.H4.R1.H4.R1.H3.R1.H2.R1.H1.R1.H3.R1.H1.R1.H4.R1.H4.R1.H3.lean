import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s27261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 9002947957855609290808) (lf 57349)) (node (lf 92919941079177) (lf 8855446047466539712540) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 860264503768612872) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 9002839845076273135624) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 107213658521640) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 8265096200508301541416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804037) (lf 1044916484390510612) (lf 14832804037) (lf 14832804037)) (node (lf 16712130775) (lf 7231862348601457147924) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 136350381572148) (lf 10134659209) (lf 10134659209)) (node (lf 135801968418983) (lf 1008901980485681198) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995575837) (lf 909832140035276850) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 1044925280483147812) (lf 1056863) (lf 1056863))) (node (node (lf 319523) (lf 1135039058432458864) (lf 319523) (lf 319523)) (node (lf 103916399599773) (lf 1135009369000771642) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876165) (lf 1099005865245966440) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 846774590507466800) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3342709) (lf 9003056046445689634876) (lf 1597579)) (node (lf 32438747504683) (lf 783718697629237288) (lf 32438747504683) (lf 32438747504683)) (node (lf 130855844004038) (lf 945860934235734024) (lf 130855844004038) (lf 130855844004038)) (node (lf 111225898279995991730552880) (lf 8560181037701221892104) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11610988677) (lf 819749701120606252) (lf 11610988677) (lf 11610988677)) (node (lf 32439284441139) (lf 7822203208151649861676) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134423) (lf 990882084351082532) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 1044916484390125588) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361547) (lf 1008908582051905594) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119913) (lf 1008908577555300404) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232471708) (lf 882810542942093372) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058960071049406) (lf 9002857874867945439268) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1026913085091496068) (lf 6862963500321660567580) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1564847) (lf 1008923970718318656) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 7453151213295266594824) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1044938474622779440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 9003056058540317540434) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1080956277062271016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618231379) (lf 860290892316508172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 107214061076526) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 7822257251347178405932) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 1044940128051331110) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7305793440084505690132) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 131954482479168) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393267) (lf 1117009263874179124) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 990899682979577924) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 990883183661023270) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005338443943) (lf 1008892084880834588) (lf 127005338443943) (lf 127005338443943)) (node (lf 5704884293) (lf 1117015860944044108) (lf 5704884293) (lf 5704884293)) (node (lf 1080992019110461608) (lf 9002749773083725561864) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 1044950569250865200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 1008895937198424092) (lf 13355786375) (lf 13355786375)) (node (lf 12684992683) (lf 8855274917277769089064) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045651) (lf 860280997248581652) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 6936777489418304241676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 1116988376039227438) (lf 14295408787) (lf 14295408787)) (node (lf 64325524299813) (lf 1080959575597154350) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555817045) (lf 105015306240048) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 7674593222366639472676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282651873428) (lf 1080980471888609364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064504365) (lf 1135007169977516086) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 882798990016774186) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663433) (lf 1080949679992602652) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047094343) (lf 9150666042126304673878) (lf 7047094343) (lf 7047094343)) (node (lf 16980517099) (lf 882780298319101960) (lf 16980517099) (lf 16980517099)) (node (lf 3359063) (lf 7674692312553558081592) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 7305793462074738245692) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 774711498374479912) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458688525) (lf 666607518017028104) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194287) (lf 7748479262460251439112) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 981877088682983464) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622125) (lf 8855401018067335692328) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295802005) (lf 860280998322323492) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237129) (lf 107214598045750) (lf 1237129) (lf 1237129)) (node (lf 9076653869361651925142) (lf 8855446057362144362542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 1044940128856637490) (lf 139103322218715) (lf 139103322218715)) (node (lf 974943) (lf 7305712384087305895972) (lf 974943) (lf 974943))) (node (node (lf 1368227) (lf 6420223628153316507676) (lf 1368227) (lf 1368227)) (node (lf 103916332482716) (lf 8265096210403906191418) (lf 103916332482716) (lf 103916332482716)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 846777889042399280) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8560226106682844512324) (lf 1089541)) (node (lf 58827831894059) (lf 783718699239850024) (lf 58827831894059) (lf 58827831894059)) (node (lf 15973564614) (lf 1044909887320743944) (lf 15973564614) (lf 15973564614)) (node (lf 17248952553) (lf 8560226073697495678984) (lf 17248952553) (lf 17248952553))) (node (node (lf 14026907785) (lf 954857689941966892) (lf 14026907785) (lf 14026907785)) (node (lf 92487031301390908245950482) (lf 837764092583641132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255893) (lf 1098968476817285156) (lf 15101255893) (lf 15101255893)) (node (lf 16712114409) (lf 8560090972305744085012) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 1135009371618508858) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 5100798004) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 990896933999181884) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8560181053094384680996) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239321546759) (lf 9297933718055750565916) (lf 30239321546759) (lf 30239321546759)) (node (lf 96718788228421268288241696) (lf 1117015860944044096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 9002677715489687502856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 936856480001851440) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 774708756574732316) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 819747495453573160) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020455122562727954) (lf 891789698409218060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 765688905688498188) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 878304193596047406) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 1080958476085624876) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 860288695306485802) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 138551552344128) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001260109979) (lf 1117012562409111604) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1098986074036666436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 7674674288259443916838) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 819740898383806492) (lf 127005875364007) (lf 127005875364007)) (node (lf 125357547602052) (lf 8855401042256591503444) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 8117315064743311228936) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 6936804531906789441586) (lf 3162443) (lf 3162443)))) (node (node (node (lf 891803995751907463) (lf 1116982328255512604) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 11611185293) (lf 963862685005905960) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158293) (lf 860290892853379092) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 8117396131735627300876) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848892909928580) (lf 107214597963828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772796967) (lf 819750793988456494) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 107758515421232) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719069) (lf 6789167521225479897124) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 1080981571400237142) (lf 778273) (lf 778273)) (node (lf 68723570860061) (lf 9150539923744552026166) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1044949475577888848) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 6936777505910978658346) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 981870486714155036) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383241) (lf 105012488036360) (lf 5436383241) (lf 5436383241)) (node (lf 16175112365) (lf 990866690986606600) (lf 16175112365) (lf 16175112365)) (node (lf 3359067) (lf 7453367412465659838520) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 9002893916859104002108) (lf 1335429)) (node (lf 128105521160329) (lf 774711499985092648) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458639373) (lf 105012487651336) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 1080971124227833896) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446959) (lf 9150593959243499175976) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206549) (lf 860290893927120932) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 6936741465019331723284) (lf 2039929) (lf 2039929))) (node (node (lf 1515669) (lf 1008906383028650038) (lf 1515669) (lf 1515669)) (node (lf 35737953558581) (lf 100059853537332) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 882810542673657912) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 7674674287159932289060) (lf 2105583) (lf 2105583))) (node (node (lf 88253503491431971867082756) (lf 756690504405811228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150084252) (lf 123151745384512) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 6124985639985762959368) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 990893079265738800) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 8560280149878373056580) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 8855220874082240544808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192781) (lf 666609717040283660) (lf 62128917192781) (lf 62128917192781)) (node (lf 1990771) (lf 9003056017858387312648) (lf 1990771) (lf 1990771))) (node (node (lf 13959790728) (lf 1008900885470511148) (lf 13959790728) (lf 13959790728)) (node (lf 133602945163411) (lf 1008900880973856812) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843415) (lf 860288695038050342) (lf 1843415) (lf 1843415)) (node (lf 141303956185273) (lf 7305739396888977145876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 116559171977280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 136347495432244) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 1098983325056270396) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 9003001990056021557284) (lf 8658034753) (lf 8658034753))) (node (node (lf 56628540203047) (lf 8264925057125391384604) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 1008922871206674508) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 6567779555349635563528) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 1098986069003108400) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 89620667072540) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 8264961092519480180776) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 990896930777956364) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 7674611223571009454092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 954858789453594670) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 8265096202707324796972) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 891817740988891178) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 8560235087493820203028) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 123158389325900) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 1117024657037197364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 945864779774967878) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 8560136018197622521894) (lf 3326211) (lf 3326211))) (node (node (lf 8486322021408760414342) (lf 837755297698627612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687883271) (lf 9150666041026793046100) (lf 56630687883271) (lf 56630687883271)) (node (lf 2056427) (lf 6936741458422261956616) (lf 2056427) (lf 2056427)) (node (lf 3391821) (lf 8560136024794692288562) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11342520455) (lf 878296496611885096) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 1116985074618204200) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 891817739512496148) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 7674692288364302270476) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237127) (lf 13086752820) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 8855274920576303972398) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 127556167467056) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549853) (lf 7674611236765148987428) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269911) (lf 1080983770423492698) (lf 1269911) (lf 1269911)) (node (lf 35738221912093) (lf 9150593966940080570422) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 1044950575089516626) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 7674692304856976687146) (lf 3359007) (lf 3359007))) (node (node (lf 31338833158153) (lf 8265096193911231774748) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477237857751449608) (lf 105015306608690) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1135039063198040236) (lf 9002812823478508863496) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3375457) (lf 8560172056890246201400) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 8117504244514963456060) (lf 1335431)) (node (lf 8560118005452542083208) (lf 8264916056523206393896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027415751) (lf 882780300131205128) (lf 14027415751) (lf 14027415751)) (node (lf 62129454063665) (lf 9002893888271801679880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537246859) (lf 783720904101576748) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446953) (lf 783720896652492844) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672278) (lf 909832139095752740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 882786895388868628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 102265520652346) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 1116992771199516724) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 990896933730746424) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056383) (lf 7305757420083579682852) (lf 2056383) (lf 2056383))) (node (node (lf 88255274414894044026257412) (lf 8855193845887406506012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 1080980466318344256) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 891816085010481200) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 8560280150977884684358) (lf 4630683653)) (node (lf 102816082649227) (lf 92364077432872) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843409) (lf 860280996711710732) (lf 1843409) (lf 1843409)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 1116987276527599660) (lf 5570224147) (lf 5570224147)) (node (lf 1089971177395601554) (lf 819749694476828716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040021) (lf 936853736994242598) (lf 2040021) (lf 2040021)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477269) (lf 119859854393408) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 136347495530548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821457) (lf 909834883244310596) (lf 17248821457) (lf 17248821457)) (node (lf 17249050873) (lf 801731996492890150) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811084653856798556166) (lf 819740897712701468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1135024762163740748) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 7305649318299359805448) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506497) (lf 990902974870536240) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 89620667170844) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 837761893963087912) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206032956583854226) (lf 1098983321835044876) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676543674628493180980) (lf 882782497342357516) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645083369476) (lf 1008901984982138926) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638464533) (lf 95661807009838) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020867820241050) (lf 990885382885965866) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792889672658288700) (lf 9003056024455457079316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 138549404860492) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 954863182198341686) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 1044943972181205062) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 8560226090190170095654) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 9298140915524447191126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787)) (node (lf 3227987) (lf 8560280139982768406578) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1384585) (lf 107213658423336) (lf 1384585) (lf 1384585)) (node (lf 25841409253391) (lf 1008898681950797864) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916693) (lf 945837291984273428) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 738671705970737172) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 119859854393396) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 1008901980485582894) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057741) (lf 846774592856358962) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345000124) (lf 846766893926055972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346525) (lf 1117015865977405536) (lf 4362346525) (lf 4362346525)) (node (lf 68723570810925) (lf 954865381221597242) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443580645) (lf 1044956072647655516) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560172049193664806954) (lf 3195173) (lf 3195173))) (node (node (lf 57728186064937) (lf 8855401011470265925660) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175328519691862294538) (lf 115461539487826) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573095084) (lf 7674674271766769500168) (lf 138554573095084) (lf 138554573095084)) (node (lf 3490145) (lf 8560181064089500958776) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 8560235107285029503032) (lf 286725)) (node (lf 128104447402149) (lf 9150666010240467468316) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921869) (lf 630578720997998600) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194347) (lf 7231970428395444469768) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 92369916100648) (lf 10403029131) (lf 10403029131)) (node (lf 130854635823274) (lf 8855392010868080934952) (lf 130854635823274) (lf 130854635823274)) (node (lf 16443482325) (lf 1098983322371915796) (lf 16443482325) (lf 16443482325)) (node (lf 16712130743) (lf 7305649324896429572116) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 136352529055796) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 1080959575597350958) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 936853737799548978) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 1098968476816900132) (lf 1007735) (lf 1007735))) (node (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 139100906021037) (lf 1008908577555447866) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876133) (lf 1099005860212703327) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 936846584397054000) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7674737355146901635140) (lf 1335443)) (node (lf 32438613270539) (lf 6715398561528040243240) (lf 32438613270539) (lf 32438613270539)) (node (lf 13960298694) (lf 945830694914506760) (lf 13960298694) (lf 13960298694)) (node (lf 13577380161131920359472) (lf 9002902895471056437256) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 11611119757) (lf 837764099630121004) (lf 11611119757) (lf 11611119757)) (node (lf 32439284424723) (lf 8043564137036567134252) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650887) (lf 1044940127917113380) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 1098959680723877908) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 1008913531397734458) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023593) (lf 1080966172666970164) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 882808887433527356) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 7305793448880598712356) (lf 2105473) (lf 2105473))) (node (node (lf 1026915284114751620) (lf 774704902110019612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738222010417) (lf 1080981565829988416) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 7674512142180183867400) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 1098981670956531760) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 9003056064037875679324) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1116985074618105896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 882810539720867852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 8117306059743079727116) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 9150422824656682041388) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 1098983323579875366) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 7748515297854340235284) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 136350381572160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 1135023662652096564) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 990899676537126980) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 1044926379994775590) (lf 17248952545) (lf 17248952545))) (node (node (lf 100616656707719) (lf 1080949679992504348) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 1135030259721961548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020816129425576) (lf 747672308155727880) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375433) (lf 1098993765584617520) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 9150422822457658785832) (lf 11611234445) (lf 11611234445)) (node (lf 51132995624981) (lf 105013292957716) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 6936804511016068513804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312389) (lf 1116999921649516590) (lf 10537312389) (lf 10537312389)) (node (lf 64325524299797) (lf 1116988373152989230) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555817037) (lf 105015708942384) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599005) (lf 8117315080136474017828) (lf 16980599005) (lf 16980599005))) (node (node (lf 990895282651873420) (lf 981902379597906006) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064504349) (lf 1008906378532192310) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 936842186350526506) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128487) (lf 1116978477548437532) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436399625) (lf 9298239994716249522262) (lf 5436399625) (lf 5436399625)) (node (lf 16175161517) (lf 891787497708060680) (lf 16175161517) (lf 16175161517)) (node (lf 3424599) (lf 8560136028093227171896) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7674728343549600366652) (lf 1106053)) (node (lf 101716168319113) (lf 6715389554328785485864) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132727140421) (lf 860277697908342792) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958123) (lf 8117414143935113560072) (lf 1958123) (lf 1958123))) (node (node (lf 13624369291) (lf 1008898686447255592) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 8265123222106065813544) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416725) (lf 105014366699556) (lf 16443416725) (lf 16443416725)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 100066497495094) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651826838) (lf 9150593962542034059310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1044932977064927282) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 8560090981101837107236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1400995) (lf 756690502795198492) (lf 1400995) (lf 1400995)) (node (lf 138551150198956) (lf 8043744288718243676218) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 882806686598234160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3473785) (lf 8117513256112264724548) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7822203205952626606120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1098983321566609416) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 9002947931467330224136) (lf 16175145169) (lf 16175145169))) (node (node (lf 1147016) (lf 963864889196724268) (lf 1147016) (lf 1147016)) (node (lf 92487031319405306755432466) (lf 94562295382060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711868629) (lf 860280998456541222) (lf 16711868629) (lf 16711868629)) (node (lf 136905641238713) (lf 9002812830075578630164) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 1135014320964337722) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 116553870213172) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695248) (lf 990895278490615868) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067521) (lf 9002902910864219226148) (lf 8658067521) (lf 8658067521))) (node (node (lf 56628540153895) (lf 783712100559470620) (lf 56628540153895) (lf 56628540153895)) (node (lf 96718788228421268288176160) (lf 1117024657037197376) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584161833) (lf 6125057697579801018376) (lf 7584161833) (lf 7584161833)) (node (lf 3522875) (lf 945863679390810160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 878296495806578716) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 819747496258879528) (lf 26941055131661) (lf 26941055131661)) (node (lf 102158438020456222074355730) (lf 909832137485139980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 6936741460621285212172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 95668450885678) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 1116987273641459756) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 860290894329774122) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 8560181044298291658772) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 117658683621452) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001260044443) (lf 1135026961187029044) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1098986069003329604) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 8117396146029278461990) (lf 3285391) (lf 3285391))) (node (node (lf 6715398561535624495238) (lf 8855256896282189807644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255266859) (lf 8560036922513145774088) (lf 8255266859) (lf 8255266859)) (node (lf 3244363) (lf 8560118010396182773810) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 1134996726765027356) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 981877083783823400) (lf 12684992653) (lf 12684992653)) (node (lf 64327672045637) (lf 846758100181942292) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 8560117989505461846028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 102265520603188) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 7822239238048180518958) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398294557) (lf 108864469516336) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 6936741473815424745508) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 1135024764781297750) (lf 221207) (lf 221207)) (node (lf 35738221977645) (lf 8043744286519220420662) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852597349) (lf 1098992671106433104) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 6936804527508742930474) (lf 3391773) (lf 3391773))) (node (node (lf 31339370061861) (lf 1008892084881031196) (lf 31339370061861) (lf 31339370061861)) (node (lf 7046995977) (lf 105012756471820) (lf 7046995977) (lf 7046995977)) (node (lf 16980517037) (lf 1044909887320358920) (lf 16980517037) (lf 16980517037)) (node (lf 3391835) (lf 7674728341350577111096) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 7674737350748855124028) (lf 1597573)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 860285394489851912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958063) (lf 7453367386077380771848) (lf 1958063) (lf 1958063))) (node (node (lf 9887652997285959254020) (lf 1116985077504344104) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 9298167911833444024360) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 882810541331480612) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926621122665) (lf 801722100888240148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1515657) (lf 1080963977066709046) (lf 1515657) (lf 1515657)) (node (lf 31339772813353) (lf 954863182198259764) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218709) (lf 882806688410271800) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105535) (lf 8560118002699601379364) (lf 2105535) (lf 2105535))) (node (node (lf 88255274414894044227608610) (lf 7822176177757792567324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 131948912148544) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 1044936275599491120) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 9003002007648207601732) (lf 2483134469)) (node (lf 102816082665643) (lf 9150368779262130241576) (lf 102816082665643) (lf 102816082665643)) (node (lf 7584096337) (lf 860277698176778252) (lf 7584096337) (lf 7584096337)) (node (lf 7852679251) (lf 666609713886167052) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 1080958476085526572) (lf 133603213598867) (lf 133603213598867)) (node (lf 2040023) (lf 860290894061338662) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 7674674278363839266836) (lf 17249018041) (lf 17249018041))) (node (node (lf 1286173) (lf 116561319460928) (lf 1286173) (lf 1286173)) (node (lf 67624059232299) (lf 138546787123252) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450596896) (lf 891820491177246788) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969249) (lf 9003056033251550101540) (lf 8657969249) (lf 8657969249))) (node (node (lf 56628003266567) (lf 8855220867485170778140) (lf 56628003266567) (lf 56628003266567)) (node (lf 614467) (lf 981902372551442508) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 6789140484234552836104) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 936857579513495600) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 107212853116956) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 8855256902879259574312) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929206034056162730178) (lf 990868890211549196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 8117333081340843999244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 9150666019036560490540) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407790235) (lf 936853737262678058) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 131952334995532) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150619963546) (lf 1135043453861691444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 990900782491205702) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 9002857875967457067046) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 8264979100320919928860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 8265123247394833252438) (lf 15503909063) (lf 15503909063)) (node (lf 1925323) (lf 7231889363602151653384) (lf 1925323) (lf 1925323)) (node (lf 3211601) (lf 9002857882564526833714) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11342520455) (lf 783718705078321192) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349391) (lf 1134999473396121640) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832804051) (lf 909832138022010900) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 7748479264659274694668) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 10939367476) (lf 1499287) (lf 1499287)) (node (lf 65424633258023) (lf 95662612414510) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767885) (lf 134153237332016) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980549821) (lf 8560054952304818077732) (lf 16980549821) (lf 16980549821))) (node (node (lf 1564827) (lf 1080987066810892384) (lf 1564827) (lf 1564827)) (node (lf 68723839311917) (lf 9298167919530025418806) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 8560136020396645777450) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999397) (lf 9298113862040845713436) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 105015709261880) (lf 1663051) (lf 1663051)) (node (lf 131957100675244) (lf 6936804508817045258248) (lf 131957100675244) (lf 131957100675244)) (node (lf 3408225) (lf 9002893914660080746552) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 8560226102284798001212) (lf 1597575)) (node (lf 1044936279962468488) (lf 8855211866882985787432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040730827) (lf 891817738707189768) (lf 16040730827) (lf 16040730827)) (node (lf 13577380161132323209296) (lf 7453376393276635529224) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11610988683) (lf 878297596391964716) (lf 11610988683) (lf 11610988683)) (node (lf 11215908654132681343016) (lf 6862972516317008347180) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248573974) (lf 936853736860024868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 936830091722620948) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 107214866481210) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136297) (lf 102258876825652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008927827197329564) (lf 1044940129259290680) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023663) (lf 7674692301558441803812) (lf 2023663) (lf 2023663))) (node (node (lf 774711505958748292) (lf 9150341751067296202780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 516143) (lf 1117009263874179136) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 6936642379230459625480) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 909830483788398640) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 9003056051943247773766) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 954855485616848936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1974481) (lf 105012756086796) (lf 1974481) (lf 1974481)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 1116999921515298860) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376418857106) (lf 819749695282135084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2040033) (lf 945860936248999974) (lf 2040033) (lf 2040033)) (node (lf 8389615707) (lf 7231970434992514236436) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 123156241842240) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 981901273039798324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752589652176) (lf 936856487451033668) (lf 140752589652176) (lf 140752589652176)) (node (lf 17249050865) (lf 828753594659766310) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120682653817520134) (lf 837755296490618908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1008926169741606988) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 7453223270889304653832) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 990906273405468720) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 107212853215260) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 837761894768394280) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929206034056095482002) (lf 1098955282677751820) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187076642734132) (lf 909804095509233676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371454885892) (lf 1008913530592428078) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325255864357) (lf 95662612316206) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126020867820175514) (lf 1044940128319766570) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14020102025499227422780) (lf 747687701318516772) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730829) (lf 981901277938794580) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 963870381587300406) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1098987173548294214) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 9002956955159259398182) (lf 3195149) (lf 3195149))) (node (node (lf 22542605918217) (lf 85767007764508) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436399685) (lf 8855446079352376918102) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 9002776794681489833992) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 9003056040948131495986) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 1080956277062467624) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206611) (lf 990896931314827284) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 6567779561946705330196) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 123158389325876) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 1080959575597252654) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555702301) (lf 882810542271004722) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 882795691481890852) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 1135030262339436640) (lf 6509830173) (lf 6509830173)) (node (lf 68723570810909) (lf 1008908577555349562) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241477) (lf 1044956066809110620) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 8560181056392919564330) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128457) (lf 8265123215508996046876) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772377291) (lf 120959097626716) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 7748461248061741924360) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 8117477220718175928376) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 9002956965054864048184) (lf 155655)) (node (lf 101716168335497) (lf 9298239962830412316700) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 666607515869544456) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 7305757404690416893960) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 954855490918711336) (lf 11476770955) (lf 11476770955)) (node (lf 130854635823270) (lf 9150539916047970631720) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803989) (lf 1098959680724262932) (lf 14832803989) (lf 14832803989)) (node (lf 16577880279) (lf 8560027921910960783380) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237141) (lf 138549404860468) (lf 1237141) (lf 1237141)) (node (lf 7010591510958326464662) (lf 8043735274921919152174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 945860937054306354) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 6789203550022498926628) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 139100906021021) (lf 1135009369000869946) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 5460866824533992112136) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1044932977064558640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3375481) (lf 8560181070686570725444) (lf 1597587)) (node (lf 58827831877675) (lf 6862972514117985091624) (lf 58827831877675) (lf 58827831877675)) (node (lf 15973613770) (lf 990896930509520904) (lf 15973613770) (lf 15973613770)) (node (lf 16175194345) (lf 8560199052099731406856) (lf 16175194345) (lf 16175194345))) (node (node (lf 774704907278172292) (lf 94568939257900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878470707) (lf 8855220876281263800364) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430036119) (lf 1044925280483532836) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 6936777493816350752788) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 1116994970222805044) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 891817742196850748) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8117450188125295378468) (lf 8658067577) (lf 8658067577))) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 35737953509409) (lf 1117010363385823296) (lf 35737953509409) (lf 35737953509409)) (node (lf 1908841) (lf 8117233999950018412552) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 891820483057057840) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1134999473396023336) (lf 1417261) (lf 1417261)) (node (lf 102157552558725185994768402) (lf 882782499154460684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 8560027917512914272268) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 94563100786732) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 105014769352746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8117450179329202356244) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 136352529055808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 1008923970718318644) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 1044942878508122180) (lf 942183) (lf 942183)) (node (lf 1157563659344281824) (lf 6936777503711955402790) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 127005875314855) (lf 1116978477548339228) (lf 127005875314855) (lf 127005875314855)) (node (lf 125358554259650) (lf 1117024657037197388) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117024664621465768) (lf 6789149491433807593480) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424585) (lf 1044956066809086000) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 92364077531176) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158341) (lf 860285395295158292) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 7231952416195958210572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 1135002774548742190) (lf 14295474325) (lf 14295474325)) (node (lf 64324987297813) (lf 1135002771930906670) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 105015977410608) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598973) (lf 8560036937906308562980) (lf 16980598973) (lf 16980598973))) (node (node (lf 990895282651824268) (lf 1008923975214694486) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723570860085) (lf 1116992771199696950) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1098989372571549770) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 990885382684278826) (lf 3293461) (lf 3293461))) (node (node (lf 31338833174537) (lf 1134992876326354972) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047012361) (lf 8855446081551400173658) (lf 7047012361) (lf 7047012361)) (node (lf 16980467885) (lf 936823494652854280) (lf 16980467885) (lf 16980467885)) (node (lf 3473751) (lf 9002857885863061717048) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 7748515319844572790844) (lf 1138821)) (node (lf 128105521160357) (lf 6862963506918730334248) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 860278797419986952) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 8560136001704948105224) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 8855419032465845207080) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 860285396368900132) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 7748380189865518874644) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416360585) (lf 963877534855512118) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 9150666020136072118318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 1098983324385181746) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 9002812838871671652388) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 6715371533333206204444) (lf 1466531) (lf 1466531)) (node (lf 138551150198940) (lf 8265105217603160948794) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 8117197971152999383048) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 891813885987192880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 8560235113882099269700) (lf 2483101701)) (node (lf 90068884532267570048622626) (lf 7895990182247599030312) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6510223437) (lf 1098953083654496264) (lf 6510223437) (lf 6510223437)) (node (lf 17248952529) (lf 8560280116893024223240) (lf 17248952529) (lf 17248952529))) (node (node (lf 1704076) (lf 963877534184423468) (lf 1704076) (lf 1704076)) (node (lf 102816619585683) (lf 954857684640104492) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761493) (lf 105014500917286) (lf 1761493) (lf 1761493)) (node (lf 16712114361) (lf 6936804515414115024916) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 10939367488) (lf 14698111115) (lf 14698111115)) (node (lf 136351858475176) (lf 123151745286196) (lf 136351858475176) (lf 136351858475176)) (node (lf 12986944728738600452128) (lf 1044940129527726140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034801) (lf 8560226089090658467876) (lf 8658034801) (lf 8658034801))) (node (node (lf 56627600613383) (lf 6862972507520915324956) (lf 56627600613383) (lf 56627600613383)) (node (lf 96718788228421268019740704) (lf 963886874261880908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 6272631650169745866760) (lf 8121032745) (lf 8121032745)) (node (lf 3277117) (lf 990899676335603760) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221666949) (lf 783715955829489692) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 7822239234749645635624) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 945860934504169484) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 7231889365801174908940) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 107214061174830) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 1135001672419377196) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 882810541734133802) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 9002902902068126203924) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 119857706909772) (lf 121506572230805) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 1080987063388209204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 909835989198389318) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707362447522) (lf 9150404801462079504412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 8855446078252865290324) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 9002758780282980319240) (lf 7181262891) (lf 7181262891)) (node (lf 3260747) (lf 9002839868166017318962) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188972292462395396) (lf 1135014318951071772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846771849111306380) (lf 1008898681950699560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995510293) (lf 882810540257738772) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 7231970430594467725324) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 107214866432052) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508531) (lf 9150404811357684154414) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605901) (lf 114362027737136) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050813) (lf 7231889378995314442276) (lf 17249050813) (lf 17249050813))) (node (node (lf 778267) (lf 1008926174237950042) (lf 778267) (lf 778267)) (node (lf 35738221977629) (lf 8265105215404137693238) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258181) (lf 990907379560972370) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7231970447087142141994) (lf 3490077) (lf 3490077))) (node (node (lf 26940786647049) (lf 1134992876326453276) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047094281) (lf 105013293342740) (lf 7047094281) (lf 7047094281)) (node (lf 16980418733) (lf 1098953083654111240) (lf 16980418733) (lf 16980418733)) (node (lf 3490139) (lf 7748515317645549535288) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 8560181066288524214332) (lf 1138823)) (node (lf 1044936279962468516) (lf 7895981175048344272936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052440094493458444) (lf 860288693024784392) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974385) (lf 7674728314962298044424) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 1116999921246863400) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695672361) (lf 9150666016837537234984) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 882795693293994020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 828743699055116308) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165137297544) (lf 1080971125167358006) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524279136309) (lf 1008906378532012084) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890928797) (lf 891817741928415288) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056439) (lf 9002839860469435924516) (lf 2056439) (lf 2056439))) (node (node (lf 88255274378863047984037892) (lf 8043537106642709839900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532543) (lf 136347495530560) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 666607514862911496) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 1098979471933243440) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 9003056050843736145988) (lf 4630618117)) (node (lf 129204361732267) (lf 819747494782468136) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513271053890756684) (lf 738667311078342668) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7852679219) (lf 6936642381429482881036) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 1080958479508570156) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 1116987273641361452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950549) (lf 882810541465698342) (lf 16711950549) (lf 16711950549)) (node (lf 16712016057) (lf 7748461254658811691028) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944730714125) (lf 117660831105088) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 116553870311476) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305041) (lf 891820484734795844) (lf 15101305041) (lf 15101305041)) (node (lf 8657969217) (lf 765703199339659302) (lf 8657969217) (lf 8657969217))) (node (node (lf 88858040197222780681601030) (lf 9150368772665060474908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 136904835915945) (lf 6936714436824497684488) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 945864778902454320) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 9150404808059149271080) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1044940126306500620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389300) (lf 8560054939110678544396) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182836931262867980292) (lf 963877534318641198) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 819750793317351470) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126020867820241098) (lf 945860936517435434) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329235005) (lf 8560280123490093989908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 131954482479180) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 7822257256844736544822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 990900776048754758) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 7748515307749944885286) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 8855274910680699322396) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 8855419057754612645974) (lf 14430036103) (lf 14430036103)) (node (lf 1925291) (lf 7305676339897124077576) (lf 1925291) (lf 1925291)) (node (lf 3162451) (lf 8117450195821876772914) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122437) (lf 878297596123529256) (lf 1122437) (lf 1122437)) (node (lf 61026184060971) (lf 954855485617045544) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916741) (lf 936853735786283028) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 8560136003903971360780) (lf 8121147495) (lf 8121147495))) (node (node (lf 1761431) (lf 117660831105076) (lf 1761431) (lf 1761431)) (node (lf 93696104730989123407855638) (lf 954858784151830574) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 860288695843356722) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 801730896981262372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564823) (lf 1080987068958376032) (lf 1564823) (lf 1564823)) (node (lf 68723839311901) (lf 9150666024534118629430) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778560549) (lf 1098993770618060882) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 9002857878166480322602) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 8043744272225569259548) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256454401242972170) (lf 105015977697340) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 138554573144236) (lf 7231952413996934955016) (lf 138554573144236) (lf 138554573144236)) (node (lf 3440993) (lf 7674737348549831868472) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 8560235109484052758588) (lf 1204363)) (node (lf 1044936279962452104) (lf 9150359772062875484200) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040730823) (lf 909832137216704520) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488242360368) (lf 7674737322161552801800) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 95118293049483) (lf 94568939159596) (lf 95118293049483) (lf 95118293049483)) (node (lf 11216124826914795126824) (lf 783720897457799212) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134471) (lf 945860936114782244) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125199416) (lf 945837291111579668) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 102265520750650) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542185) (lf 102259682132020) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135030266232520860) (lf 1044936275599810616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 8117414159328276348964) (lf 2023615) (lf 2023615))) (node (node (lf 1026915284316102818) (lf 9297915703657241051164) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1564859) (lf 1135023662652096576) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 936852081955274800) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 8560280157574954451026) (lf 9463472261)) (node (lf 8633913991695816810658) (lf 963862685005807656) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16175079633) (lf 860285394758287372) (lf 16175079633) (lf 16175079633)) (node (lf 16443662547) (lf 6936714439023520940044) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7822239236948668891180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983060) (lf 990896932522786854) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615675) (lf 8560136008302017871892) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 123158389325888) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648939) (lf 1008922871206674484) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 945863686705791044) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 846767993437683750) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059377319) (lf 85766202359836) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 1135026961187029068) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 8117306057544056471560) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 1044949469739221040) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 89620667269148) (lf 10134560903) (lf 10134560903)) (node (lf 11611234469) (lf 7822257249148155150376) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 860277698713649172) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 936825693676109836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645553156100) (lf 1080959579020197934) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 64325255864341) (lf 954858784151732270) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020317460381850) (lf 1044928579018416170) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020102025498824769596) (lf 6789149506826970382372) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 846763051944411276) (lf 1008922875703066708) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026781) (lf 1008906378532094006) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1098987168514957382) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8560280133385698639910) (lf 3244301) (lf 3244301))) (node (node (lf 57727112241189) (lf 954848888547180572) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047012421) (lf 9150593984532266614870) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 828737101985349640) (lf 16846250155) (lf 16846250155)) (node (lf 3293523) (lf 7231970454783723536440) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 1116985074618302504) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 990873288258060308) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 6789140490831622602772) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 131952334995508) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 1116988373153087534) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 882803389875388466) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 936838887815643172) (lf 1056887) (lf 1056887))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 6510092321) (lf 6510092321)) (node (lf 68723570745373) (lf 1080966172667019322) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241445) (lf 1098999268176199772) (lf 15638241445) (lf 15638241445)) (node (lf 3260709) (lf 8560226092389193351210) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999369) (lf 8855419025868775440412) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698504331) (lf 127556167467103) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 8117396129536604045320) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 7748569360841078079544) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155659) (lf 3211625) (lf 8560280143281303289912) (lf 155659)) (node (lf 128105521160359) (lf 6420241649148895789096) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 860268901815189512) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 7674692286165279014920) (lf 1974511) (lf 1974511))) (node (node (lf 13624254603) (lf 963877533915988008) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365801) (lf 8265105207707556298792) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 860278799299035172) (lf 16443416773) (lf 16443416773)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 100066497396790) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 8855392014166615818286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890978005) (lf 990896933328093234) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 6936777502612443775012) (lf 974959) (lf 974959))) (node (node (lf 1351843) (lf 6346436651858344083484) (lf 1351843) (lf 1351843)) (node (lf 139100905906333) (lf 8043735281518988918842) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 1098976173398310960) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 783718698434543656) (lf 32438747488267) (lf 32438747488267)) (node (lf 15973613766) (lf 1044940126038065160) (lf 15973613766) (lf 15973613766)) (node (lf 16175194321) (lf 9002920909869565952008) (lf 16175194321) (lf 16175194321))) (node (node (lf 3154239499) (lf 107213926957100) (lf 3154239499) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 819749693805723692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108003719927611542) (lf 1098983323445657636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018101) (lf 7305712375291212873748) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 1135009369000722484) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 945860937725395004) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 8560172045895129923620) (lf 8658067569) (lf 8658067569))) (node (node (lf 30239724216359) (lf 9150359765465805717532) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788228421268288241712) (lf 1080987063388209216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121098345) (lf 8559955857719852957704) (lf 8121098345) (lf 8121098345)) (node (lf 3359035) (lf 909834881834975280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 756694358065217564) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 6863008542915004121128) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438002440724053245970) (lf 891817738975625228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 9002749775282748817420) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 837765199141748782) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 954857684640202796) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 860285396771553322) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 8560172037099036901396) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 138549404860480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 1080981565829988404) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1044942872669577284) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 6936804525309719674918) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 1134992876326256668) (lf 100617059360903) (lf 100617059360903)) (node (lf 116561454579844) (lf 8265105231896812109908) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621449384) (lf 6936723444023752441864) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457353) (lf 1098999263142838320) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 954855485616947240) (lf 12684992677) (lf 12684992677)) (node (lf 46734814781461) (lf 860288693830090772) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 7453313345080875483148) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 1135014320159031342) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 6863008546213539004462) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 107764957872176) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050869) (lf 765702099828031524) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 33539064438813) (lf 8265096208204882935862) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 1098989367538212938) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1044928579018031146) (lf 3326229) (lf 3326229))) (node (node (lf 57728185999399) (lf 954848888547278876) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047094341) (lf 9150666047623862812768) (lf 7047094341) (lf 7047094341)) (node (lf 16980517093) (lf 945830694041813000) (lf 16980517093) (lf 16980517093)) (node (lf 3490135) (lf 7305793459875714990136) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 8560172059089269456956) (lf 1204357)) (node (lf 128104447385737) (lf 774711499179786280) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132727140365) (lf 860280996443275272) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958119) (lf 9002857859474782650376) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 1080956280485314600) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 8855446054063609479208) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 860288694903832612) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150697582724241866934) (lf 9002758786880050085908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220745) (lf 981884785264377910) (lf 1220745) (lf 1220745)) (node (lf 1515577) (lf 837769590141796404) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 860290895269298232) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 6936804524210208047140) (lf 2105591) (lf 2105591))) (node (node (lf 1351717) (lf 756690503600504860) (lf 1351717) (lf 1351717)) (node (lf 1135011022429847708) (lf 119852807848000) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 6051198663690790535176) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 936849882931986480) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 9002956971651933814852) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 8264925063722461151272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965261) (lf 860268902083624972) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731804368) (lf 9003001974662858768392) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1704072) (lf 981879287706239020) (lf 1704072) (lf 1704072)) (node (lf 133603213631667) (lf 963864884029063212) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950551) (lf 860285396503117862) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 7231952420594004721684) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 13086851136) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 131948912050228) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1044938474623066172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 8560280132286187012132) (lf 8658034785) (lf 8658034785))) (node (node (lf 30239724199943) (lf 783712101364776988) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 981901273039798348) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 738665108900970504) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3350935) (lf 1044942872669356080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 7896026211044618059816) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361361107) (lf 945832893937762316) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867123) (lf 7305676342096147333132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 95668450983982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 8043735273822407524396) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 882798991828877354) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 123156241842252) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 1117015860944044084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 936857586962661446) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8117414160427787976742) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 837755296893321244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6912925767) (lf 9150593983432754987092) (lf 6912925767) (lf 6912925767)) (node (lf 1958123) (lf 765686706665242632) (lf 1958123) (lf 1958123)) (node (lf 3293515) (lf 8117414167024857743410) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122439) (lf 774711505823563816) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1080956277062369320) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 882786897200971796) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 7305757406889440149516) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237139) (lf 10939269172) (lf 1237139) (lf 1237139)) (node (lf 65424767508519) (lf 7822257252446690033710) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398229021) (lf 120952655151152) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 7305676355290286866468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 8265123229802647207990) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258149) (lf 990907373118521426) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 7305757423382114566186) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128485) (lf 8043735265026314502172) (lf 57727649128485) (lf 57727649128485)) (node (lf 1477224662940811272) (lf 105014769737770) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 138554573144292) (lf 8117369107938839773192) (lf 138554573144292) (lf 138554573144292)) (node (lf 3318163) (lf 8117450199120411656248) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 7748542341442337062972) (lf 1204359)) (node (lf 1044928033423917192) (lf 8043555127638289121320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249052440094493409292) (lf 882810539452432392) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 70926084153393) (lf 8560172030501967134728) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 81000834017453136196747268) (lf 1134999476013858856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 9298275998224501112872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 891817740586237988) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 846758097833033748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 1080963973643681844) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218653) (lf 945860937456959544) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 7231970443788607258660) (lf 2056431) (lf 2056431))) (node (node (lf 88255274414891845003001860) (lf 8264898035527627112476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516155) (lf 1008922871206674496) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 6567707497755597504520) (lf 15638257863) (lf 15638257863)) (node (lf 3195187) (lf 882808885621522480) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 102815948431499) (lf 92363272126504) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079633) (lf 860278797688422412) (lf 16175079633) (lf 16175079633)) (node (lf 7718199347) (lf 6272631652368769122316) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 1080971124496269356) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 1135001672419278892) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843413) (lf 882796792805621798) (lf 1843413) (lf 1843413)) (node (lf 9445854497302812360888) (lf 8560117993903508357140) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025429) (lf 119857706909760) (lf 33537051025429) (lf 33537051025429)) (node (lf 67623924949035) (lf 123151745384500) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 909834889686761540) (lf 17248821469) (lf 17248821469)) (node (lf 8657838145) (lf 6936741474914936373286) (lf 8657838145) (lf 8657838145))) (node (node (lf 88859811120685952419553314) (lf 9297942725255005323292) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 1117010363385823308) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 7231862342004387381256) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473729) (lf 1044943972181000240) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 837759151358033948) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 9297978760649094119464) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929188018558074372242) (lf 1044912086343999500) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434528969722038816768052) (lf 846753699786522636) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981046450943836164) (lf 981880387217866798) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64325524332597) (lf 837765192095268910) (lf 64325524332597) (lf 64325524332597)) (node (lf 990912328639266970) (lf 990896932791222314) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14020102025499227619388) (lf 9003001981259928535060) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121506572181645) (lf 136350381572172) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 100060658925622) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1044943978019749958) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 9002893904764476096550) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 9150422815860589019164) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777927) (lf 9150566962934502342742) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 8117333079141820743688) (lf 16040943819) (lf 16040943819)) (node (lf 3195219) (lf 9002902918560800620594) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11342520453) (lf 92369915904040) (lf 11342520453) (lf 11342520453)) (node (lf 26941189316623) (lf 981877083783921704) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416787) (lf 945860935041040404) (lf 16443416787) (lf 16443416787)) (node (lf 8121147479) (lf 9002857861673805905932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 119857706909748) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 963865983540789294) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 860290894866645042) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980353213) (lf 828752495148138532) (lf 16980353213) (lf 16980353213))) (node (node (lf 12751945878) (lf 1117015863829921888) (lf 12751945878) (lf 12751945878)) (node (lf 33538661785629) (lf 102259682181178) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908965) (lf 1098993765584724050) (lf 1908965) (lf 1908965)) (node (lf 3178789) (lf 7305793452179133595690) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061833) (lf 8265105201110486532124) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233316286277107722) (lf 107764958093380) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554170441900) (lf 7305739390291907379208) (lf 138554170441900) (lf 138554170441900)) (node (lf 3473761) (lf 7748524324844804292664) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 9003002003250161090620) (lf 1335435)) (node (lf 1400875) (lf 9297933724652820332584) (lf 1400875) (lf 1400875)) (node (lf 16040681671) (lf 936853734980976648) (lf 16040681671) (lf 16040681671)) (node (lf 13577380161132323012656) (lf 8117459179931387346952) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537246853) (lf 107213926858796) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 783720898263105580) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 990896932388569124) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 990873288056373268) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361555) (lf 954865386523361338) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023605) (lf 954865381221548084) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135028616763703452) (lf 1098983324787834936) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 8560136017098110894116) (lf 1958079) (lf 1958079))) (node (node (lf 8412490009117514285188) (lf 774704901304713244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564855) (lf 981902372551442496) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 990895278289027120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 9003002015344788996178) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1008898681950601256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 860288693293219852) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 7231862344203410636812) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 95668450787374) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 9150404810258172526636) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 990883183862710310) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9002857866071852417044) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 131952334995520) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648923) (lf 1080980466318344244) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 945863680263340100) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 936839987327270950) (lf 17249018097) (lf 17249018097))) (node (node (lf 96218610196615) (lf 954848888547082268) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 1080987063388209228) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 8560027915313891016712) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 990907372917112880) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059277) (lf 8264979106917989695528) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 860278798225293332) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 990868890009862156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 1080971124630487086) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 1008901980485484590) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 1098983323848310826) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 6936723459416915230756) (lf 16980599029) (lf 16980599029))) (node (node (lf 990878240020267148) (lf 1008922877850550356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311931) (lf 1116992771199598646) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 990902981514461258) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 846770192460939306) (lf 3293453) (lf 3293453))) (node (node (lf 31339370061863) (lf 1008892084880932892) (lf 31339370061863) (lf 31339370061863)) (node (lf 4765294601) (lf 9298167937122211463254) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 846751500763267080) (lf 15772246187) (lf 15772246187)) (node (lf 3342675) (lf 7305757431078695960632) (lf 3342675) (lf 3342675)))) (node (node (node (lf 5033271307) (lf 92369916002344) (lf 5033271307) (lf 5033271307)) (node (lf 104465350082726) (lf 1134999473396219944) (lf 104465350082726) (lf 104465350082726)) (node (lf 134704470319253) (lf 1044940126843371540) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 6936714443421567451156) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 131954482479156) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 1135002771931004974) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 891817741525762098) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056879) (lf 990882084149395492) (lf 1056879) (lf 1056879))) (node (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 95509714830349899516968988) (lf 1116994970222854202) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2007269) (lf 1098999263142862940) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 828760191729549360) (lf 3309861) (lf 3309861))) (node (node (lf 101716168335525) (lf 9298140883638609985564) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 134153237332063) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960495) (lf 8560117987306438590472) (lf 7449960495) (lf 7449960495)) (node (lf 3162467) (lf 8560226100085774745656) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p27261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43fe1ce90fea1bb061c86e50df830e437a856c737215943a62e690e8a18b192486250b9877642e2847c18d211d41fe0c3907ea24b012483250698af641a205fc39d017d416e288905a89130134244428187420a020d0c1870341066e0c3819a833b061c0ce423b831608ea11fc18b047d08f60c5823c878f0edc1e343c5876e0f12183c39f060d0c2e1cf830a861b0e7c1864453877a114a1aac39d06a90d3e1ce834e869b0e741a641d1831207420e6c1890399074e0c481d28483062c12042b5831a0ad215cc18d0571116e1de845a88ab0ef422a41cb8312072a1ecc3b907b10c161cf830486130e7c18442bd831a0af215bc18d056d0aee0c682ba8487062c12143ff87760ffa22cc3bd08b141461dd9050a2230ca4888510b8b06442a87ac18b21e9448e2c390c8a1cb061c87250a5831a4292849c39f21251f3e02487ce85fb062417e5121809a124a88fc5790cd1447627f8b38a23713e459c4283839607442ce82828fcf1e8c3fd87e68f4320a43d0511996fe2d3a88bc12302b93a3e0e581cd0016152c0d04e8b9d163a3a88ac765103d444e2ac801b039d44461cf868301e60c22887c5230e6e14ba7aac35d221d3a3636285110df1115e1de84569d173a2c74684711ea93a2e23484651d15443e27b8b7ea1070e84841510d82f20d7408c8144a05711a4815502d88e211a4816503f825a05da7adc5770b851dbe3de876e96ff05f45bf44c5823a1afc22084c49eaf1b1c1a745338a4614ca1e5c043079518162cc85c28c07181430185669c170e7c07983049b1b1fd4413c829104d3616051816495872b0c6c6813f028236126c6cda502763632561cd9b1b1604f470549d79dae40cc233903e88af192422b49a79586278c4eb835b134d0276090809d02b93a3e7478f5b08ce3d5a7e1cfb11d46119c7e14457819a115a5bfc5230e6e14bc85883aa95872dfc565835d1585442e0238269033d0d461ce8350a21305c408a47918f5e1e42883d103220b017c0e851038b42167439042a9830a0aa25bfc36706e22dfa880c3bd0186115a87fc6c706a143f61de84568eaf1fbc3ab50fb81e60c2a87cc1890b3207321a9c39d06a543de1ce86c706a543d62ef808d048143ce39286530db143c605180ac850b0e8414241a3830e161c0d150ef830601f411546118c2218342b34231830601f411850ed8e4e1b62875c39d0c7618fc1a750e98306020411850e7830e099486e47c18fde1f02872c589009e0682871c0b7006e0b94234908b21c3421c06c47658fde1d9286fc0470335437602381a2a1b715fc3798668a1b31bd4241866a8ecf1ebc3b350558b46415286bc0d3028943562bb85990d81434e21c8424a1a317f430f50cf8e560ea2866c6c10e721c82358c6a30d621c82865c081045d1e564178794a193061c02581a0a18f159c32e85eea18b033422d42f587320bd2861c57d033d42b61ca90ac8563009c82f82b10611430612d90bf808e067a85ec0f9004e047c0bb41438a4614c40a1876b8fe61b0e41b876a8d831b0c3608566833f061c0cf41cf8312073a82ac18920a942ee08d84c6a173021c1ff50b78d92113c26c50b58aee174c2f950b38a4605f4856853121631ee43fcc7fb0ff142be1cc8317215b05f41d650ab808a02f401350a9873a1b4439050a78cc61be2852c649019a0ae2851c6390ace19fc33650a185a211c405a80daa13f15bc0cb509d8112156c2ac85550486049c01347558ef220c43aa509b8d8e1c8284cc6f70be9425e0f78247032942560bf82e1049a0662849c68d01fe0c22080c10102ed424631486250e41423e32386d10575423623480b701b5422e2b982e50331422606d90878efa1d8e4058762a10b1b4c2f286550c62159a841c6090509420636284d8a0ff15f40ce507d8b7a41ee35090798d5e1c8283bc5d3084e1c4438b86250df217ba17ec599040e0bf403181d0817f1b3c1a740bd817e02f40bb5075830e160c0d150738f2a20bc40d50718c261092837c3a105053fee3098428900f06347fd47c9a0ba05da001c82f0f91000600180010b1e06e2249c3b709251e2641787888fb703d40bb474b8e961f6a3a4c749100d12261db8489078d0f261db858907911e5e3e588230fb11e163c288310f2d41b641887848927161424947cf876e15ec1e4449389260f2a13fc3a104fd1d3e3a787cea0d71e14418878aa0d31224833c3b707951e0e4178782a0cb0edc1e4478d90461e32831c18703454186061847901d117e604f815e81f303e407e80268beb17e42a685f4a0bf03ec07b8026a0bb03c40778026a0b71b1482cc12509b1415e2bb862ea0ab019c0e843ab872a0eaa3a9c7f70ea6204c30f467180e201dc013466b8ce2153c3354a55a0aa0c7c188831d14a9415682a8b5f062629c282ac315064229225bcc36116f13fee060863f05713fa67f48fef080e3fea7f4c40908223fa2828c121024a0ffa7e6c12302423f32826c189003615640e9419582fe0652157c1890aae0abc0e94f059e0a41448264e619cc238f41678e76a0a3414479082c11fa53c1678282d7057e0b4c78650538e261c340918350a0a30b1416d8f06a09f3be41678f80a09b3c148264fcd8182009c2b182ba9e0b3f3416582e11e093f3678a82c71f9941367878fc9059e3f92825c7132093018c0bb5047808a03a2822c17d0751) (q (ReplayFast.packedGroup 6 0xd5c59c84ff138a0e1c5988ab50e6e05f4149916489ff45f427f91270e7617e48958b4f14860d5c0bd84fb16621cdc8a9839903d61ff43dd87bca2fb44ac8b9d12d169d449e8b9912b169e2cc40be8b530e52290c1ab8b3909f20e648a987f30526207455a913d224d45ee0758176a2e745cc8958b4f16622d4c5218357167210ac27c8b7f22f343c41498ab4a2e744ac5a78b53138a0e441c684fd06ae44ac5a78b31148644f45bf513380be073a883c72909f2441c1cc512b89fe44ac899843d22e544ce598913309fe290c14991778bd62ad28bac3ab22db43543d9513394862cc48ba916d09fe1d0c29d815b226644ac8b95175966245b48958a4307220e3489e9173967245cc6f284b700ea2d041e383c11f5145ce03580aea2e316640e7516f8b020f128b6c43d09fd45ae28b853aa2bf1bdc29d512b89fe1d0c21590b38c0e18bc82b912b084d06762c1819c8ddf049426d46238b460f6227fc6230e221c343918b5114860d5c59c84ff169e10c43a290b30dde455459889c502fa454c1c283870756138c3db8b491026049430f84db0bfa3eee87a906f15c513fe5218b510c462ce439e8b3105322d4c8af84390a6e12dc5a084ff1f75457e5a89143885e2ce284bd0970c3d1bfe09786d109b5188e5a88a4306ae2ce48a190b30c4627148af8b308c47290c5a890b30b562ce421783571662459c3db88130c3b188c37f861ca287290c5a885ab167210bc5a987272166188c40b87f922862d3c27c839922d305f459851439672290c5a8842f0b562d4c85987270c46203c40e88190f7645a44e285f50e4e0d5c1c08b250d7a1b6c26f9142a2d32d441ab8b3122cf05e48a05165a2b2458e3dc91618ff214ca8aac35702f613ec8aa51418e6a0eaa2fccb3906ae17e48a08b3114860e1c55a829322bf456c5a7915d82fa1cdc1d587b90ff210b4299515b8a2e450a8acc7370755453602081a0a28327148a08b4f229245328abc76b028d45364e29141169e05ec1ab8b39229a10b48aacb3122a71cdc1d59151a1620e628a6ca43229a17e452190b3229f17ac5a8514d956a0a4c598514b8af2170a8a4c4fb1671451e01e9145810e02928a0d141228710e429d51418dee17e2898c7bb103144be02090c6a1670a645985097a27e14ca2fcc5f916a6425c2fc8b53096e42ca894c10902ed449e59291198d7a1b6a2fccb53166244c45218357225e2ad4149911914862cc45a99131225e2ad414985f900ea066c77f815b226917e68988a4316a62cc4897838b02462ad414991272252066c058804b0a6a17e2897c72b06ae0e040518b250d7a44d45a7817d220e44ba89ac439015944ce89980aca2632d4c4e29131138a2d4c5988391071a1cac0bc8357148644f41d587b90ff244bc5a78a43227a44d421c853b096e43645a09141225202b28a0c4b71b5e3c0c08780751cf211c41e38efaa26b01ac89a8265224d44fe3fc8816a27b0a641468b5115c608cc89dc60920dd44e6309906ea24f3bfc8938daea26f44cc057513580d602aa899c299087a2d42898c4fd0a062d3c25b8b40a25f0e64896c42d167144ae2cb85c2a253099486f512780d614d4057511d8af60f1288dc7f50fc61262883c6db21f720743f950e383d23c0286ac81d0db5433e3dc87f9221d432e3c88774a18f15f40d050bb824a2d2202ec05d02ed42ce88e8b40a15f1d343b9480182de2002853c607084d4286303862ea13f01040cd5097a2362d3a84ac4651d31422e3d38338a10b033432482baa0ef207436e50458aee41da7e6c5ed210921161d0817685630e7c15848438afe431a141c189050521061cf90fa907f0624883414382f6050a1cac395216520f60c68fcc898b149426248378312435241ac395219d20c60bf90e2905f173486548298a4a42ea411c037211520562b990948ff705fc84f47ef8e6e42ba3f6c039214114c639c90a6854f15bc84b4185830a0a9a0c8c17f03210eb61ca83ac845b060c116422f830608ba1fcc3b307f10e66291853085ef0e6417b41bb830206ea0dbc181036d06e60c081b8836b06040da42f987320be20cbc17f032d064e0bf81928457060c115419982fe0662155c18505551ef61ca904487530e541d443a7872a0e9a1e1c3af0785111e1da844688870ed4221444b876a112a222c3b50889131e29284c68ee31ef43b847bb8f7a1eea3d5c7bd0f551e963de87a482df1fec0b7476d8ff61db23d7c7fb0fd900263d780088f031ebc3c0479d8f5e1e723a6c7ef0e991d7e3f7875e8fbb1fbc3ee4813902a204a3e3c8150f8d1f8e41487e28f8b20a43e2481d906e20d23f5c8370fd51f4641b87d08f5320dc3d447ff907e1ffa3a8c83f0ea11fa641f87e88fc320fc3f047a7907e1e9a3cfc83f0f3d202e405881c8f5b202c3d647cb90461f2a3c9c8230f251d76411875c8fa720c43e94549905e15223a3c82f0e8d1f5641787d48e172114385480390821c2a400c8430e151ffe41e870a8a931ffc2a44775900615223b9c8010a9105be3b9816e8ee31dd40b747518ee205ba004c75100111d363a680088e8f1d1c004448f809a123c8334339872e0ce219dc3970675126629384988937149c24d43f587660fd21fbc3b307ed11261da84488a5f148c297452b8a4614aa296c5230a59443e0be910e9eaf0e747ab43cb876e0f2a882c1892209) (ReplayFast.packedGroup 6 0xbe44148b53167213ec2188b511fc23e7a414cb310df6271417c91a68df72cc44e28b2516322d447f089c516622c9458c8b511d362d3c72e808f0a122d2408d84df02f2450c0a386fb0ed21fa4414860707e6434a80cc043078d3a6e5928b1916a22cc44e28fe109be3a6a7f0c37122ed2c9626f89c5166205e45a983750e56466c3dc876d16722c645a88e5d011e450c8ce811702362c945a4839d00ba10ac2168b4f0e86181c0bb842721520194252859f07b13a6e5bf8b309cbb17e402e4b19967210bc02e4233967214147cf405d84662c6402e8b3122f246b2676c17d22a5017658c823305f2240c4808ced1f3a397455a8b3106e60d6c5a98b2502461b1c1a880ad0132027c057817700ba03140134e5d963208cc8784b1984663f8458c8b311cba2ad41448293052e2b8c5218b510e76441a72ecfe1229e2c648d98b30963340648ae8e5d138a2cc41ae8b25046633b44818901015e026c050905d00de2c640bb4e5d938a08cc0588e5d0276043c74d5019956a271411982f91f3a0dc45984fe1938a08cc17c8b531672468c7f08ab501220df473885f516620a241498ae3148618248378085014a01dc0574fe1938a2d4c8bf89c516a6468c11982f9166240645a7913d04d23c6c8b58a4303d644dc0898fe0a2d708cc895513d846602b280cc9c516a62ce4598872b05f208cc2829019234645ac29483990a3a1fcc361881d227a023c0a3919d022e2c94368826306a544f6598872b046602c436d86bd164a44f403c8a42a36708cc14c91ada256290a8d1c23305f23e748bfc375166145ae0bc8b30a2d3010483a515d84660be47ce47eb8fd61fca8a1c3ab21a3051c3b687b8a17b1cf48b54233887608ca85dc7e10fe214ca3f7c0f5094d08ce21c8b510fde2cc414c829714862ad41199143138908ce3f78b5116620a445718297156a0a645218b4f02fa2ce439984fb07321fcc361918105f2240c480808f233a2c948bf82330e2e09fc1a981bf1633049c8c14817813e42f220ac11908291fbe5a7916916a22d3c59c90d1138a2cc439982f9120624043f78ab523462d4c40b861f0c3a17ec2fe8ae3074241bc14285ab22ba290c1ad81bf164a048c363823902ee0d4406280270ce2027c055481785f2240c480881710321fe43dd839922b2138c85d835b1692026404f8b25024a416c362839d02ee0d4482f90a48fdf2d445a78b3921a2271459887331206240405190bb07321ff43dd91ad15c60e84055918114861fbc58c80f3236301d40378177235f047c0908026a1770be485d51ad8bfa46ae399875307314346598873309f60e648a987f706ba0dc44098b25156a1ccc8688ae322fe17ec30f50d18e6643428d4c12702ed42ee26f84e3217510561b48414a34f13f41ba8f9e901b203430f50f7824643da8d2c6bd06be1b6a8d1c6d30be9396e72f8e59080a396a8b6d16d075546863658351233f190c3904fb98096418a3dbc1230f6d3e9e7dc841108123e9a7dccfad080e3ee285dd0bb02c5467608c835d028d466e1ba872b0755465e27e872907313eee84090a521fd1ede119917f0e2e0d4a20ac6bd06750be617c87b7082a10ac2fc815b1f762ce421684158f6e465c8cd84151f772d3c27fc7430a751056598919705f21edc27f8fbb156a10545a983850e762c948838ae3051208847b1915b8baa08f2883c6090c5e456c05744159f762cc40be873723362ce48cb82f906ae1b4c88384f907161ae435d839902462d243f984db0fa20fcc056808f08293eee8cb82f909fe028c7dd519ba32e0be427f815b1f7546662c29066a32f10ec3db519582fa1cdc29951758e5645d28b6c6bb22d946363e387f6a2bf038c06f8026a2b708248415143814646023dbc2f90f6e450c39e915aa2871edc17c843921e217d27ddc07901611ede5a882f906ae2d3c399843322860e141c38b31156a05f414b914122a61edc26f88131672138c30f8b490bf617f436281251f76136a8a1cb53169e2d4417c8357167213e4598817d22a60a5c8a180a31569450e8c084fe85f30be48a18b4f0e7a46348af519380920f1a8c6d18d228744b427f914316a2464603c9155887602ba8a1d143156a455414b8b308c1b09fc142860d0481463e08c9189828e1b0c3f9852ca2ab45544e2514385f217ac8a15149896e19b28a1cb51228627148a48b4f05f21cf45988b510e6a0e0c592811909fe240c480918f0a76137c2898b4116720f048c883c723123ea28c8c077014202c28c7d149231b10e45a7518985224624571518ba0be0c2a8c4c3a102f20d5c03c9181011e028404d825f028e417413f86c3037e1ecc8c183a9017a0c3c08a514996a210cc5a882f907062c944e2914916621cd408c817909fe0d5c1cc87f30d86051c0479180a2ab455459c42f985f20e428c3c6d109b90be617c8b51087644ac27f51858bd2159a8c1c0a10136009a8bec0ed09350be64e28b5322fa2d3c17c8b38a30301e4055517b81e60c2217cc4fd0e5205ec27f835708620e643fa87f30f42207436d87030d721aec35e8b49164a04bc1ce8b31224e2b8c119835504fe0a7c0d281bd163245ec17c42b38d96049c1598354a24f17f41489126a2ff08cc837517d872210e413580aca25701e40575127a2ce44c430f483b8db61dbe3b7883a8bf310ac05644ffa2fa449c8958b4f1486))) (q (ReplayFast.packedGroup 6 0x32cc65682cb06622c6c1d18cb1041602aa4e8c2ed04ba321a248c07d012d121e4e882ed190e012c2c39063048a09741348cab186e01f45bb8487224232f465a84910de2103465c8b850266024a5c2c5350a412dde1768c870096161c8318269186e0974655807d13a2091404a49d185da321c025858720c609141cf839d120632bc0b987590eb61e243a48cbb196609741348cab186e0cc4118853f0a8617246608b77197a058c0a089d096ef0e743788b85163a0dbc5bb4cc185da321c025858720c609a461b81f103aa121c65e84910de219ac2f786910c2a16ec2d78cc099770bb4643804b0b0e099c831475d8eba1dea243c411224232d2176d1a7195e0bb41668c5f058246e2176c1f1238647141088c0d005a32ec65a857b0222317c17684870efe1d9406c91df88ba0f12243d1c523861ad465d8cb503e20844606802d195a07540cb81910ae6094c6618cb3090e4776379866a9977470c0f891c50422303401681d50aea065c3bf87650d6a044462f82ed01b2119c22e84711976330c31e91d38af219b28e2d1c31982474c8e28cb4a3b7055c82351d98c7a1bc433751d782be0e228eac9bd13760d7c4e351d383e2063c8e78216a3a3021411d51cf808647362c09064a397036484387fa85d715ec0ba82eaa38707c40ba91c3239301e408a51c383e2063c8e0c10f042546d624e9100a36703941c64493807e124a8d3c1f103aa0e741cf82b7056a4294481863f016632ec62f8cc308d20b9401b857321c2065a88dc80b0ef907c68d38c87236a0e7c0f88b11146a0e8488d51a783e20e7c1d091b3234d46ee65983311955469e8df8caf21ca32d40f88cc32376317c176803908e2469c31a82a90f361d9406c51bf873a0e7c15b82b50a9e003c0d051a7a34e0b4465751bb99860e741cf8903009646fc65781a1058a15f465891b7a37a0cb28d9d1b7162228d488dd1b315a942ee02190648fcf1bcc1c542ed873a0e7c05980b5056a32ba0f8c1f1061e470c64391c123761ad408984b3198230340fa83e5147a19ec07691570fce126a0f8d1c102ea1c4c38e90bb0d6e12e40f88cb50af60bae83383cb009a04520f8d1bb1962470485d84b9238e12ec2598cc32386321c1ce839f08e211942358c5f1206043c6578c0d05d60bb40f88a37147a446c51f51c794760c5c59543cb8af60f2a85dccb12386321c85d81eb195942ee658839f073a471c4818caf05da0bac8dd8a3723821aa408784b3097633046068a3d147e05f439b83e507da42ec24d51c7a37632c48e18c87238205d462f81150d5212cc25c84bb198207cc51b8a3d147628fc33d80ed00ea471c8cc8cb4a38f11b4233911ba236443a8e1d1c102ea470c8918587034201043568114a387439465a91c123861ad466091c582260fac60651c3a37646fc8e081750e261c7435b857d0342010408a51c1a3760e7c038832d19620c6418d8a36a37f330c1cf804b034215f466091bd00e20cb434a8cb0a37b1c4c38e81110d6d46d68d38caf073e46d28ddd1a7195e0e7c8dd8c87236b0b041678cb1236a330a8ddd1a7195e46dc66182d1058a317c8dcc111196146de8d38caf073e448c62f82c3196246d6356832ca3670a3465651ad8082161c0d051a7873a0e7c15b82b51206153c31f800f18be068466182e5190d468e1cf83a12343017c0e550a78876429a8cfc3970d7a1ffa140c18b03120a028cbc647233d45fe759900105ca3c428bcc037032145de3a1843d0a7508d68378285046a07042b35173825e1b4426c516b8242047c8aec07500de009a8acc1190d7a0ce28abc67b01da0bda8a9c4fd028d453e28282f8a27b3edc1ef8faea26f07c4780512d89fa0be287dd0fb0db90be61b482f89b6736cc8968f1303da3e4a896c1fb03ea3bda6d9cddd1bfe07bc6d947078fea1fdc41388130d361c1c30d50ab810a062c8555107a2ae14ba87bc5a7151d42f607f84a6a16f19dc34b40c78196031c0bb49ff89f213ec27189fe9fc3002c00a80a49f3f0e7474dc12302ed142e285853a9cbb1c3436586cf20ae159a72bc613084d20a61278c8a8f533be472b824f1ebd0cee0768828823b08841ad86bf023a456419d87a90f652d4e0428b518baa08fa5a7c38521ed2d260be91589683048c87f480d8ffe20322e2c5c50a96171a59cc0e101ce009a598c57f0cd12c963098284963317741204ae384c644e255ac17b0862465a521c6bb0db5271607b83049207030415a490185ea1e94385483b877a0eec26b48298cf60bd23e4c12902ed17e6388842489ff1dbc0a342f982321af441d814684670adc15a80c9216d01c602e842b16322d4459884ff169e01c42fc8b53217a3f844e240719cba08cc0388a4284672c645a88b3104660a4c1468ab515c61824131906e80e32c645a884ff169e1d0c02e842b0a762ce411982f91662441c5718289156a178c2f48e5d013602bc03891250c0e1094213862f07fe165c28384cd07b22d0425283c11a4205da2fccb3106ea17e44e244ffa25a0172119c05d085608cc3e484ff22e51f2658c8b50846708cc02e842b16721f242fc8b53217a10b45a745f9966201741b98ab5014617e23e4c2f9046601742158903120233940568099013e05443e446fb873a4682119c05d08560be44e28b310df620a45a7853b0e7a2d4c1ba823290531bec59889c500ba) (q (ReplayFast.packedGroup 6 0xf8c6878d3a9a5b1aa42de4c1d873e0e8487c8207041232ec696839f074216640e990f903aa08241018c1d192615cc60b802d05b6065c3bf875700a201b2612c07d00fe33348e18d36983b0e7c1d090f903aa08241019069236630742358c2507be354a60ecd4d1839471616d81969a9b00bc2b8864d0e321c4c1ef83e9192e354c6a782db032e1dfc3e083c30822101462391c51a9930762b8864d0e321c4c6058c1b184a0b6c01d81970efe1f041e183db0822101460f8c01183a47162e985770c5617cc2f7826b0df146ce1cf83a10b32074c00b800b21f208240558157090a03a28adc6910b79432e3ab806c9aaf09b42ea82429a5b0e7c1d090f9040e08248348d11182a0f7c68a4d258af2343e3548b4b8c5616f202ac1f11696015267fc47721f9336e2e690cb21d133462aa85f6999309a40554cc1873a0e7c1d0823d198208ea613c25d090d2d2e5a58b69970a02aa5a5c20123451eb65c28c4280ab41d402a87ad0ade15b464947ad9a8a15d46514055a0ea01540f8447f8aaa17ba1d8c57f0cce15742f7437f862e2da202ad06900aa3324649405580aa41a4389871d06fe0ec46ab8d331ab61eb423f86b68f5b41a403886951a2a11fe8f583eb18350ec68f183b107ba360468487ad03aa468c23f47ad8076065c3bf876507be309c0878c7f08e2163605a80d888ff0f7c61343b18e261c746a28d4907ca305c8f58d110d6e1a54038437f80aa41a41cf83a1076200dc23f8d331a8a0f942c68c172346017c8f581d519ce074c68881970aaa155c3be87790f5a1d245a586d30de61bc4690837f1a812d2e2bf8cd088ff0ec402a906908fe355c1f580370afe41a41cf83a1183647148d1805f23d6075467581d31a2a065c2aa85570efa1de43d68749169633462f786690c2a1a442d74b4b8da61bcc3788d2506fe354a23fc64d23ae02d401b857f073e0e841ee83df184e468c02f91eb03aa33c40e98d1b032e155c3bf877d0eca1f043d6847f0da61bcc3788d2d1af20dfe09f83a304a60dfa23fc71902e619bc22e848308ee0f0c06d8d7909b214142778b4a8763015423f83b107be41a41f58d568763193423f91d70afe41a41ce8cdb19fe31c460d91eb076233ac68a86f30de234946a9825307462c6c5558b29066210446688263188d336e2bf839d18fe309c8f583b119e2346c37986f11a5a35e412983a316362aac59483310822336c1318c5499ff0f7423fd1e320d20e746998d4519f631b423f86d30de61bc46908d4107ca305c8d191eb03aa339c68882530746064c58d8aab0efa0cc43d68ccd06fe098c0a08c4288ff35148348d330afe0ec41f28c1687630e7c1d0805f03a6155c245866e82b315743344055a0d20e748f181591a66324c67d91e7076205fc16382cd0582352469091b318da34442bf86f323d647bc1c6838b182e11fc0aa824504c200b402a8d3d1886456c6664159a0d20564664cca307ba325a248c63d018611fc87e4159873a00ec67f91d7058e0b3416091b323d247b4687838b048a098413581950efe1d7c1ce838b048a0e3409991f102b2044468c8cc9187e104424851f1985e318403e8092a3df0e7c1d0866f0cd6155c19581cca3db1bcc687cd0f022231a28f5c205234547a664181111a3d46ce1cf83a103aa07348d1854b0aae46cc6c081f5185546ce1ce91e91a5a31fc37991b30cdd47a60f781f51821475e8f1906923d2475a67fd1e320d20b3c67f91e987ba34228dbc39f236d479e64991e5859e33ea8f1c39d073e0e8415b82b50aae005c0e951d7873a0e7c8eb51e1873a0e7c6a48cb919f5475e67f8cb91ab547460428242a39701f404a51a7806e469a8e2d069073e0e842c5858d03a6017c60d51c3873a0e848ddc5df011a090a83ac58120e945863a38777032d1e8e8b087a2a0eb07c4834871f073e0e8483283c50016003483a81d30aaa0ffc21451b9867243a28d3c0b5059a472a8adc07d017644540ca51218fba1dfa88ac74d0efd11f638c817308fa123426c50758e3205cc23a848109b141a61cf83a11987168c03381d29983155400a81d2997b174c85c448f8af6123a65ac4c9217132c624e8caf80c20f622c2c585078932b609986d3071d321e29a851a98bf0e741cf8c37819a192415e4c0d8af642ea5bbc04d20d1124e1ce83a123a1121e1ce83a122b50bb606c91150cad07c61ce839f03e20bb46438487195a2ddc65e8c37005600d40188c0d196a317c1058903196232bc1628493198532f61768b85190d32ce0aa838896ef2ddc243802905da321c0f88583170a418c61b8267005632cc60683a3041632c25bbc39d073e2c6c5bb8cbd120632ba65ec48700520bb4643858320c6097413391ba890f121c5bb4cbb82ea04525bbc2ed190e0e745bb8cbb04ce0e2a65dcb7705da321c5c28c3718be0e740b98cb302ba04ec8ea839d073e32ea5bbcc5f05da321c1ce839f195632cc5bb8cbb85c60b246618caf197318fc15b4b7785da321c5c28c3718be32ac659813b02e605745bb89bc99572e141ce817304ce1bdc8eb4b7785da321c5c28c5f073a05cc1d08cb316ee05744d589bb06b6267c2f58cad0522270a5c2c58304d243725bbc2ed190e0e7409d835d06e230dc1348aa893a30d74593448785da321c0259075090e330c1cf839d120632bc1768c8703e22744655826704d2) (ReplayFast.packedGroup 6 0x18f42368d070de22e1e2bf866e905b20b4574846708e211b46a78cdf19aa335c58ec57f23b12c3e356866a960b1ad42de4ae99a9e3182416c2c706620e741e08b1c857f1eec41640c389da323461980c3057e317464882c900aa0e741d08d4f19120cc457442bf89da324c15f8111191d2ba66008ad6818713b46468c93057e323c619839d018631741c7c155058709ac1c440c39866030c05a838f103e1d8c653863505a22ba41614763873a2b3a1c7cc33073a1d941c78acf194d0e3e1ce87ed15d204cc1c442c38ae200e41ce86590da60e3c099815b01b6327c3b187bf0786102c20285f5193632643158ca307ba0b0a574c26b18652b963b380d88587106464b40c38586327422e839d15ca327c0ad838d0dea329c2388c5d0186411a161c4670222317215fcc33073a0b0c57482bf160a32742338c5d02aa0e32582c2bf15d20e74572838d02b6327a15fc2bf19192ba66468ae9057f324415f805505d20e7c58883a319152ba66468ae9193a0154174839d073e0e845728c9f0dea056c6538389058a097c56a8c0119112b962368c5d008a2b92574c46508be329c37a8c9e93730e741cf8b0f16220d744dc4ae582aa4182567c6f316090b0e64682c318663174567805505d20e741cf83a1057e0b146488ca702aa0e341c4825f1912322c1388ae915d60c7c3318aec959f317402a82e918662b3c08783e918152b3e64d830f00aa06941cf80a91916084c0ef8a3485870b0c61947ad836e151415442c399163234161805505d20e7c1d08d4f191209c456a44ed89da1eb46198c5f073a0e7c1d082b512060adc00e855d0c7e090c6448ae5159e2c16135838a959f32746498c5d08ce0e741d0826b0712056c82d8c9f092a32f464c84c1170e2c141108ace95cb0e742ae83a1048632246538c9d19263174233805519220b8c5728c0184e2322a572c39d07422b7456b8ad9092a0d7c1ae8ae50a3226aa3d6d1f709da30743d691eb170a308461f91bf0416083460083eb18a9309e3c181b898430e74610826719560e2a610cc2f05ba309c61c80550742310461d827107462b6260ecca7170a3162276c29f09da15d42b991e09837075c61d4aa382660372276d1ed007647ac62f8055073a345418781d9183a31dc61791f71906306c2328633032e1dfc3be8c630f82202c1e186590da63084276826b071d13b602a871902e60e84051815b0926136463d8c6109da09c41238aa298430c3c0ba8c690746472451b4c1d80aa34540ec91ed007641a462f839d073e0b640cb877f0efa1d943ab880b23de345c60e8c2108ce475a610c0550076076416c81970efe1d5c8f7877b0f261f041e1805503b235ac02a855d0c7e47448d98cf319be10bc13882470539307662f84711ab630746104d5b88e2317c6b586310cae1a446ad8c1d1ae135ae1ce839f056d356e0548471073a1c7c389839f00f203642e280b320ae0af42ab85c29a2f015401d81d905b2065c3bf876518be313405b846701b134568f691eb20d247d401d8c5f00aa47ec8fe8d151a2e0b940cb877f0eae47c48f78c209a2f47dc6c08c2b07be0fa46ad91f91ad5345601d818f00aa069468d8d17182a47c468f83df0af23454354859723cd47f68fd803b18be0e741cf81131a2e47c465c8d1ea3e30b948f88196a3f731fc63391fb0226301a8fdc06b015e0f7c63891f98d6a165c5a550cb832a432c3bf4b4b8aee2d2a8fbc39d073e32e28fac05503b6075c608811319c547b68f58c4323da31b28f9c1d719cd47c623480b721c147be029806ca3db339c14f8c5f1a7a47b41228831053e47828f6c493199a091c41891e0a3d70e741cf8902845306c41148548a3d3065c0eb81d919c547461ce83a123a1479e10985c2a0d30e741cf890320d1478e2328656a0eb1a5432b5069a0d2317c1ce839f20ea31dc8f1846523cd478e8f183eb180d478e1ce839f23c6479e65c8c82a3c7317c63b863321f2044c60d50f9807601540ee87fb0efa202c32b86950226319a83ad069007601540ee8c5f073a0e7c87c87fb0efe1df43b2880b20ea11c41f58c1d1842044c06c8d1701661a5415e86310cad41d61ce839f20ea32e462c5075a0ea478c1ce839f07420214121855d056d478e1f58c0f07ce02a46695075807601540ee87fb18be0e741cf907523af32e46ba507580aa163c1ce839f016e119c83a82b6a36730ac0548d6aa0eb18c431f9074a1f341a401d80550b1e317c1ce839f07420b9415a82b701660074318855d0c7e090c62c8cdf1aea119c83a82a719e541d61d7805503021ddc3ea85490892173425f8cbd1ac941a614f839d073e41a448191e105ca31b2834cc5f1a7a0ed462180550b1e077414f8181073a0e7c1d082b512060adc8f080b3003a31b4318855d006e11a412187fb199a1ddc3ea85490892173425f8cbd1a6d355e6668d5384e2339a6a7c39d074217548e84d4d89820fda08ecc43049e3332017c289023900ae6a6802f0056310a6a6cc17006a3002692cc11048e303a60ec0b701b1306e16d82e518cd07c61ce83a11aad01560f8907500aa307460d8d4c9a1f00ec0178c0a99d718ac85a4c1f99d60f7c6084c1b8b3241a460d83df07d2356c6928d4e98370e7c1d0859921f208248348c1b185615e41ed8d0f183d353660e839f0742166487c820920d234cc60b8d490af2)))) (q (q (ReplayFast.packedGroup 6 0x11dc68242258aea00ec8f48054836313bc57f41ab80aa30f46178c3f016a0b3417481d9032e1ddc3ca82a90c6e11dc626405d818603542ba803b00f61174276805d187a30bc05a82cd030231640d890870459060631a82cd016a15d401d8181048a198a0c0c0551836060202ec0c301aa15d401d807b08ba13b402a826b03520b043a882270356341c02e8d090226304c0ed81970efe1f041e1840b080a340c6758d00835709ac0d481ab0aea00ec02a83a1044a337c679824704e22a623b1c3a9057e1a5a112c0b504d606ac02a8635030208940ed8199022634923a8c2c104d606ac2ba803b18ca3184641863518be31fc3a88c9b03311d463bf877d0f82202c1e1865918421b4c2fa8c730c56100463a4663993206622a2c4731a0d0b065aa8c6505ca3432116c39d073e06640cb824503aa0e2c331832c8363117406c40d580f6117406184ed19f6310c63680d5016a0b3402a826b0352352431a91f3030106a61ce87e681ab33ec02a8c6d01aa02d416680371a4206a4600853f0a82353c666824d066245e415581a70f321e3411641a999f631b405a82cd006e117487040d580aa47cc05a82cd006e0b0c6a480d51a4206a462e8190835302d422e87770efe1e543b282a901b618dc09f8d3d08f6350206ac037059a02d402a81b1054901ee06184ed00aa01ec06a8cfb188631b40d58037059a02d466681a90582354c15242c38ae618d40cb82a90f2a1dda160d1f300a90a961528777032e150429e82a90f0a06da152c7830f2a1eb20d4c0c30352310c2768cfb00aa0ba468882a51a921ab48ee42a588de3504113c15b058506c60d58d568353310c0d484ed19f60b341d08adc835306ac6668d5300a9060601b8573044a065a06ac07b018613b402a803b0aea035461e8c2f059a02d40c08c39035230fc17481d9032e1ddc3c1879505521514318863703763134028805b188e0e741d0849d07b243f42aa801d048506a60d4846d08e2314462c86f5161d06a62768c3d030230e405a82cd0aea00ec1d78055073a0e7c1d08b13163e2b7415281a7032e1ddc3c081b0830302d416681810351088e3a887b0835301541ce839f07422c4c58f8c8d15b9060605a82cd0aea00ec233846d08e231346288c590c7a060461f81858d5a43620c0c05505d207640cb87770f061e5400182a9030a151c2a281b70376089c02d8c47093a114c25f84c907f2312a06ac1a901aa319423684711a0e2c7468640d58352088c06a818108da11ac22f8c7f19061d8c63b41818352088c06a82c108ce11c40c08d7d1af235b43b1c5790c7a1aa4336418188e2119c05a82cd044615d401d83af00aa060438f815b0ec6065c3bb8b1d1aea2bac0898c2b00a61d1c0408d65099232d428d855d0a6a114c577c49d084d2bae02a839f0742347c1748ad504e233ca3b1c05503ae2c7467942c180aa31ec58e8b5519060b040eb8c628583119463b8575007601540cb87630eee150c2c58591000631c424e83d9002e115425f84c918e602041fc40d580aa07742c780d5058231ec3b18b1d19051d8e2ba803b075e01540c08635059e11940cb8c770eee15242e485cd196a31ca160c0550b1e07742ba803b08d6117c6418c770c7a1d8c63382e90582065c3bb878315d206da3b1c6ad21b5035602a81dd0aea00ec16680b5032e1dfc3b282c302660352161c39d058508a60bc9142844706ac630846d08e2335c58e8cde835306ac0d48c610356331c166826b044508961ce877f0efa1d9440580db195a1962111c3a116562b745568289198906ae12f8492835306a402a876318ca343417283a119c209c456e405d98ca343417287130e3a16941f583e71826044c67a86b70d2a01720d4c76316c22d540d4876316aa15d401d83af0452091c67941a9816a15d401d83af00aa06041ce83a10c6a32644118197048a2bac0d481ab034e2bbc1118225215d326605a90e096c32d542ba803b075e2d8464c8c9b848e318a64ccaeb00aa0e741d08ac115420a8c646c227035d30862e98577216a17dc31586f7184231d262fc57507d643e46034b55859e0b3464141af8aea00ec1d78181034e06bc8b04aeb873a0e7c1d08b5515d6088455e4b61848a08a257fc0bb15fd08a60cc82290eed2c761ce815b0dea0e3257fc637089101ee06184ed00f63484620803b0aea33dc63482cd105a1ddc1d78d4f199608a4233846d08e2349c6948b1d1a6108a602a8181073a0e7c1d08b13163e2b741528228905b01540cb81d719c901ee06184ed02e620b46218c3d185e057401d8575058e30cc0cc87770efe1e043b2807a83e30cc461c80b5075e0e7c1d0813f06d20d7462886f116c22bfc15281b180aa06041ce83a1036101ee05a83af1372317c646807b0662325c61c407b875e01540c0839d07422b5c0d7874700f607c264bc05503020e741d082a506ba2b640d8c1b1035e1dd43a385c900f6090a646c0b501a9317e1ce8aa915560d744cf4c33848a09342438c38905b030c276882d18653176122824d09263332619c4ed19f60b1c02a839d0742353c66683311aa62b5a610c40b18f530762e985f6980301540cb819903ae0914126849319892ba61388c62905b0e744168c0118ca0b1c58f833115d130062ba803b073a0b7c58f8b2b06b60d740cc877f0eca0372416c82d18ca11c468684671a0a) (q (ReplayFast.packedGroup 6 0xa4007800d00160ed421f85f70bde0ebc0dd86151b2636542ab86430c8e42446d382a703de1de43a483f70a9216bc2e685cb0d2636840d983ff090236448b982fb04650fde2a1858f045e364413782fb03a50f46006804d008602dc05d8d97045615cc319845d005206643be880b0cb20f4436a823087a311743198573005200340268043016e02ec6cb822b03321df440586590da6195c3bf875f000e16041e88d990d2a369c2408da50bde18ac6d1840f01290f46006800f009a010c2c08633016e02ec6cb87890ae600a411581990efa202c6cd83d108ba196436980070376010c0268d9b08ba18cc2b9802903321df440586590da61604006843f0c8e0ebc6c984c31b420ffc240917309b204941c643d188ba15cc1a0c6590da617da115c24504b2093c6cd85131b2506ee12283af05760ae46c98d95065e0bec11582711b2106ce0dc81bb0bfe19e44804139801245bc021804f009a00a400785c90ba604e405d80b71b2e363c6d081b30eee000c2a28231890236920d9c5730aba06cc17082db05760ae46cd8d99067a0bec6c98d91049e06540d6c1d71b2904e68b780090ba615742e4863308ba010c027804d0052003c00583b50272363c6d0817f0ae601fc1a087770366025c17082db05760ae46cd8d99065e0cf417d8d931b22093c118819519b61e3c0d6874c868315542e483b50faa15243a38447092e0f4430041b38332093c2ea8d92827300248b78547027215cc027804307ee1724319845d076a1f7c3ba8447079e002c2aa849707b20b942e9845d008600a470d81b30681151e014813908ba0b945724139809e010c2e985c90c6636ec2a087d90f9604e42a2c07f081235322a0c45d0086013c22484c102710fde0bf81830baa36b21a0c4811c3d08b62408dd6827312046de4097812e0b3c1688d8e812f365c1728db08013010c04b8e27009e37040268da9016e45bc22e85810052003c006843f0ba60ffc25f80090f121f542248aff0a8e15043188df1044a383c2a286631bb608c419782ba801345bc0068043012e389c2e983ff097e013c6e0817f009a36a405b8c2b08ba16040148011001e002c1db83b5087e1ddc1fb82cd05be0b646f88e0f1c02198c8478545045a04e46ed8e310a7e150403e84490fbe1e4400482310b8e0cbc2b382b50c8642441a083270b790fde3b0845d0ea2036a04bc043009a36a48b7845d0052025c33a81b380fe02dc09e84090982036c3b080030faa0fdc2a38448812f010c03f804f1b8205fc0268da9016e30ac2c08029001e003400583b5059a0b7c16c8df11c1e380433180970812100c7178e2b0dee11ec6ed85cd0d6238c42b7822d0eee1e24118832f05760ad431882fb03663732358c62b0bde15542e885cf0d622d2a04bc00d0086013c6e0804d1b520b346f882df1c1e198c03f916f0b0200a4007800b012e04e429f87710eb2000c1fb84c10ce91dc6014804322de01346d4804f1b8200341668df105be383c331807f0ee1025e03f87770efe1e243af8097026604f471786f708f6376c2e68231065e0e3209cc2d91c020b7c70782cd1be230ac11681951c6207541a086250c52465c6f6813903ae37323b8c0970ea304f433ac4811c5d171e2cc85971b9a016c71143418b82171c2ab859305760d043584663848a093c6ed85d50a25089612c8224836717343c487470a9206cc417460187b2367a2c6c6330b9217346c9826104820cbc19e8d97059e02ec1558aff0fba1e6a261c5cd0c6615cc0bf8c0518120ed40cc87770efa1e242a48601101608bc26084c30cae163432c460180060fe22c6c6010e4a19d486a88028a8b1754130847b22e60902289c33d048111ee37b83ae88ef1b1426a43af8baa09842fb42c18baa17ca11bc6890acd08b62b78199032a0b3416c81d503ba37c47008dcd05f604e42ab81d0844b0b7c09d9089033107c62ef83fe83631cfc39041af821605da0d5c12509b9060617d81d082730b6415c82fb1c0104de34690bc81bb00ec0cc40d5846e04ac1a640a783720a743c9878680f70074052405d818613b403d845d01aa00ec2ba805d014e037461e8c2f188230cc16680b503321ddc3bf87810f2a1d9406d813f03e23144155847b0c6e313206ec0dd026e0b1c1668c68826f03742ba803b08ba04dc634882d016a1ddc3bf87d50eca1f0406d83c308ba11dc2418d27036234a209bc0dd0aea00ec22e8c010efe1d942c68055073a0e8411240dd8aea00ec6328cf705be30043bf8765045a04fc33140a78aea00ec22e82c10356029c67b8c010efe1d9467b8c6508ba036406e8c65016e341409f8544814f15d401d83af08ba01541ce8393074206046418d3117fe02d460087770efe1e043b287c101b60f0c099813f027204dc4dc8d7d05e21d4458d8ad706ea06bc59380a70a261dc459087fd085a1cdc1cc4751826626e41988c9719bd060602a839d0742060463482259a9e31841988ae915ad06062ba803b016a0604870882c830302d431a85750076060460041ab858215d401d8c3d185e31046198c59016a066431a81818eee1dfc3be87950eca202c15587ed06d2196202ec0d500f6117406184ed00ba06ac1128c3d185e060462c42258356117416082250efe1d9401d839d04d61d445518388835715d401d839d159e06aa331c4831a0d08b622e80db016e) (ReplayFast.packedGroup 6 0x30be1b68ae88d63014c3584c2b825e049c22c4c2781fe0c2a610cc270eed0bde3cf82f6867f032419f4a4382f20dd441a475d850e2bfc50d44ff8066472c3ae8194831f046c27f8a42812f063c04b8da9059a37c260dc61317b919c60938670982729bc18c8a52981307e40ef8ee4980f018c0e84c05980a37fc0f18dc4980b07ec0f08f4c98033cac74182d11e1128c601e87e0852b082c84f4287850e0a5c1458295144d0a1e1438a6f051228c25eec067039d2d866d581e31b7d2d5604b8dc096a7388c71883dd1c312c9e03284a507b10cfe19f82ba850f0a4c1438afa8e4b1c943298696837341ac0dc47e18106053c05247c389361f843e14b1da31a14ca115c3a904561ed2589c17b159d2c3e042827e95ff2bfc1488299140d2bfe507828f15392b960be83ed15c92bae0be8ae495d3443c85887ae95cb1cdc8b187ae95bb031c22d4acf875e14ca0dec1bd00112b0e33c869a956b36342994aa38e5a19e430d869b1023209c40849b98fee204c30d49018d6a171241fcf1b015236d2419c653063e3f92418ca1b0b4e2872417ca1f14120dbc507482d8096066a05ac0b50a251ac601686b0846b184411a48238e2e3972158c5630561207e2b590748b0f13842c342c3859e0b0a401c17b22a51fb639a91268fd7468c41f46638192198a0cbc037032d010e1ce80428f6f0e043db47e7830e3a3a3a7c0fb0e9d002607980088fbb0da48ac47cd88f246d23e0c1792335060e0c1882e8f7b05fc41147af8e6e1ef23a8c0410ea11eb61318b528f373df41388f588f331e643cd892906ba21aa3cdc35f06ea215a3ccc919128e0da442c479184a6091c7b8478f8f1e0a24146886e8f1f21fc14388a48f1b36cc0f581f91b7d1e1e26483fe8f0b183411d40bd817a03a23bac5930b2a1c8217ac67905e91dce109857d04351dc6042906e8ecb1ccc87d8ab48ea3083c861474f83860c2a0fec1f703fa44da3a6c7650e9a1d441f2874e8e9b1d943a68e1507c2385a3b2c7710ea21d943a747718e9a38423b2c75107da408a3a7c74f20511d461f487508ec31d8416782cd1d991d8675382e51fad1d663ac8fdb05ca3aa23acc2cf059a3b623a8c3eb07be40da3a7c3ed07c640923a6c74d1c520f7470e474d87ce0f6c7104747841e44ba36ed123219215f48db46b183b6432a349c05503b6075c6084675a20641240e8466382e6465c15d465783120ee42d186c08c8f148c2938bdc8c470d641ae89c08c03182c2b343958e6e0e522ffc08b099a0ffa2e5c0850481172681f87c922b9171e21e80ac8b1f460403c809f0132163682e81148b0f13143f5852c8a9305ec0a2454782f6051a2a2c1792339150639790b68a2718d4154419785b2065a261c1d5238e2c4a260c5ad0cad12fe88d8196892f021411f447b82aa411a224c1550721111e019856f04aa07bc0ca441b8b1e014c0f481b887ef175412043d182fa1cdc86783ac879f01341e343c98c7e0ed606082ba81bb15d406e422384460ea21d7cd8d0d350d062a68240867b18bc2f742ab8a963342119c5812249036605b82dd01b108c624083c4845b013c1e4422b904e1a6a112c58721b906ee89f862083670ef486241ad8b0645320c0c267027b160c7dc41398e521b7209ac6d1025e0d4a06dc72b22d9035e7d38e5a817306240c382148093019c31140438e76426a004c3250615001e0638cfe8007010c027804d005200348b7845d001218cc09c80031b1e02dc2408dbd027a01246dd83ff097e001c2244049809e010c0268d8f090236f409e80b70c6611740148541000f1f7c3b380d680070024319916f08ba00a40bf85730006001c172822501720a7c024824f10461ddc3bf877d0f121f543b2880b0892423432c8657026a04f439286bb0db620e441987af0f4e46e426340498012001c41880b90052000c004916f08ba001c17281390c6616040248043009a003412280db03021d94846822d04820cf42408ac2830315cc40f8340817300a400180090ae645bc22e800705ca04e43198581008600344188245049e02e406dc24505ca15cc319813d01b617dc3b286d3103e196205cc45d017208b4120832f05561e5440d8340817312046f74007800600242b981390c6645bc22e8043009e0134014800d000e025c05c82551b29001e00180090ae604e4319916f08ba010c0268029001a08ac0038d9905b602e605c8198800f00340268043027208ac00180090ae618cc8b7845d0052003c0058007032a02e63bb87d5089212fc1ff8da1098208c2003c1d50172060400340b98aae0ae417d8007835a3642001c0090ae604e48b7845d0b02010c0268029001e0034005843f017602dc6cb822b00061ddc0cc819505c20b6c6cd8d9901720ffc00381d522e60aec15a855705f636440ee8da70d6a170a05cc22b0ae6066416d8d9905c2366c0ca817f0c660ed46d080071b4a08cc26087cd0e9e16343a587730886162c24b83d9079e367a003c1d508f6364c6ca82a703ae369c6c885990301000e05b804d008600248b7813907a20b6c6cc82e11b36000c00680bb1b2e08ac60380b9000a001c22e8581001e10fc0d986f70dda36941198da107fe45cc15d8557232e06ec3038b051b4d08ce260858d0a8906ee20d841f1b460f846cf41b3809a010c6cc87830f1230146048c071b2e15cc0bf86330b02))) (q (q (ReplayFast.packedGroup 6 0x2d7e5af842f08662e42684c17b231d33fe2738bae99bf04641144cd782f2281266accd50229320e63b83e707c23f9a22ac0c708a931fe008801f014906ee60085a7037531d62d3862098b33b3c2328ec4989b1cd41d6461f8e6a187a623d0951d3930f61f083e71f492e965df83c117992e3e8b190ac96fb3db46e883e91ee12dce399909696bf2e4c2168ba6956b05f43d5c73722c913fe12784fe8b23023c13640a78b22029a34cc36f0d32337a3d2c72f156a15021cbc2b90ac6417219cc4b701d10bd61cb8679062a0a8438587a50f5605ae17a816b06711a662828c3c857f0afc34c4b478316061c1364b2386c60d944f24b1d85422e32392c8250e492c5e2e785ee96170c7c66f4adf9d5a3f241668f0e95b705f42994ad58bda159a551c73718b10ebe39783ae819b033422c406381e6018a502c679063208aa2a3c6250a8d28061ea806893fb05e41b6822a803301e400c49f98e2e1c6c63f40a780b6029a4ecc57f0bdd19c6095867093972c741f849c389ce2e3a30dc5a70e5a186a4dcc9c3165e2df41b189e0936b1cbc3988ba684571cc4115406380c634324d8c4fb09c627f23d1c57919591c0e05180aa81db0d641b6836f13b1025e3998cfe8033320c2a380ed190630bc8c0809b01461c4438f87170bf61c6c3d18b230e060c3c0888b8504d6173c3d68d09042e006c00c80172206019c0578177085610e425e8c75214a0d3c09884510ace15fc04b807115462b7c4dc89c315d51e8e19280f322f6045406090468e07045410d8d0d002e411a076cc8301da151e2bb8cac81db46046178269095a12dc64180a30e221c7c38b8d09043a085c00d8019002e03c40e18067061e04440d29103015e05dc215811701da01c42a3870306da2c2a381c9b50522280a2a3cbab17522e944f18b5f0e6605ec3d140ed8b9e30bc135808f0e2e1c442a3873101da2b7c4d8836d19ae337c26f87b50f661e84413881d0e062dcc2f686f90cbe159a4d8c9b1140103b639885fb02fa14cc3fa87a101da26e45a39157162d26e61488ad481db2bac0be85cf0bf628141b685ed0ace26e44e580ed13f1151e134826b0bf6311c55185470a9e15fc15c80968a8f173c04787170e2244942f7856715b6151a551cb2f15462c42623cba70b4e31322a3c72f0a561fd44138547188e0b841718e811b1e0f7c7414c478d3242dc6238ba28a8f1cbc29587f30d8634c42a385a713c1050e08b814293630a444d84d318e5e14ac3fa87f3104e1b0c5618547139134a60698ec496e72f7c8ab8b7290670dbc4194cd782f20db48688cde964703c40858cd696172bac5858d28938727544e1835d164527561b6835913a92816502829106da0dbc4db4a0586da0dbc5024d098e3e1c5c3888d089a1b1c7c38b87111a1934a65f38aeb1755349e2d38e2d20720f7c8184b0b85222c2a56fcb4d05222b7a684c21d042e0c946864cd79a12335a692c08302ed347e31380b09a2f16b45374d1589f629d2686d10303a534262c9859d043534160a480a49a07159422c47918f223c6c1248ef08a2b14548bb4cc786d601c2651c0eb06192b6e32f8ca295ab2b546638ada9a030c3c1834cff89f6050a227c50f089d1d661878212875f1d6433b83ae99ef14642984cf58de619ba675c5930b81337e0bc836d0751336e0c48187042530be3038ae8907b20f40bb4ae98fc2329a27ac4f515d1268618f8c2e8edf1dbc4cf835d15511dbe1b68359134103ee184830701f6073a281c5030edd335e0e9821a99ab03d425e4cd182320d8c86b4cc7885e2a8a65ac5cf0be117662ec8496995b164c2de4cab95560a4454c4ca78b9e17ca300c60f0c0103b60be80ec9947137c37c40ed8e6e0c6429980ed0fe9268e1bd89a2889f113c82c40ed904e03b432690b6993f06fc0344aa586222a9264ec18d077a19242b348bb917222ec2b348b3916222cc2b3449987823fc2076c67b01da1c5c38d87e30f42126264dcf2907be3c9a64cc5a70b5a286a37ec18b031209fa24cc499067610fc14f864a8d3b18f433646998d3a1bf434c4c978fc217ca3c6c78d03ee36ca646c0790439320e31380ae98b305f41b68c5896271cbc5894c7f89ba05c4253476f8db21dbc0a247038ca61c0a3f0c6070fc12ba61b78ae898f707bc0eb8dca98ef3ffc7fa83dd1fd531d638d841d03a6018c2534b0f961e3cb40eb8f5896ab44cc0574b0f83de078c770476183f607840f68ee48ddf144437747598e5e14ca07fc0ff0619025e3ac876107ca025a564c0ed09311836587860c8eb31d645648c751e65025e04b8b548e071b5c38186968c37186c408869c98eb0b441728f0a98e710cc4dc47e18fc2184c3ae4c7189fa0dd457447e180f2184c3f04c699e4e07b470b4c6782e20c32632c4db09aa04a487e44178782140420b4c6186d62baa62fc3711385316627d8c5898bb1cdc62cd1510f5d126e33b849a98031ccc2994aff8e6614aa564c7591d091d863b08c009547169c55147a38f46455a552c36d15d51f863f0875d8eba0a1c57f8ac9051a2a92628c3eb07ca3c8a3f0c54b0afe160c2bb821d042e1c7c38b8711064a46040e985f50016005403180a502ee1f840a886f89373169c4dc4c4d97522a8c5ae4c4b868e05da623c5a7174926e639989b90a6530fe0648176987b41dc3d94c338106021c0bb8b270845) (ReplayFast.packedGroup 6 0x144e174851288871494293863308851d9e2a585770fae0fa41f383db18523564657849d1ae6036629386330a4a119422187df0ece043c0898c811a3a00e406c47d78aee152c6a383e107da34d43eb8c1889830b9426087fa8faf32bc24e86379a7e148c0878113096612b42588c6f1a2611a434a8bce8af742e426681768ad3043c6374445810e009a107c20f0ad2352c1f38444841f083c2b48d4a841f083c5ff83e907ce0f6c206840b080230b46c18d5d18b635fc6b38597083e32bc2e98cbd0946132c39090910dd617ba2b4c581041e0f14892848118b6103c6bf44ab810e1092222c5771b05065e0f9819687eb01fc1fa420f8c6e32142558d4b00720fa41f383db185a360c6ae8597195e12746bb8467088a1d2c3df83c30ad215d4654820f0966170a255c637190a473c61683ed07c6360c6ae857b0b2e419400583d9093a35dc255844508ba4472255c57b0a461f5c3e984350c2a16f4255911c888b149429380b708893b6e0aa91448c6f18dc0878c2c8c6f0fb41f48d8316ee352a154c63705513b6600b81c305693b3e12e8b509d9b095c198827121dd1626027858920c53b1639983989d6b45342a5913298bb05f462e4e9d8cba19843004e8f873e1a0c3904e8b8bc646120f8c08d03e13a1607a85c9015d374e2db85b10acd36fe3f090569b7341240e94c9b9eee3de41f28dd298a336e46288c9a9b7336fc6db83dd1b712c661a28b189d0715542a685c29d03446c0cc46418c8a19043904e5d841a41fa72dc59903a138c631d86390e4138ae3638354971f15dc2de467f8e6a05f42198b8e8cfb19fc33e856695ab179456a4e29865221020dec6830379389e3a1862e9c3f10ec70f80ac9c471bdc0af4e21803e0ffa70fd1550876429c30384250e7618bc65e85971962416a60dc15f011e01721cbc397183607cc0f38eda9c3b1dd42de4e1980922c92140c281004e017c1424e098b4e290264fc1d703d63d32039c073193d31d63968c7496f303cc08a4b1fa01a40741f58e0895832de458f8aad06b22b0258fc36b06b62c7a5bccac716f22caa70ac5a70d353136626903496e32dc47d68fc708e23a7a55ec54b0aaa17c21cbcf93157a3bda077c18d01de03cc1cb4de99f5a0fac6f44a83950a169c5414e119f823ebc2338ea09c0f3eb47df84671d3d38062e885f083771cb421981ba9be3069c79e4ded8e6237ae0be8b8e9bcb16dc2d886c09a5b03cc18649018e7e18ba3aac2550eaa01b20bfc17f03b6014c88a8190840f081c480498993122664148898e8b27164c6964de3931e29cc1b48a58945f294c5174de1a0ba172263bcc7719063fc41ed8ff89b1f077c0fc8f58984f28cc1488a70805f05f401749b58e5a26d2227c6c9089d1bbe36286ee97bb1a346134b658b462f725a0c38516812d5e7c98f8b07ba3e32525ca4b16ca2d5c5ca4b65862e0c8c5b24b5786362d5a60dcf4303b23c022cec59d18352d763128d8e957b077479d4a2985320a445144aa1957a069c5504a5b9322296c1ae8a6492e325a44b8844112c12c3e5878b5c9bbb1cdc5384ddb8aee17ca6d0cb9307822e626ccc42f151d2c0e1468b029b270f6c1f39014839f017c0e74c7b89de13ec5e544d1811613440984c4da082119c76c4c47a0423d4c0ee8f20974f36846238fc296132c247d04b7196e23a8c2358e9896e311bc2368fb0960f0a3414c8b0696bb3bf47de81dd1e7d2c2677c81dd1e79293618c8a4c95ff2d7418b832316e11d4e399875315fd07d66c98c7b03ea076c7ae41cd8b3a0732529cba7051a0a6458447618ec23662517ca2f14d9288e5248a230522294a30fc61f189936066c08a6e83d337747c981e91e75375e5078a1d0632282a525ca7d14ca0c645254dcd94da265c1b88a189753187c8a04b5d97520c6c5ae4dcb94da294418c8a909b9305f40bd898e9b8f3e4c7c583eb1bb937161f583df20752f462d685ab17a1187e898861e9b872b1c4d2835d1581364e6e48dbd03ba38b263dcf2f03d23b8a5b0ce8b03b6364a3b0c76118f62d826e0ca2b14ce0a4454147558eaa06426ddc5711e6536c61478299119536ae7578eb908ca3ad255cc32306362ae26d4cf551419073e2ce81ce9b4b36942388467200936967f984691fd936666d28deb1b3236ba6d2cda521c63b6a6d2c1f503b63d0a6d1cdeb03e636ba6d0cfc308d211c47d5407b801e01ea6ccc1f503ba370a32cc6330cb136566ca8e0d1b6a07746e34d959b2a3c7c0f48ede9b2b076c0fa8f509b273a2c0f48f33205a3a1269ecd3d1f52364c6f04d3d9a7a364c1ed8de29a7b34f46f24d9387c60fa47d24d9182f646226c7c5930aee17025d3cba7051e2be26c0ca6106ba2662517ca8f052228ba43ac8751b02250414788cc9b030a6414688de90eb224443a8291110135e67b38fa1049a3c026bacd751bca3ef41f58fa89aeb35d41f383ed1bc135d66f583e91f5d35c66b88deb1bc60f746f04d71a27a0f941f58fa49ad71fbc25e4cdf86ba337a609cc13152935966b2842d0866254a6b2c94f085e25ca6adc885111621fc4238f5510f9355e1ae8a049aa7182c85c8422978b16b42d58bc49a9b35347068e0307ce381a6a6cd4d07da0fac8054d4da01e0fa480d40cd8c92033269ec3df1f6534c67c58f8d07be377261ecd31187a3ebc1ed8fb69a633ea47d983dd1f79)) (q (ReplayFast.packedGroup 6 0x1363b380298c0e2c5a001c0dd0962037406c8003041e148c0148d7b009a351c205846b009d013601480030ece141c06c8003005235ec3b3820f0a46103c0598d7308ea2ec4833846f009a3202059c52301b2000c0148d7b081e03741078461009f12b45d8402981ba1d9c01484ad078900a606e852300520364107804f0166148c2928bbb129e03741dd876708560662059c4ad176211942358d6e809f00a406e80d907761d9c107842b1a8602cc622804f0a4614945dd894f0333127422882c2816710ac10787670776036406e80290a4614945dd83fb03322fdc29185251776253c3b3820f016609141338261192a33a489c8ccf0ae600cc58091cb09fe1d6c14787d3086906665fb8d430a46253c22985251776348c36a8bc30d8a1be484880b30e222efc5c88199188a05044f58aef20b10666291826319d244e41488b008053037406c8767041e10ac289840b081e00a43e78bf70ba632f4027849d093e133c84885f304d64112027ccbd0ba62fdc1dd85231a7e118422187d5103606644ae80b304d609a4691804f1929066669f846108861f5440d8495170a32540278d2304d61f5a027c57308c21b54170865880530eec6228beb16ee41942e9916f186200340088029009e0ffc22e8475186a02cc627857305ca091422191210331144e06e80d907761d9c1078bfb0a262ddc8328c7d078a0034008804f08ba11d46508d6f0ba6110c1ff87df01661e0412287bc8a27036406e83bb0ece083c6a1840d18a6174c65e8569095a144a2b4c0d901ba2f3c1ed8d548a272fec2918465088625743ef80b30f0209ac13482631a56328466c803b1029132666c8cbf04e233ba06ec5250a46149c06e8bd307f625945da80d90776000c3b3842b046213242b385971af6102c2078d470a0f449462b44c98aae12be65780ae81bb10ac06c80dd095e10bc29d85270e8612dc5e444af8a4e12dc5d640dd81b2083c293842b01ba12bc5db87410a7512be2938157885612ec29d8743085e2f8206ec42b0ca214ec3a1873d177210bc5f140d981ba149429380d90462055c5d9842f214e2f52118c5270a462ed421790a717b5055e06c85070ece0f140ab82310c0e12ec6564481885e2f22118c42b084d055e00180f99ab20f6c6a340d981ba1494293852301b22ed42578bb281b303741dd80030a4e148c0ab84c9099613341fd84af083e03e42898d7301b206c62178bda81b3149c29189650ece036433e81b081b3000c10784bd0902351c06c82308a27165c260cb2702ed08c621580ae81f3000c3b3871307f208c465780f8895f133426580dd00061d9c2838537078a107c1fc8b27195e05dc07cc0f917ed0fe62cb859f17fa1c820abc0dd0a4a149c2178bd50ba6149c292852317a642e42e340dd80061d9c21585d301ba055c1fc83ff001a41946a38bf7095e0efc21344af8a4a148c38887170c0e387425784a1977610bc5f243f981ba174c1e1415781ba174c0ab83c381160ffa113c71b083e129a0abc157093a10ac113871f084d089e0ab84a102ed055e06e85d3041e1494113848521720f0c2328baf081a055a1e1cbf9077e0f6c6a843bf894a05da113c20f01ba174c29285232172089c63c8c4f08e210345dd84a9175d089e2b8846508861d2c3df8157081a00d41e1415797d605dc25283db1891037625880dc81f30fa45f440dd895a0ff410787670006174c1fc84cb09920374238846518f235cc5fc83bb0a4603e4627840d129e114c84885ef0dd61c8420f87ee81f3055c0228521228a17ac6b280f881bb083c3b380030ba60fe41df84c90776148c5d8895d081a089c2608c571ae6110c05987df048a09a41358781194a34bc17080dc844f148c1ce8beb1a9e13b45f78bf11712089c1988bf489830eec2e984cb0ece148c4ae84531762424423cc42f179903e61dd845301f2129c2cb841f20f216f2025cbf70006351c3b3820f002200a40258c950ae617bc05986f70dd609146918e1d0eea0b843488e811f99114e2ca86850acd0fe626684ad0ece0f1407a8bf702ed0fb624e847309921e1c2ae84528587180421342378ba6159a040c525010217341fc41978c0e434a059c5f30bee181c39d86c50e421a1411b40378aaa17ca001c767041e0f9c1f083ed000634d460c819708f2325401b8d3f0ad2130201bccb1093a155c2d18457220243f465b8cfd18de02cc0ee803705860ba460144798ad610ac67486190226344c34a81f908f2162c2d788050f2a15a469f8cb1093a155c2d18457220243f465b8cfd18de02cc16885128ad311a42b4458b80c2162c1ec8cb10c6d11e60898d130b4a11e469f863308861f5440d8bff103e31bc16b81811a4511e62938523196212742cd8bc71c4e2f220cbc3e707c21d9c1f680031a6a3064107856b08ba308c69f847308f232c46a18c6f0b16168c65b81131a261a5416e81e70c9e065c64a8ce90c3216bc404880b0cb61b4c36a82ab04ce348a327c2dd0d2a15ac3be877910161d245ff865b0b1615542b586d30c9e17bc30a85ae9847117431984430faa206c0878c6f17fe300e0898d1297ff0b7440f44c188861f5440d87df0f0218cc2b584c10ad1000e832912521760f14601800317fd1d9e2c0876697ff11d46114bcf893a35ba260c03709811fee0f991c48faf011476d43f58a4a0fd23b3c767041d) (ReplayFast.packedGroup 6 0x14142644197846e000a0b6c00302ae065c21582c3010200a4291823702da25720cbc63d09b205c40b982271c6105b60ab842b089a13640b88173044e1c84251842682af020401480030a4a149c291842b17a6259c4b28bc702ae2f7c32f86c50cca180421283fb0ace109c2cf83f90e420f9c23e8bf682af0204291852702ae2f6c2918527032d055e0ab80290102148c2938bc70a4a2f4c001842b02da27dc4b389650c0e15fc227812503321b4c33485b10c5d0666027856707f6136a0b6c6d302ae02042918527026605b40cc838d0a4e148c6958505176906662918527000602042928bd30da6181c09981990afe055c4b289670dfe42a41fd867d0cd1055e01480810a46149c5e3852517a614342878bdf13ee055c0b6c37b1689055e00180810052148c2938bc70a4a2f4c286850f02ae181c0cc89f7176a2f7c24684df12ca1934382816d02d21c0421586d910721db40a3840d0806429c8508d390b2e08da0ccc5270a4627dc5ef852517a618e47188b4521520dec1c68bf482af02042938523033102060018081090612c40148527175a1204258842b214e42842cb84ae810310ac29d4029885600a429d80810de2000a014c0290103020434883c4805300a404086910006055c37885250a46149c5e9857f176a06ac4fb85011a560a7c8b98b8d06c62d1214fc45d0d3906ae092905b092205820abc6f300050206014845d00061934382852502da05a438085270a4602045e9896712ca191c0ab89f7168a034c0d583570a062f7c3628e9d0cba198437a83f518ca12441fd8bed053d0fd63628e9d0cba198437a908118ca05cc1fd829fa1461c820d5c0810a4e00a4291815713ee2d1406986470a4a2f4c00181ab17ea31ac14f85250a46149c5e98b6d100e33e41508b8d076b04bc3688350853f4444079863f076a04bc0bb41ab86da2e820abc45d005202042918527000614945e98157046219bc31d85230a4e02040148647000611742928bd312ce25940ab829f046219bc31f911116da2d140d58bb507f6428c2178bdb0c0e38c48548b1d17e10a7e001863d170d055e092905b0a2212443798160810300a422e80030a4e10ac040858509762edc0ab83c1085e2fdc5f08607214238c42bc85090ccd03e62cb8cae810300a4292852717ae149401485270856000c35490a117aa10bc5d94029805212c4040842b05861174001852301f21274251829f084a253c2c283f50d520ff45fb8e31046d0ff61f38d7317fa117c39084cb1af50fd6291800308ba16145e0866b0a4642a45c181690d8a416c39089eb073e2fdc5c88b6307ce355a14fc45d010212c401480f9094a12741dc80030a4610ac38b871f0c0e107c0d58443086a0a7c3d1894f0b0a27ac2908b830dea17246a68363166d0a7e040871708ba12c401480f9093a107c215844303560ee40018523129e3a7429040f9800610ac21184270b0a0a7c35480f8805310ac161800301ea0fd40148423084e089c31e82368053000c04080290856127425183fd083e1bc422143fd8d8a000c39086f102e613621fac00308ba161404080290d8a12c42158d650c0e0f042138bf701b10cf62a985650ccd00a6258808108560b0c001802907f60fd435483fd0afe0cf21fec3fb0776000c3038d6510850fd6001845d0b0a0fd430383b087eb020401483fd077612c422e80030856109c24e83d50afe199c2b2863b1c6205cc5fc8bf709b2119c290915f17d900a62158425046200a21e2c45d01bb19ac00140818856020421284b10c0e149429184a081030eec040842b08ba000c2c280dd08b2127401184270c0215e407c40dd89620372161c60f07a6109a14fc0030c0e107c3d180f981f20f9c1f08d3481bb000c04085230a4a25b421580f5044e109c1e982368103020400180dd0c7a18fc2928523096203d41138e31073e01545f88bed16de0ba40888bf281bb000c31e854f08ba03d41138e3117f2119c1e28bf6810310ac83884250c0e1174001854f0b260204001863d0c7e153c318829f078a0372040c0030c7a18fc31883e707ea34e467e80810586100c62243f58a9e477a161c5250a4e34e469f8c450176112c3cb83f48103149429387ad046634e469f8ccf0176112c3cb8080853f14942938d631a1635cc05d844b0fb21f2c04083f519ba1eb462b4237877615fc11b42318afe000a107c129004d01367108566809742ec05840038856000c21285230096013429286070941012e001804d0096083c30383bd0ece0a7c1188d6508150a7e001804b041e183c2158cb1015d083e21584248097000c215842500061c5c0d5842b009a0b0c05984a30772110c21a804b085e181c38b84df080201343b3870502da05a42918d6513d62e0c300864b166e0a7c668836321161da2025c0030e2e1374094812d0c0e182c02682c3085602cc1ea83b90886100422e8767041e148c4b98027078a2e940258d3f08d231ba161c42b0585114624e84228887135438b8424886b04bc8c34401880201340018523095a103e21584250c0e2f342178bb0881711443004401809a10ac00182c3884a149c291860703332f6c0cbc42f176903766b184011a8d0136258800301ba065c284804d21a5065e29285271766149c292842f032e2f5206ec003085617e429d40d989461c82059c9f90841013e36486cd0acd))))) (q (q (q (ReplayFast.packedGroup 6 0x434c21180af0c1e12c46574295a3aa03b459189ce846f0e741c7423185423f22117c08f100508962808cd084470c74038421f8a9e17ba105c091045102de31980b705d9078600691cc8373021c869871f0c1e30ca0dbc2990cfd06d602a8c0b03c2322a0d4c2d11e05065e393911882af0d940ab41919b4a36aa0c1c2ab0b850606066813682ff24bc4968026817702ec15441698e36073c1854141851a065a08ed00f20160f8480440f78ac2154c2fb409d813a2994579828f172502765148b0314f502562ad85530b79024e0658d03235d01fe2b68dba80fb15542a685be80db15842a985ee80b7157c2a885ee80b315542a685bc80af41748d8405387b2434c2aa83fe80670e7c07b8c3f0d060c22015d1af02b90016016806c8003339c1ce83a1000200142438ccd0372092454e8a9b06b22a62002c00106ae339c0b983a1000a09741348ccd0372310c0158cfb23ee47ac6a48c6d02ba0b8c09d89aa8057310c1ab8055073a05cc1cf83a106623b34573878b05d241b4688802b0dba31b40ae813b135900ae02a820b041a305c20d8d44800b00046738c93000a06e41318c43005600cc17082c723c100ce649803300aa075c12281910efe1d7c02b810d182e014c3aa405787420e740dc91bb1a6e01fc1228c6d0276024a015c39d0742339c00281b90baa090c1318c431926091400083571a220e8c169802b18da027409d89bc8057339c02a8c9303ae00cc0008d1105a606443bf875f07460e741d081b9237634dc03f8093012a04cc0a084031a8234ec02b802b19f5015e38c839d02e60e7c61b84dd090a321a015c055073e0ba4588400599ce015464981d7048a00040d2839d074200ac66691bb0baa098c69b824318860ecc03f8057000a34441d191c1144d015e019805503ae09141ab839d074231b404e82df0276064402b89ac800b310c019801d19ce01540eb805b19f60b1c02c8191054a1ddc00287830369016e1ce839f05690166621839d07420b1c56b805500660b1c151817f021a305a02bc77b0f261dfc3af829b06ba024a015cc9306ae0e741d0821f04da023c2768cfb06620b1c56b400199ce01546908231199a06e40008c1700a6078402b824504d6099c621802b00fa324a02bcce71a4208c46668059048e015c649405999ce01540008c1703c2014c6908231037233340d48d4900ae324c016822f00fa017202bc39d02e606041c58389170a388a000cce71a4208c40dc8ccd00aa0e8400080570ea2324c0eb824700f2281a02bc2310372333402a871f048a09ac1338c4319260474612803303ae34dc0b4818300b61e2c3c48d3320da1ddc2cb8195084a14f42b98b4b036e35248f086ab05d23442000cce71a4208c40dc8ccd00aa06945fb83931a8a078c0008225048a09ac1338c43192608546128033088e0c3c0b487770efe1dec02c80570f121d7c3c990ef05360a74049861702f20464111422599ce348411881b9044a45a46738d21046206e41d08ccd0496324c0d48d49045e31b41728a98845f0e741cf83a11532240c8f24225873a310c1128cb300b908962768cfb1886351402a8713073e1c741d08295044a344435b8d4905d21a54576400199ce01546a281e31a4208c40dc8ccd07420004621910b04d6324c1238a068003339c02a8d4503c6348411881b9199a0e841178d370496060c503878b0f12099c836877719260004153423184c2121a117c08f19ce01546a281e31a420e848e18ccd0372092c5038267192600cc117807c823b470c0478c93023a00cc612805519ce05a4117c05b1a6610640564169999a01540dc81d702d1089e056808f2216083e087805c837301541388ccc83631aa48a5414d807e02f40a68100835703cc1cf8721061a0d2433141998e5e16b418d81a715862b3c412816705ed065e18b81a71e75061631580ac82db15cc25f865882d710c4762407d80fa05a60b4853f0a7a06e41174169832a05a43bb85430f1208ba0b4cc210329055e18a82a10cf21af4392879f0f4e05aa096c0a302c50376301862e816705ec8834081825a083a014c03d0889000e00180290d4e02042bf86e70cd1020601480b30e7a1d04001864d0c7e020406e84a90cd5037638787090a4a05a4380852717b22e7c5eb80dd0ec6149c2928b9f061e0c648bd8b6a81bb1494293835706ea0d7c4fa9053171502ce29180810a4a10ac01487110a4e2f4c213855d0e2610941ff808b077d0206014870d000618f4040917320b202cc35386e701b902ce25b80030cbe149c29184ad17be2ed44fb8b450a0a0dec1c68d2a8103000c241802900061ba42938523010202cc5da81b10e7e19aa059c5370051020601487110856109c21284cd0e260efa014c0030a4600a4040816d0166120c20740b3800605b404080290a4a148c0cb800302da120c00180b302da020401485231762055c303847882af18e431f85231c6242a41cf805523862fbc5f88b8916ce0cc41748bf5030a2fca059c16d02ae020401480030a4610ac0cc80b3090625741188601084a0fec161856681670ef41dd83b9016506660b680810052000c2928523032f120c5e5416d810205b429280290a462f2c256815682db055c215816d08a2110a0b6c3fb02ae0204001852308560b0c0b6863b0d8a065c0c581890aa6253c6b2897b227623642fb90f110c2) (q (ReplayFast.packedGroup 6 0x138c21590a712821ccc29587f10fd21c6c1de8933098a1fbc49a40ef8042004c5a080ef1f3d11f61dc83bb084511de1dc83bb0872108a1f6c3b907760fb202dc05b07de2502228c8a705161d4a02dc6150da6016a227c3ef00b50be626f82f8884324cc66888f0883f0b0c15a441187760ef423b440d87720ef433c8677121204dc49a44098c26101e1dc83bb0851100681e84671da90fc680383eb1bf90fbe1dc83bb0c0e10a21a4c34910e10fb63038420879b049441d43c78aa2157c2f9434990f20dac44042f7886246aa02bc05714f10b2e507822d943a0c7c50440ed86ea0a52029c29501da274200fc01f164a012482a8053003e44e40c48061077208b2164c29b05c20ad214dc29b1d0e0b2c73d429b85920b8c786422d874201d43ed8113011211448bd41b98dd61b8c39041678afe106a090c31f15d503d61c0911680af26446388a7e80a7167c3468cae803f0bdc5b2805701ea048400f805302ce0d2457d8af908722bcc21783ee82cf2d940b3812105ee0fb20b3c01f0e5e14a4029812101ea015c17b8b6500d60f341dc834915f6232c5af849f07e2059c20089af0f8e2bdc878916b0fee1064579822d0fb614ac6b084050001014e00f812101ea015c17b8b6500d60f341dc828f00520d2449f805314a626d42008b5f089e0fc40b3817b0f8e2e8c4f087f7014643c48b5852b0832027411687db09be3154208800080a724fc03a8061077210e489a81b9053612c425b841f078e3684029800108fd0fb684f8400833319e40cc401f824203d402b801f07d904862038419087202a421580f500ae0bdc00f806b079a11f453784910692027451789b509360fc40b38dc90f8e103409087f70fb614ac6b0840918a9127e0bd849b8e66169c4e5447d880e10e4054842b01ea015c00f806100d60f341dc849108f20d2451789b513960fc46e487c722d6457c0af87f709be14aa0b3c6770692272c1f881670f85101e07a8057080e29bc217809c880f02b407a805705ee007c5b28a2709220d243d6879a87df3d640ef81131ffd0fb65d5828f15f903d621d860700ae0bdc5b283b90c5e1c4c3a183bf015a021c65e910b08fe24ec496887f085a2c3a02bc2f700ae03d41ccc607087a389a07ac39905320a3446e8057077203d21cccb650052015c03a8061077211e421c91350372023c8c1905d021e0a6c25884b72032107c02985c901021c4c276853b07da033a07ad135221608cc03a843903724174047810f053601742e48cbc80af03d402b809d05ee0e6202bc0f505ee015c1ccc607087618ba02bc01f00d60f34517842d02fa1cdc1cc847d092214cc3fa87e300ae0e7c51184ad0cf245f42064057879a01ac00f842d08fa12440be87371396169c29987f10fea1f141f787f30d861fa43f1807500c20ee402b84070fb605dc20680eb0935101e23c8117010246bc09589b1151a101c4c4405788f201d402b802720ba11fc4c4817713622a3408b8127080f29842a286bf080e131a248cc27152911f639b817d05320a34586844f8b5a272a07ac2f7003e2d9403583cd0e461c44389844f005228bc07a80a901360274216839908fa061c587847888fb02a421283b908fe42e42aa84ad195d0e66517842d02fa11f207ac44f003e1d145b2802900ea018407a839907b111f623e853287331c4c894909d0dda06b413640f58e2602b43ed80f500ea113c5b2801f00521d1404e842b145e05f4391806100d60f341dc86ed168e12b42e491af091a0e6423ec7f50f8a0fc423e840b1505123627184fb09e627ba241c43b0159113e5b2801f05ee113c240c62d0159113e39d871300ea0ee422780a3013203dc02b444f8e760efc885871300ea0ee40438cbd228a09ac23f855b195e063407f832d07f6113a23fc0751bc1113e2b2889310ee225c598883285ef007c1dc85c50b2e3a0c3038caf0b860efc21d855320ae1c4c0568e852171007e17b801f0e72018423f84b3089e0f6200fc01f0906044c8d686b6803f120423f801f08562d9403583cd0552288c259840d0cf602748be87e50f8e11f425c8dc08907167c3408cae89032d94200c11307f70fec604840088ff10ec00f44118822101c6af447d87820fba00fc01f0e7e181c17b862e803f007c17bc597096632ba00fc06107721d7425984bb097204241ec80ad145e152c2aa855b0b36007c8929183084a02741ff842d0f9201540008d6923a2334c1e081e305ed11d623a8a3688f3223c439829110fd11d652082911441114e2e785d10e4100a6226875c803f007400f802888a30324013444f8a9611fa226cc2f0509112e1488a32888f46a41fb441b8c22106c2b3444585fe312a221c5cf0837175483741598a9a0562014c061077200a4212440f86f62e02206ca89145a0a44534440b960e2bd41478b9881bb1cfc06e43c58baa0f12201c26116a110061fd8edd03c63c4a1fecc2f0bee1cec31743fb83de327a1fcc1e31e910fd63b880a487c31c3c38d862e878b0a1411e43bf8c0e10ec21243b3886213ec8d543938baa098c2e5438f86362c421a4c5a71a2d03fe34680fe862b3e1c1668ea285ef09c451542ed8aae153c2de42c3859e0b841728ea4856b0ad416682df1fa50ad675f82c71d550aa63418e28854f13dc1ca42a58cee3852151c35d22cd063e278818e853f15342ae866e8537) (ReplayFast.packedGroup 6 0x65c2a883b70ab222342e085ab12a210241e091131fe20f2470b402187ca3f9a00dc05b0856004c0cb83a515d60a441b7836d06b206ec00d8409109e03bc464401b91ce21b43db892a8027016c1f78013032e06641dd83bd11fe12cc25d84b9065601e44ba8961058a13d44b88983086a0f1c37789d4802700841f6840d07de006c2ac81d10aa2004c2e0841103420fea208c11300420fb420683ef003615640e8887504fe15442e08761218202aa206c3ef00b6066420384bb12e9101e1dc83bb08460e92012c19703320edc1dc874d0d6a37d40128df687db0fbc44843c9833215441db8013077a1ab435a811103422d821d2c19706931cdc6f5425d84be2c620dec197076e0ee47f383e91fe904de6fb83dd1bfd03a61ef83eb1ff100961ed8df8804304dc0cc82a9004210248894021833212e488883290d0600842af85bb037a1044074810f004a087412e823e81d3066419480f3239100962b180250aa2004c07483c9169e19ba09bc3a503320ca41dc83bd026e0d240cb8199076e0ee41de84b9021e25844b881911fee3fb435483cd87ba400a1a4c1992222158c01283bb077a0d221e3c19707720eec2118aea874b0664888832907720ef409b8563004a0eec25c82c512e20d2621a82ba858b065c1db83b9077a3fdc7f683df1bf506de33d81b6832f0d240cc84bb07de25d4228805b0e6a12e44af83bd0966259c16285510ab213341d28621032e25bc220840d078e3f020cbc8190f76203c40e819909760fbc4ba805b058a0eec1de843512460a8c43183cd0dde137c4be835f032d0e960cc84bb07de0d244ba82c5076e0ee42d285ab1ae201e4446434987de06641a484b9077a12cc02d82c5076e0ee41dd8737074a35c42068d3d0b4a10ac56d87f71026101c38185fb0c4225844b88867086a3d5449343a587de15442ac83a5078f01e42e043a58212016c0be82c5061e0edc1dc8c3d085601e420384af0bf62dcc1f7805b11220c5c48a434986920e9402d8477089d0d261e383a500b60fb41a4847c87db016c0be82c507da1eaa1a4c3a500b60dc41b5835b09220c5c1a4449191da0e74474885301e63a6a23ec871063a227a227c88d063a23ea1d2c49f08ee0e9402d82c5089e22dc4aa8975085a05f43d5837106b6219c0778926889f06642dd82c5076e0ee4262440d858a0edc1dc83bd1bce3ed41ef8faa874b18541e342c580b612841d2830f03321544009840d00f212ec831821d081206642d285bb098e0b12206c0790812066425c830f004a006c009840d11820c4423e88c4881b066425c830f004a006c0098291081a0c44227891508fb0e7c88880f316f220f4074444f833212e401280130b76086c8268b790e0603a2208c73f0b761ada206c3b909910b162b185510abe156445988b7113610cc39b85fd0a6644fc24840bb858a02ea1d6c3eb1ef50eae341830a872f3fa473442938e2a1be2105c11b09de0dc410542238b5208aa0ccc47d087206620dbc441159106660cc83b9077a101c38d8d6a8333016c0db8551033215641db83b90446225403c8d71214e16f2111c199096e25e439b84cd15b61ff43dd817d036e088c1d641b78abe15442b181990ab206dc45d844f096e25e4266873715b61fdc4098293112a0e5c2f5897e8527102424d41b7833212dc4bc84cd0e6e2b6c3fe87bb02fa09140db83ab037730bc20341b7998e06660cc81bb096e1034256844f0822258c0db832500f22de4072885f09fe23d20dbc88700b6132c1918ded036e0a4c4b485eb115906660dd84b7081a12b4486819909970eec21983bf12d1066602d840911aa066444383191bda126e00c8406881b06ec256896683770ee41dd8423037612dc206805b11f60c7c33b83bb10c627f42d383bf12e910360dd844f0996193425b88fb00b619dc398831f0d2e20ac40983ef12ea114463a82a58812126a0ddc44f00b610340dd872f15b61fd4413844f063e318428182a50c9a132c42585eb10cd132e1db83bd01ca146424a440d8e5e2b6c3fe87bb0822103458588f8881b139c4d081bb881a05f41dc84cb214e23fc14881ba8a0705f418f87a48823143420844ff89ce268402d44cf86de0c7c3d744cd87720eec211c42b0845132e1dc85fd0993429c47f44c785120a5c46f44c580f235c225fc5fd03750fb621583ec895f10240b48406872f16ac2198299072e1882254c28d16fd12861dc8409214e21d224fc5510abe17da24dc8db052225d2248c73505221882228c5fd0812236a17bc5fd05220bda210c6bb0e561b62206c409118102ee2b8863501761e7441091e2860f1a0c18340ed82460d32029c0ed00a50e5e2fe840911c505fe1fd839680b7009400d8021002605fc23b893d081a216c01283b7002613ec02d88f1084212e4499851b01d20f04694442187720eec21485fb214e250423b893d081a216c0bd8409128a06ec00c887480b711dc49e840d10b605ec23e842b09f614b43f986c300b625241dd83bd086a104428684211235103623e842b08ee24f402d8949081223341dc83bb0dde24e48538941125e17f42718451081223341cd83b9214e25042fe8477127a1ccc1dd805b12921bbc49c847d125e138c215852b0fe2148c21480ef12361afc3ff840d128a1c5c1c38cf700b625241dc83bb085203bc48d86ef127211dc49e847d125e))) (q (q (ReplayFast.packedGroup 6 0x1ec43d3833d0829108636c82d111390cf64378091073606340c4833d117210440d3827b114203fc45585270cee1ffa208c0910f1e0fb219ec86f01221e3c0c48f3d012206240d382a911410be608680db00da04cc3cc80910ac2156c17c891910fa0a348bb8b4719ca3e6c18990a685f30be443f81870312156c25b84bb1262250c19e8f5b0ca2311a17cc72b02f22d1c8bb808f05f1088e3e087b3103a1cac8d2410d81b604cc3cc88bd1252043408c8947112e0244146818703161044111897a8823225c0488947051a15842ad806d22ee0efc8538ce5168e0c4e593857a84471cdc2c88228821b137c0868917044625ec27d89588447251c0bc8223086e01b2111c947031a062407f896b112e0244137855b0a761c3c3a0874301f626144c0830f0cee088a086c947112e024414681891be1036e06d88970822245c0c6818b069a048c4358091034e251c14681891e7a0db448240db831a062c1a6812301b6043442c836f10a10436048818d03160d3409180db021a104418981a7069e1c5c0cb818706ea229449b84f104da065c0488189197a10847a0828f077e24fa210ccbd21a61472189c90706ea2152086c87f06ea211a06dc091021a036c0d3842310dd04360c6818b069a048c1a786b90822065c0488907121e21ec42a828d02f213c48ba40db8312061c76f818d1e8a062c1a681230822065c06d842308420c4c16782cd1e8e3d4c744832d0d560432211c18d03160d34091819710fe2224423872b02f2063a210c18d03160d340918851002606240c5818d069a048c1a78717032e15942a985610ab610847a785ef0a3a013421b84248843065c28284f11299036e048878f114a22bc42484f102f2036a208c18d0312062c1a7834d0e2a319a206c3171c162442048c6fd0121101e705887a87df0fbc20388a306ee215a203c36106c621221f7c89d11d60d9c42843cd831a062c7c183311ec50bce19b82f105e620021e4ce2b07110ad6430835d124108961af88a2825b04b4424835d114504b61ad837110ad034e0c385530312156c2e086b5042502460698091023715842a985f281230ad4069809107922362048c091079a233c11288cb19da13ec27c83ef1099024608d88cf056a034c44c8187031603dc37b917711b204b4426809109f6394c1238e42825b034c09643ef9c3e23921e6c8cf079a10b446c43cd856a034c1e4c0f70dee45da15ac22501a6226415a833b830e062c19d8381070738f41258eea8703091c12a8e4a8677061c0c587a8856b034c2a98561023617ca112c0d31132232c1b588be8237034c08d884d025b387c07b411b81a604cc63f40d39196061c0c5812d109a05e408d80d311ca1cac1ba826d031e023c46b88cf032e453c463418f830e062c136808f031d046e09680d311ca213445f838d0236065c46b40d38bd6034a096c0d30243028c24140d391ba048403682b5118e034c4268387119e04b445f83ef11960d64112851711b210c462e4225831a061c80f8f1d059e3f3a096c12100da034c4268387119e0894468812d096e2362096c06d01a621341c388cf09be138c46b81250259089627984e911b2235c39e8e8c81a7232c0bc88dd0e6a22fc1b683c907521ee43fc822501a6234425b88d90a5e22fc11280d311a212dc1e688d8844b01b415a8225118d0ad60c6818b07063d5a112c8cb117e0db40bc88dd0e6a0f241d487b90eda44341e688d9119622fc1b6817911ba1cd41e483a90f721db44678225096e23420a2c0d105a20ad208dc8cb02f20e043d9881d0f721db43da87a107920dd40c4811b09e21aec20390f3028a238416882a90966230c19d88d287df22fc1e4c8cb03120c7c18888e10552230a090c8dd024215942a986690cde0fbc1e4440789e210821f7c8cb11ca22fc1b7864d02fa0fbc42680ed118e1af41c087b3103a43b427c88ce8703232c1b7818d031220d418783111c16230a076c18d03160e0407643ef9196239445f836f09fa1d94467412191ba0fbc203884d117e103446c88cb031210cc09088e105522a94461440d8aca154c25d9148881310c427d8cec880f0e1c1fd43ef919606340c583571eae0fbc46343fb81462d1a1f7c359117d0fb60c48f3c821b04346ca43cd89f6233a1e4c4b511b10ad60c68187056a3c820cbc12f032d0f1e43f8873111e21f4423835d0fd90ef600980af00de460c05643bb870e36121dcc72f15850ede00980790b190e962cc820922090da61a8834d0bba125a162c36b06c22962152c69f0d4e1c820eec6270c5a38c20dec1dd234d06ee00986cb0d9e374a0d0c607120106661b48b32832f06340c586d106a9064627e86da81df137426b86c50a41016e02d836f06da27ca02dcb4306ea26fa012c5770bdd006e00d8e0307ca403a00dc3df07ba3832009c1990976004c00d88fa8027016c203840900260a44460801b899a006c0778025032e06641db83b9021e044c63b86a90e8e45fa077c19703320edc1dc806b0e9a1ad40de83df1fd5006e0cc84bb0332006c07784b912bd03be0cb81990ac615441db83b907760ef422e819101a6218c259896701de044c6d286a90cde1bbc4b784411fee0f347f64191832e06641db83b9077a03bc089810f03223ac475786a907ba3ada077c0130c2a065c0cc83b7077203bc195805b054a34c2077c0130c2a) (ReplayFast.packedGroup 6 0xc79e827905e502ce09680db031a062c0268f570122061c059893b124221840c889730bfa0a4439a82a30f7616444a7818d031203fc4b28527031601347ab892101220e6c66f84df0a0213bc4ae896d0d8a14c44bb86770e160cdc08640b3816604b406d80eb066a0432075c18d031601347ab80ea8167036c0488189016609cc13c8f3c816704b40c6818b009a3d5c05980eb8462215a059c12d009a024407582230bd605bc0598859127e250c0bd85fd18e502ce09681970e6e2d1c04780b2832f05f40cb809082df04b402685eb01b60244076817d02de065e432885d0bfa0a44178416f82fa02440c684fb12a617f41488197066e3e02076c85909f624b2075c12d01da148c0c6818901fe04b4026809107360644117828d02fa2d243da87b9104e05bc0758305061a0c3c38787150d0609d426f86f90c9a09dc27d88650bfa0bc62188ba884ef252c2a0895684eb12a4048422f8122216449f892d02f617f414783b281db0244137887f032211e407641918bd60132096c0db031a062c0268f5701220624096819111462124458811902f608bc0868f3d066e09ec13c82751142065c452427585422272117c18d031601347ab83ee832f148c048839b031a062439b8b490f721ec40b7822f0ffd06460c6818b009a3d5c1f78c7f067504b606d812d0492091c0c7412d8122036c13a818d031601347ab81870312228c4588523114a1e3c0968737021a0cdc03c8213064a0cac450889d05ea22e2076c847111e102444140db832e03b40c6818b009a3d5c0488191114a1e3c06d4191832e0134048826f0bd6064442c887f127624fc496817b1b6217f41d94191809a061c0c585eb168e023c0cb82f701220624178827702fa0d74432885d0322211c2fe84311dce3cd40ec861e85e3065c17b809104de062c4308a2f06ba3d7a0cbc2f701da0134048818b032e22c449d886106ba3d7c2f5829112e5065e17b804d032e2d1c04785eb05e2216449f892d023205ec27d816b0fe61b0c0a382f986c623ba178c08f0122061c0c4817d04ee0d74432885d0bfa0a4421883cd0c3e02a43ac42778e6e02440c58f5f052221944a9811909f602ca0cbc0ed05ee148c0c6818b009a3d5c048839b030e06244528849025a05f439b81191e6e3da47af827705e205bc3dc83a9061e065a178c18d031203ac17888a1064a0c1217bc0ed031a062c0268f571146215c490818d031601347ab82319232048e0bd818d031601347ab80910bd6247449284fb05ed03b60c6818b009a3d5c0768123123103b60c5818701da0d9c7758245046231fc1c04231831603b41b38f5e834f0b3474840ed848a06340c5804d1eae02440768858824709140c6818b009a3d5c04880ed8512036e0968f5e809b013412280f681730d641888230809b06340c580b901da22f402680db06ea0d340918848809b013407681a7065615942a9889d0cd2051409941a7834e0132076c04d017203b40d3c1870312065e03c8212831f02440c3818903160be477c40ed8aca154c076890507f621ac1b6814502660cac3344133812206240c5813281db2d1c05180ec828b0434048818d030e06240c5830681db1cac1878b47011e069c0a28179031e03b447b819711d6453c47940ed821a061c0c58091031a06240768307a09e0b3c17cceeb04e23b7a076ca430f662074395869901da1b5a112c0910312062c74b8e9104e23a220a2c1a70656214404885650aa606240c58669028a21a20d3c36f06ea2142076c18d03161ae435e834f123902e602680ed01720cac0d340b98172069a111c18d03120c9c18341a791de251c04885650aa606240c589430cd2051632981339f463d4c1388f74821b02440c6818903163da47c082711e8902e62a98561017216ec2f740ed928e0434452894701da21641bd88ee821b24641b288ee809b01341f983bf00d9036e11288a4809b036c0868133009a051411181910ac2156c5a38ce51f3601b4853831322ed0136099810d01b6229445e884911460d7c0c68189012221bc20881a7114203fc455878f030e154c2ad804d05871704584404d8026159401185530ac2156c3a1843d0a2a142c4548459009a22bc22090168267036c04881330f1e229445e886f114622c4395835f0a4605f45a487b90f6202441cd818d0312062c79e8f5f1f02069c13d8279066a22848cf816f045f19cc651413381b604cc111c3fb0f3104ce0868133028b0fec42c4133821a04cc1fd886a826704340c8872b028a1ecc40e8133168e028c43084f910b90646048828d168e028c4234145831a06241d38b49061e103444541338e56043406d81330db504e6218885c8267061c0c586bd10ae028c136410d81b602440998799021a0be409c8119123221f449084fd095104e606d81330f32043417c833d02721ee441c814501221cac0bc87c1051a2d1c43e888b011e44b20a2c91912761af4394819082731db406d81330f32043417c833d030e062c09c893b0b22200a09cc76d067a06340c3822f0f821ecc40e8223124213f42a480d10272193447582c3028a3c1a111c76d044608be048828d168e08bc4454223844613f4282894e867b02443c788a5114622c439587c10d7a046427e87b90f621ecc3b687a7103a152421087dc85f3043406d81330f32024417c878f114a228c39587c10d7a)) (q (ReplayFast.packedGroup 6 0x85471b83691de618ac77881f7003e1f3c77783db1dd907de1298249042a0c546d681f708fd0da618a81f908fd0856122808d077e09142ea823d16a20054143836909361b1c39c85f30a9616e43f082151d1e074a24dc2450be90da63d682450baa095c18a83a304a6126c1b485f289372bf41458baa8923000c2d985770c521bec0d343698aee15fc72286951c8d0ab6001802703a6049c1568368862b0c54129824904ae3ba43d68e3a88ff0a1c20d847f08762104345870f048a30bc1438dbf0b8618ba23fc28716ca429a18acf0f048e09547b587ad1cc5065e18a819688fb32ac559447985b20b7478143ab8dca1dd2185c3ab061616542de431585ca0c5223bcf111f1e075c7a4446b83be07ac7704461a32e0ae20ddc39d03761c820d9d0850dfe06ca22fc12b024e009a049c1250125012e1198581009511461398176889f0dc459944458866465220ac415015511061cf80f302ed10de81890191c590b4620f82d11cfd0bd62c082f4886316748378b64829302f40a481768847108c2188ed308d63b0a218c45f08c23b22211cc591dad08be2cc83a50c5208bc0d386870e4100ce0798329222205dc13c8033088a09cc0448130884315dc1128e008837295451a8071063228da0fec30f03fa1e346d14415813e02640d480a3074205dc7cf82ef037e1832208c64115b90fb64ff83ec8413017c1049170881b155c2a785c0816b18d417480b520e62ffa204c5552265101e2d385ab13350fee25c832c86ff0c8c1bf43ef9386276a1f6c3ed13da13944f443ed89ce13f45de43cd879a13dc67f43cd93d213844f343c78aba0ece2a785f2875316042f943a78cf62b221cdc11316ad0dd60c68189064a382a1b2c18d0312101a1afc32d14aa06340c38f951dee0b3c7bf43599d463a4c1678e7886ab05cc60d433d8afe33d2032c06502ed0cee0978fba86730bbc0af408d811a177c11f433786b62ad2168cf2105a23c1a19ac099013e06a2199d07116c90cc62ad85990b2e01a401343278e22069402a8177209603cc0d4877103a5020e0418d0486271c6c38886b6860f16ec0d042f9870e059206ec59904121702009c01301b90bde009847e85eb004c20d41678026059a049c01301250bce0098ad4809f004c027408180260202015c01300550a06009828085e3004c40b42ef802646ba164c0131bc90b0e009867c856b004c8c542b180263a2a151c0130b190a86009867084f7004c30042798026172213bc0130b1d09d6009915c84e7004c8b54235802608d212ec013167108c600990aa845f004c41142298026460a112c013106d088e00990cc8443004c421420180261b020dac01320bd06a6009905c804f004c01341a78026159a0cbc1a91de9062e089817e81f70244137818d0312156c0c5830501f605c438a835483231c5c317402f805e247a0c7c1730e4105be2a9855b0b8503ae075847882d70d5c16441478ade1fea086c5650219051634981b480ff15d403f413984023ad2099c78f012104b6042825c8243354c21341198b4a320a003c63d000d043634382b081db140463d40db86b22c8a026ce1f024203da017c09112b624c44ae802f1151000e06d8003009a387c08d40db87f6000a059ce49049a38e2008c187031205fc08987608007036c00180b30219000e06d800300220892059c0b3031a21440c5804d1eae215c06d8003002203b442c8091044221240c888650522061c1668ef881db06340c3818b1ed2069c77540db831a062c0268f570166215c428835910b100460118011067102ce026818d03163d5c059804d01b6000c08c873d03222d1c096853b0de203b412286d30aa6156c086818f026615cc0a2863503261df4405915b0ca904b62a9855b0152034c2de4119825a03b406d8191009a000c39e818d03163d5c048826f168e023c09c887d08f221fc44783c702321cd4215822909be14ea09cc187031201e410b412d809a06340c58f57016503b606d804d031a062c7ab80b301d9048e2a9855b0b8103b60c880eb03aa061c2a981890ab60b0a075c091051a0a3c49f40db800631fc89a40b3816624641b688ea81670d7417c4003800606340c5804d1eae02cc0768858816706340c5804d1eae000c15a812d01660d7409140b3831a062c0268f5700060ad439b816f0a4602cc07580db01220e6c0c4885710ca04e419883330bfa0a4479c880d05de187a075c0eb10b2000c0c6818b009a3d5c076c2f9123103ae00180db031a062c0268f5701220e6c0c482b50a4605bc39b80b301d6215c42a8865066617f4148813918021fc43fe87ff0f7619cc68090ac81d706340c5804d1eae000c15a80b30e6e05bc048835d124a17f4148909708622472059c1910259000e096804d0166000c07588550bd6241c04889130522102448540eb825a000c0c6818b009a3d5c0758857123206340c5804d1eae02440c889250522102448e40eb831a06240758f4501b60cd40968003032e05bc02685eb168e023c496885901da24fc0a3876b02d5065e0c6818901d63d14150812d07da0244148819111f903ae06d812d000605bc086809104f209ec291804d07360cd415082f30bd603aa0b7c17d02f62162075c73311f9000e059812d01b606340c5804d1eae02441cd8189124221844888119021a064449d89730fda05e439a85fd0522) (ReplayFast.packedGroup 6 0xfda03bc5770baa01da01dc0450462020c824402d802a084401d802d0162420c3158577072618242ea83a1000608bc05740b1816210ec01d4167a02a0fac70240b1802a00ec841803b002a18243178211005a0e4c12281e1016202ba0a3cfe505ca3ab2058c085000600f402f8027024e0c9a016c0150076420c00a803b0c1208442ea825504a60e840018245016215dc3148599034e38c48cb86411cee398473985f70da6089484886f90d0e0e946c5802d03da05b423284691cda123c71a40b1807610ec058403b8422175400a8003048a107c01d857700ef051c2f8403b80ee08cc1088393002a175412983a1048a059c05485f50be60f14369854b0afe08140df82310076403c70190111d7600b417283e52012012424e900d08d205b210acb27189500ee3698253078a00ec00d821507d6408480a8ebd05ca11c40b68049093a407210ac01b0076366c7078e0505ca11c40b68049093a2c7a102c3e302e2301c17f90fe82cf01dc108801504a609f411980850742000c1228d4d007a0a040d4844680ef08442ea82451bb601da0a3c3a104fa16641c04077802a08442ea8245083e094c12a8e75002a000c1228215038201dc6c583c705ea0fac7364077802a08540e0856f04aa094c001824500ee08148e68e631cda00ec2fa86d3078e059c73b82db0d2a051c1ee877d1cde202c32a865b0c6611c473987cd1c69085610885d504aa094c122847f1b160fac10a447f84a6095400f8e6f07ba473c736441f992e0a121f1c085002a0e841228f9f02ee02941a38045083e28dc14b8a40878b07bc0f68e0c870316f41b4c2c304450abe0d48f9e842b0ea47364211802a44ec00a808d848a0232083c4430be502362218c9720dd00561e28107042a023431580150f5a08cc3c88381055e09241b48211003e0f6c77742af842a005411987ad0702041c1e2862b0f220abc1f48db4855f085400a87ad04660e0408383c50c561e440468211003e127a00ac3c5020e08541228383002a0abc23f43c5820e02341438211042a15dc2488249078a1eb41198dad07020f7c1f18eee8923041c2bb808d050e084410a8db5078a1eb4119838107be3c641f1c59716090f1610a81070aee09141608382820f0f1410a81070f5a08cc1c083e304923bcc1f58dac87c70f1410a81070f5a08cc11e8380878b041c3d680a90f2208541198381078a09241f38ef2878b041c3d680a90f220854119838107ce3c7a0f0c54b0aaa0ff2083c215048a0c541c18b51001a041c8e681e104ae361c1f58e3e83c30784083c245042a0e0c5a88089090e041c04643838706092412b8e3683c308541228e3d1b6a092c1f58eeb1e2e07845a84107820e05da1c0cf1704923bb218acf1f04ae391210ac215048e094c04683810f5a08cc7b68315042237441f483df1ee247e47b7431584a608541c087ad048e08cc7b68ccb048a0a1c315879107d20f6c18a8dd0870315dc12982450702175400a847f0be60abe3128b510baa0f140448490842b091c12982af0f5a3dcc1198f6d042a02a41f58dd0855f094c12a8e750156094c1c0824504aa2d440069181055d085605887ad0162091c12987911ee608cc1f38f6c83ef0c9466140b184a6095473a825304aa39c41f3804b1cd9023610a87ad011a0f8c10a81f7048a02c45a8800d239a3c5c25483e303ee023411ecdb507d63c7a046c245042a023411e85d90152109211ec245042a2d442ea8089047a12842bb847f093617ca250c3e303ee3c7c03c84a088430f742108f188943085412283e316a200340fb801f1e320f748e68f1687c708543d683e3042a091405884a1095300543158213050d12860fb825507c6091410a8b51001a47347368d8b07d639d21f1c2150f5a0f8a24dc625092111fe0c282868843168c59342af803e39bc1ee91cd1cd900562cc800316a217542bb8015011208f40d382af0d960d4211dc03d00be08ea1f1c24503ee085412a8c4116a20b160449128855b0b74790423b892e02142aa82ad047508560fb8003042a0b146488eeb049638f41198f1708fe08741098db5084218ac78d849b07c63c6224dc5990aee012425183bf2122013c65e44218b3215dc648824508420fa41ef8f1b09363c6224fc3db1e310b1610a81f7048e0e0416282331eda11fc1098dd1093e18ac1f48790893f16642bb8ccb048a10841f483df1ee23dbc24dc41d20f911fe03c8214862b3dbc183c629007a03e425284a3077e05dc229905122890b16646821583ee0a1c10a8eeb049638f4162862b1e3608cc78b83e907b636d400f8f18858b07dc1258e3d1e3e08cc78b83e707d620fa10ac28703ee091c1c082150c561e441198f6d07d20f6c6e8801f1edd08560fb824707023dcc1198f6d07ce0fac7b880a91ba107de129824904ae085471b81f7058a0c542dd821d01520c1a18acc89048a0c542bb85b50be6173c1d1c5d120f90c56779821d01523bc411983e71dd90b160fb824904a6085412b8e37058a0c543158ef104663bb403c836987d236b218ac577048a0c4e01b85bc858b32340fbc2570492094c10a8e37050e07dc3158ef104663bb41f483db1b5a007c77741f783ee0a1c12b824904a6085471b831507463bcc0fc82c5015236b411983eb1dd90b1639f8003048a36fc009862f062643ac1628a3683ef0a1c12b824904a6)))) (q (q (ReplayFast.packedGroup 6 0x3e5a11fc089048208fc093860905010bc60008c1107d633c20f6c3930f5a02140f683f4847708ec03c9181001a08cc21d8d74847718ac89540f7a14e0efc65780f7228905b60b6823a850f0df42274259801a33141268c8a84a30dac1bb837913c902ce0068287016609641288ee68167003405941bb848a121c0dd4287801a1ea2142c5e10bce080412a42318dca17442fb41bb801a33144148c3a82670c24096870f0e36415a096c1a7061103660d3917a80fb05d402e8e5d0ea2045200ad10916f20bc2006c015048a0364006812d050d01de0448240801b00340c28014801b01dc122801501b2003409982870d6a0e84617807d005241bc2e582fd068605da099c0d9048a01dc00a800d04621894314857702660c042d886a3037608cc1c583890dee088c0aa83548463036400a800d048a0d12096c4431bb501de19380d9048a04cc00a800d0aee110c5ae828520de1814096823100ed0c9e06c8287048a003400a830102661f3c19383450b623f8425983d9214d0d16314862b0f9e0c040478303041e02ba193c09902b6055404f8355054606a422843158ba241ea108c39d04210c4e51880ae860715dc74185c3075617da180c57d217d0bfe396869a85eb021c214429b8afa3ee206cd181001a091406c829b020601140aa8389073a09f214dc01501b20cac106808f23220a6c3e7805c8537005400682450579036603c800d002a036414d8213034a01540aa8045048a0a26082827c81b346441448079002a003412280af05ea0a6c06c821285eb47240ba807916f2442400a800d05e21dcc873821285e316646dc42c188a617ca15ec577171e2af437686e51c39020e0228082855f15dc18942a180b2125a14dc57d21cd0a2e0d491a8811b00f41398099047900561458015050e0234145801f214d03de04c80f705e10a2e03c808c851302441458288852f0314230428981220a2449f41dd8afe077433741598afe05642f8427d9a4a0292137ce311661091e2b085530be102368aa808c84230e441c482110bc2069c02141918e1a0642032c06507b102360558b85002a0a1c10b821d064a00546618233002a314412387ad0409005600a913b002a023212bc60904de02441d085e10e76179c3728255834e1c82129c2732251092e290851d08e610d211cc26f0122053c04f824a802b005400682390dda1b94122804104a6179c13780910baa0e843048721034e0e8433a908284a70e84160854b0fc205dc1428441180d0926137809107421c8414281a70b42074211cc245001a010400a838b072208e41a285f50556182413780910742420c0bb904903a206d4181809f09021c82118c60904de02441d0873f05861c82117c46d0845041e211847113ad005600a913b0742003412280412252041c5c29180820f0914006821d002a18240834225818e43f200ac245002a30bc8374215842a3b1c6d383df1d95085610a83eb07ba367a10acd9d07ca3b02108c38907221bb42308e2a802b091400a85830581069e3458687034d013e027808109b5080e120855d057907062ed8720837f1a3c390401580f2005209ec3430711041e1d0906f035e01061a1808907ed00568c0824515d208741d0800d20de00541c9402d8dca1bb43904015868606ba006c015001a09140ce400d805a094c12280150b12000c2c19063001a0104767813d038208bc11281bf07be08c408382108383094c0168015048a160c831800d1d9e04f402085890006092412b8c391b1239341f483df1ca2393c083c62b0b2e10740838b8e827b00b400a82450b06418c0068ecf0082094c2c4813d044a06fc1f58214827b00b400a82450b06418c0068ecf0082094c2c4824904ae362472683eb1ca900b600a802d0406420c14b802d805a44ec12280150b06418c006804104aa086c0e0802d0c1204f400185d507ee069c13e83fc852f005412285830406329c142427d8c5a442437d402d848a00b400a4255848a00540ff844c84a72e1400a424b874208f60d48176846306fc1128b7d07d2092c73841078746041a117cc410496332a112ce6d04963db210ace7504963dca108ce6f04963dba08ec11d1b26406c1ee9012840b326c10283ad1ba908161ee83df1bb1078616186b682cf04140bb401b8036059c80441bf9ba2092c6c5410786d217c2058c1a500aa465c1808453034d00b62c18106802b0054122844d01620054001824504220364054802c81b315dc3158077194e41ba016c02d08760842016c0b1046600b40f080b1002a09145748771042217d4119802d0742000c221906f007617cc1c9854b0afe07b46288049087203643758739042a00b4102816b052e06fc5968071137a13ec2d38f2e81b31b1c06c42118162005412280af042205b489d4211815e02c400a824515d21dc401e8281074209148378393088e049c06290ff0be905460a88176840b0a6c62f8b2e83db027c15741bf852e276c1bb8b2882db18243b8803d05020e840018393088e049c0da80c5074a0d44386862e816302b421d80ab005a09141c185d5075205b471f8003002a06fc03b831507420f74720801f1c321294058817682db091401683830baa0ea40018015037e01dc18a825702da078611e8f16837f2ba4142416d805a095c8e78f17002a0e0c1d08003048a0f742108f1902ee007c058c0890542) (q (ReplayFast.packedGroup 6 0x26c051808f073a06541348263030a04d4057842b0c4e18b40c88a4b05fa372c1a282a302ae1ca40a1c0d10286059a0c8c39d04de06447828a45147e28dc638898a83230e7414b91a908c1055e1f681fc80270474005848300860654131843b0025047611684828187010c054826b04c60644001834f06a603241de401380060f8439f86b721d6004a005c1950086030c24180a300160c041c6811d04b6439489d81e0823b0e341808185047e055c0d88fe315ca37ca053c9e306362722005c0430906028c06181950016185405485e904d609a4131913b234205fc0d880a71496372c85d811d085a007c7ce40a79ed63d1c7c480a7003e3f7a0f0c7e703c107a6180823f15d6055e5388a4914b229cc0ab8a3683c307840d88fe31be60fac7ee41e1980a07a20eecfff07f23e3a0d0ca59148e0c6453140c38e7e0654021800b0c2a178c2f48483011e09ac1348263000607840d080a9224a061425c80c303b9090e5968b1500e2335c4e0422b8456090c596836316f5090e311836d164108ae4ef862313a505e60bc8a05045619dc527423f94a22a4c51f8a9102ae297a0cac43b022602ba061c0550002030c6878575032a1ac43bd8c11181e1e4c138829c8333066458d423b822602aa06dc0db081d08b6135804284470224121410793ae041c81584228363014c6f1414182261d32058c4f9016213ec4db8141133902c627c84fb13c9010e8c880430016283c0d88223045a002c021886f0e7e0aa4888843b047e08ec30481c920ae02c2111c0430016283c0d88a0b062228220d8c28b0c5606c20edcd8d077106c689582230086002c0ed8a19087a010c00582850362076e0058043143e0a1450e8a0f051616940ed8a088517464421d800b008621bc1df860722aa120c2e9862f095642e438982f6850b0a142db822305150a1621d81a0814f09c4053424d87e23fba0c1c18b030508fe02f80ae8477069402a8b5522e206448814223877e120c8aa8e1f228d076e32982bf099d06c650c87432165065e0688196831708ec4d18acc8307076c558416598a2085416f801a82830a341a4404d8106059a021d15503aa01bc155873b02ca010c0c491a3030616641428e5a8087010c0b281130361010e841816500160aa40218055022612e41758aa100020f0412640438c0e059415482ab0016010c0a082c920f5010e0b285b10b6e0aac35180430446000c026838882cb0aac39d81d5031606248d181830bce178408982b5008604248948165047d0ad60c48715034e1faa155c1d5056a468c0c4807500de0c7407982ab227605dc044807b07ed0aae15a81d5055644ca1b7c32104922b2a18ec2b5021208fe0ea91a300ea01bc0e881cb0aaa44ec11f8176856b044c15a41d799c6075c64742b583160c740d8c1d502de303484180750016429c241801f01f2128c2cb810f093a0ad40d88ba7095a03dc5508f3a849b09345624141812222840a088a4863b062c2db828a841f11dc235820e8317075484f818a862b026404f8026860f0e447cf838a851730741df424d953e050455d41ab8882069c0d54249863a0c8c038423b86de0db44d441ed818e11620f2c12704e9076e5558ab718e2267a0cec441067e382a0b6c3c90721018602a806103ca076460541638882022c13a40f795722b2c18b8abe80f70e740b1406180aa30540ed8c8e8017091411d819d02da0e04145816d00c2179c2f0873b090601ec001823b048a03dc313824d2276172c0f686c700160922126c233001a1eb46bc800d060e09347b083eb1b9d0c1e77d83eb1b5d03de241823302da03da145c483046605b403d800d1bbe3e5c1458483046605b403d800d050105b60308483015205b418a825906fa0c1c853437d8e76428218ac483046605b4054807b001a3e741be8f9707ce35e2030c061062a0e0631580ae851718ac1f48f9c807b00f41458026862b08ec030837d02da09643128577048a0aac2fb83151eb50df624187cf0c5601ec0068ce51f2e3e7418383db1f310c1e2418245060d018621d84830466018407bc00d1ae901860b6837d04b2120c11980a9007a003412282ab187a018407b437d890605b4119807b001a35e40548f9d07ce3e5a0b6c483015201ec12287ad02da420a0b2c6630259058e22f9128807f000c0b18165007e0bba1b4c251137a0dcc4e3436789c613ec4ca435b86ce26f21a8c35b06e226ea189c39f036a009c0bb80c90619020604083c28607004444240138e7e0f84009857f0d6d0b0e8c9805c80f701ec8aa425784622eec5d884eb13d508c624683cc842313dc68a41fd951613bc4cb418583fa36ca0c1c609039d01ee122848301520c4c0c18483048a02a4189807b0c5e1c4c89441838e3e44a202bc05714c901ee31580af0306061403d8233011e18942bb82450462112402e907a841f3bf479f81d91f1d060e0c2807b046616c43128577048a178470f808f18fe0b0c107822280f701ec2bb823b048a060a03dc18500f60554122862b011e08ec0578629181a0174181407b848a061412b86250c560c4c2bb8c7f00f608441c44257847609141c987ad070a095c8418fe11cb50c0652a8300817b011405e43459336263418c898e856b0ad404383be86871774390432794f22ad45324301883601c4191838e85fb295c5398319152d0a067d08ddf07d6) (ReplayFast.packedGroup 6 0x6412281d5064a02ac13482630146026c0508217043e06a40d28b3100aa05dc15c80c30036314410282e100a601fc0c9832f024e02fc06a87770efe08a43c4875700a243a40028322818744e46614019803201ce13580aa803303ac00d8019022208541a880ab04d2314416f829c803303ac00d85e5061e0c94088810b042a01cc00c9181011e09a4051805d18a20b7c0388439003610ac2148cbd04ae0cec4dc822b1a4e169c0698445027e26f2039c01b000617b4215830f07421c0c03980ab108a0d34061822904d241bc2ab82b3018e0324628871b0bf626e409a81fb0c9a186c03840eb8bca17b40d3826704c21b94376913905fe062410b80ea834f17942f6800306a210741b38b650222042c055809b0142106419681ab034e0c4418686eb0e7a0c4c1ea81b309790d9e1a88cc903ed0d4689c834d84c602aa191ce1b1c4a0f7470942ff883a0bfc11a8217065906ae0d5832c85ff1074661865704690b1e6f48fc4852b0e740a281b08417044402e412982e204a419841fb858e082c16f8d9707ca3a9a0f7c1fb03de36da148d13903e23fea146c71720dd08c60bd89bc840319b408340ed84620c8c07641f783ee085a0ccc22f06ba06646c0828d15e1066614c8290819b2cac5758b3c80b7016c02980cd020d04d617982010c95035e06b835081ab04d406a83fe81b7169c30e881105fd014e0cc829500a6036a0e6cb65039a10a20ccc05303320a521a2c37b14e50d0620e872085f3039417c427b8cbe0cb413d831083fb0d9c0fe42938e1e0a4a0facd2d065906460c881f5064613cc1b742e1803a0b8462842578bfe05da03fc07f0ae615bc81a40ed846203b412b40cd826a03341a7834d0c8a30aa191c25709d214044fd41919b2a07d4118819085972a041a48a668493032c268411d8ba604720cfc2490595055e626902d1da21194763401d96a6371481383e52069003e007801d0682067a053c0a70689005e00b8156814f029c1918317139904de24591d281d3382c0f44021804203a409b436386c620ba1b5ca190692283a0e0c1c1217103f607e8a008687124c1a185ca80433fc40108df486c70d8c539836b14890dbe1a483ee86c70de41b98a3686b3283c55a8a1886a7299c1e88a808423264c5338a8104220e52153ca7514f22994153899086a329e4532899114ee139c1ca40f781ee375a19bc5ab15a50ae606282b88393069c0e488408173283c5058a090172283219ac15500060cd2190c59700c90926124836f15550c7e1e08a1082630d1c0984147828e3c3a15dc0c505750c7628e8add092906464f88b9706ba2e2202dc05b03222caa128c55d04a10c6e87b8a9085a30b4479240ed81da27c2168d033059e3f520b5c16b05a10c4637386df0469054e0a9817685fb10b46cc4091801a024217bc00900510bae0c682ee851f053c0bb41d7873e03144e24091812221bc14788b4818b031461f4107820e108c23781d685cb0f0404e42cd8e3a1c4c35b41b383661252158c12505990a76158847484ab3fa41cb829d080a399a11cc23904a90b36287815e85933adc78982cd1f950b0651b8349147d09fe02f827e83f307e477b8e9505ca3e5215fc0710b5a382215acbc514f6169c53e42b185620a641478ad88383175c0e0403994f610cc53c4035985e41bc3ae4031806200e401a8e3283f311e473c82db1d4507ae0fc81eb1e590ac6597828d15c1065e5d38457032d0aae657860f08490a7e14f89d8832b06547884197832e0d6214ecfe91cc90a4652c8291144900961458024847316b411c8baa84ab08e45374235873e0952117c235045e0a644c44297a27243d47fd428b8aaa15342e042858816370211ac23513c10a0e34f86a708a62762138c6fd01d509be2bb85c10aaa376a128c54f0be108fe2038a030b5a2662018ce5900623a6211cc5ab0b4e29c211ac989051a26ca117c989051e26ba116c57f0dce0b0201bc54b006d017e8d1805f0505087e2ae821e8417082c16f82c71d51082e7e882cd1d7907867508f01059a3e1205ac2dd016900ae001802a83bf077c3b7418b84a2062a0efc36b06a106d604c823882df01e420a4141801a0cda099c00d0415030e37e82348027030c009407381e201ca020c2610081034e3968706816f11a405b409581a60252021c2df05c23ae200bc37f16b20c6c5cd400b9fd63acc23890008013010c2f580090732002425d8009087a02bc03c8009008610f4025917702de120c04780a3221612dc087851f00ba04240e240098876002c079804303be06d400481e100060ef400b85e30bd2098c0d3813322760c345b29171009605020f0c22d03bf077c055412d825a062418241df808617a42f1800b036a077c0c481131c15077e08980d883b307640ef831f049229f20efca6506422e520ecca3904922ca20ebc463045e40ba0dac18d00160e7c02184830142026c0da843b077e32f40e2c279015d06560f78ffe83232e741bd89dc8183192461590848013002c1cf804301e601e41928375022a178c2f481a701b200243a780c1038a08a41de82b11a3e18b48cb400ba322002a0b3c2690425055e5428a4d14cd002e02185eb0015047604081768017002c314862b2166002c31580af001612cc07c90a6818701540ec81df1915004e0eb80548017004c08e80030016120c06180430142))) (q (q (ReplayFast.packedGroup 6 0xb441f58190805b00a4135802d00520e241ce804c805b07ec014808f005a01e4096909f00ba00a403a810904f900b60968103001212b465d84b7097204342c1802c821b00240818cbb097204b415e84b7095a0d5c0fd80af043a0432096c1030052026c050812700f200a412f805f04ca040c1ab8009095a12dc25c85c502fe04b2040ccaf055615542ad8080825b0c041028179085a00e2093c1fb00120454151855b19b6047604a8271164e35c2061c4290642030c10d410d8012171421581850366029c07b8129182605ec0068d71156a386451384bf14e1040e01481fb00120014086810301ce08dc13e410d821a00240fd80050052023c5c2839100ba1bdc3798495021642944228d25080605b2086c00902e607ec00284ad07220e2437b86f30dda049c09784950822116c2e783b281b30924214407380ba09f2021c217164a0a82020c30118ed00a601480ab00ea0104001807900de01ec084810f097212dc256823b03f600240d680ad04da10ac2ea8043073e110413c82c5044604340398b310639010e18080d9008632e42e28adf03b60b2206cc5c500e20afc7c98eb71cd63f8c0ef813b13720a644de4029815601e403a819b0082000c037807b0212043c25c84b7095a08ec00480ad085600a41cf811d008615fc0ac865f05760364221812c823b171415f80c9023a3e84006819e8053002403c85c500ee0c04014817f03a904762e282bf01923f8a020c4b7008103ee18283090b422d52020c0fb04ce02ac03c80410476002422080ad08560d5c25684b92252004c10240fb80821104055807900de01041ab823b001212e408485c5108a072c3ae909f02fe02b484f842b02ee06ec1ac4041896e010206bc0d710610106055804100f206b206bcc99066d010605580790012010402bc4b90b89010625c80ab00f208ec0fd800901f601040c4856504e2004443b819d21b60d7a020c009015a010489c842b00f201d4037817302e204ac13c811d071a1bdc37686e50bca17b402b91a1060205fc12a809d01ad03ee03c800907120e4409580fb0de609c4008835f10ed00760108c5105b60072106caab14120a64559420b812235c20efca3f1316077c51e40d581aa0322104c189012205fc0fc887683f7473c0fd412d9c1610240964131873e11040628130840b0c040d941fb846602aa0fac321009208620f9cf9f03e605840b982ba83e7053c22082b6812f28fc51c8a41012e262a0f7c22f013a13ec5174131811204c20f5d17321ea090436684d483cb3cbc82182cf1fb1077e33b8b1283b708e41b6823e839301c40e48b4c81b72a445438a8f0cee036a0eac1b31b9a37241a48a6914e208e41d740b18b5a16ac05841b3836605e44da8ddc836705e46e48aeb047206cc53841799522265c5368a8f0b4e05e20e6c349063503ae50481cd142100b601680ea839b283c4c38aa3143107262d38242837b01546458ce118c606f4678407780f24684882805f108a155403b41bf9a4a00f2095c12b03c903ae65a8abd01d506e61d78aeb0a66076c5ad41b38a660ebc3fa8a4f104e0ee20d8c1ef18d106ae12c8ce4831715fc0d5402d806e0f1c653868f0059034e0c580d283570f1c33641a78dee2dc20cacac715d62b420c9c761042106466de8e2f059e37ba0c1c18303d606520c1cfbd1dfa07cc7c741698e3641ba02dc05b05ae0b4c798414985060ec200ac2090029051e28c82f8826f1aa409b40f5814603d209fc009111d00f61ce803c8077330401d403380660aa200accbb002904d6022814882670e6c6b8412995fe372a075c2511c021d140df40cd937e2cac1b880cc81ab0ddc0ef8361139d034e0c18369050e060a065c291076a0a5a064c1df16360d6c55540c7937e2ab459f8b3516562cec39a8132817f0c945bc40b197ce0d245d5405b9e3a0b6c80f40438086016c05882ad1cfd02c616b82d51d0d010e0a380431e2a0b8c73e407f86ba2ad2039c5e50bda0724179405b85b20b4c16d8ebe80af05a411a4053a0aa3fec0e64051a2de0012027c5390e89006e2d38156800b044c0024019983e0002002c005015609ac35a8018800b00146ba801b0d5a10e408884b9009e02ac381826304d6148402d8280809f00146ba8d7100361a9435982f1087210741a0832b0652415425c811108560c3c05581b9077600b436386c504d20b1c140819103fa296a00dc0051aea10e40028111021635d46b8830f0156023c134826304d6028c02e9139050210640bb81f716ca1d8400d8057036204bc12581fd058d006e0028d71021604440558263227209a40fb8b651aea023c02e8177083209ac00180a1014617b42f2801b058e014425e80ed07a60f5402740518bca17b4135800304f60a4c24a80cb04520f5c64e81f48037000c89c86e30dd60bfa002c0af00e6001435a8005015600662bb80a10136023c2de85970b8a08342a38003085232f4094820b0479001600284bb0156098c89c8019145e028c117817b013a13ec002808f085614b43f987d1082e12e4142401986560016039801900060014055808f04d2098c051809b0142087c0d4805100360a540bb807f065a2cc402982fb05c20d3c146829c80ff028c03487610452049c0d8405188560c3c89c8b65045e02743b0832d053a110408b8051087228bc0588d9080a30db41a240058006) (ReplayFast.packedGroup 6 0x44241db8085010e030c89c80628037003c05591930856004425d84b3011e0c3c088810b06560ca435686b521be017400d804d20aa015a00dc00d00361d8482a813280370b2c0cb82c08023004405590df015e006c00880ab001e00242e28185232601140078a130012035c02d8c2f05ee1d748378a1100760f045bc80f71fe1016e00480d714260c7c7d74045801a003c0559193001200442e2801b08723354022810505e209f200dc0af002202ac86f801a809f2dc40038e06809b0bdc3b0836a80370444055800f0022042c187832d009a10e400480d7011e464c02e81770b8a10ac25e801b01d61a3402b87610862107420c849d00b638440ab870d009e1ba40d884d501da1002026c439001e01343358011065a02ac088808f2326017400484bd0d1a08b2026c0ab0222003c008810b08720034196808f232601740bb80090b8a10ac187804d01820bec5d38192809b12f4047919300ba05dc00485c501fe01c402b813d08610076022828880230024157801116d20872008c0ab170a004200dc195158e26941b68aac802302bc21c810b0156085c0d280551a4a0c94088808f001e002425e823300ce02bc422842b0c2644e400e813d0196128c24e805b009e01c400d81eb01da08b402680108037137c28d805f025e006c0b58aa9039234244cf4071801a0a0406a812f0a3603b4163406781560c9410b800f097a069402a810b03ee3f840e98d0d0aae1a2400784bd094e05dc61580d880372b044d3801b1371016e02d818e80bf1ba4370818e80b70d2c1a140278312019c0134059802e0d4a021c1a500aa2de48848db88053134c1ff40219b860082011cbdd055212f2010cad1156a2b1a00ec089018a0d1c1014011820e031a007c00f004243c4004801d00f212e42e28109096e003c010806f01ca01d4051802b06ae03d40a380290856008c13982eb031200440744023888205dc18081e900aa346c0f18ce28043008c047801d00de003c07281fb0212010c0018273011a0c540b084ed0041010e004801d00f212e42e281090046023c014800f01ca07ec22e815b036a0a3c02a835509da1d748d68ce118c6338c67880b519e500f670c829080470074037800f01ca01d401582b1095a01e40fd845d001212e408485c5007a061c011818d0aca02440de845b02a612543798246807b0074037800f01ca01d4015800921320ce2014c113003b02ac5c2801c804311cc067401d801e02ac04c809f01ca049c057800f0156027c00e8003021607ec04780e500ba05dc1778009097200842e280a307f600a4033802d838e1d746b840298042003c055810b03f6023c072805d02a210ac00484b90b8a0c3c25b80a3095a1d8417b82c1078e036c0f9834904720782010c0ab001e12e40518009055e003c00e800302de07dc18781fb0156039405180090042003409940219ae2059423e401d801e042c0fd80ab011e039402e828e801f0024014802d073e03cc692801d00de01d403c80a9097217140108187004e00f4062800f02260106184816901f5003e12d800e804300a400e80a900f201d4037802d01e60e7c692811300420624013803d018a0c2407d871b072641ba010c07905ce075c0bf836504e90076004804109721714014804304d2016401680f300be122c24280290086028483084b7095a038406884b900820e7c69282e7011e07ec004818506ca09741de84410856045c04b8021003a076420c80671c16210438a864309aa0cfc0fe805a80bf044402cc043005a07ec5bc80090009010e016804101e60e7c0148009008601645bc83290b89010e01680f3073e00a4021805981ce09f2021c029008200b407984ad073e07ec7f080430092015e86f80091ae20034617875d02ee41bc09e81650419010e17b80091ae200dc1ec4041805a03cc014839f1a4a002419291c906ea09740e1821b0ee60c2a016c009008601e402b8029008601e4037802d0006016404d825d00e201d40d484b9095a02a404781fb04d201740bb808100810166014804300ea01bc016800300be021401e81a900b1017e014804300f2017c17b80a900ea07ec2568c3d0152451415540718226010a02cc0770f09010e01480430142026c016800303f6002425684b709720164151848500e217141808021801200846e38e1903de0932038c0290086026c01680030142016415180e1097206a40048269043a0cc45c74059801207ec002804380860164416829b020a039c08880290436069402a827c80b302bc0218111097212dc256800900e2044425c821d042616645c74043805a000c0148043008e437c831857d0a96153c02c811519760a8c7f08b270572021c214821b0196343202cc029095a042c02390630a963f8413e80a507b21c7c17a4043897212dc256804300b202bc038c0090b8a10ac0c2830101d600340ea405987f6010e0fd8029011e017425c84ad005a010c88481f50012084c10e801505da0ae4065404383f600a425c84b7095a00b4187808f00ba002408185a5040e0bb4021911f01a602bc004842b057205ac03840438012040c047805d015e002417680590b4a10ac15c8043019205ac2bc85f281930324038c071039226d457582310371010e363800900860d3a081c21700921d346b88165085600340388aaf15662ac44cf8aa70cf6169c589404d83ca)) (q (ReplayFast.packedGroup 6 0x1d408480432252020400880230242109c0e281cf0aa6061c675817e8023002c0878019003a006c01480150021006e00580432252045c003800f2032042403784bb0966006400280090062006c7d4803d078222140df401b811e01bc007800904e207bc142822f145e06fc13c8d911b92066400d40118e8e083a003c019003a001400880070dfa02b405783bd0212031413180af008209fa003c009000a006400e80110086001c0058109004203ec0c68034804317148d0910b02fd001e0078043232600440508009000a171400c801d001601bc0848177004212c40408039000e00cc63b403985ce03ec1b28035818a0ef2003c00b0086006401084b1003a043c0079193001200140248301000d008600280090042008e17e8038804300240078005003a002c0848019097a008401180432326012401d889306ca04fc4458271006a21fa019ca4b085e304a005c019015d001e01980070015010e00c80ac806f003c1e790190229005e2e2839f006e005c68d4029830604e40ee8d8f1f7a079c79f401b94d229642c38a6a80330074002800f001210ac00d84bb0032406401483a1073a000401e80130e8e004c8d682cc807b00c41e082851502299c4c9807f14b900c604e80448053006c00c8109096600a437e8279007900a6004801b003204240bb84b3000a00c407c80288063002400d84bb0032042400790190152043c2598691003a0014021827908aa146c07680310d4e1a7c22982210292183c36f82a48063041c14280311f5a3e447e28fc71d3e3efc2b682dd016d006600d84bb096600740028011001e0024055808f013602848c98047009e1a441d08173000213b4025840d0d524404028851b01de106400c82e50509014602a871902e613640768d191a0e35b46be82e90175012e1d0804b050a0bc2027c005003a0044055809b0142003c8c980bd008f002408a82a30ab6047200dc4390035010e02383028037013c02180f3073e0074002800f097a008c849818904f2006c0988430809f00740218b7901e60e7c026c00f026a02aa021c439000a01340378109001201440e5800f2032043c03585c5003a01240278047008609e400083c1056a027467840438b8a146c07680571496010c1e0843680af401c7c881e31e9501461d086fd22722c9413c81f100a5013e007804d2032043c215801d000a00240248047007600041e08a4b013a0a9a023c00304e201b437981a68077042403a806f00d6002400285c5003a003c03d82790a3603b401d8a4b0252029c60981a10782011c21b403b81da146c01d82e51fdd013621c801101562b8c007801d19aa122400480ab000a171402480bd00970bc417280008093171401b8017050a3e4a023c2390b4e112c7aa402985161a843578b5d0852022c014818e808b0c9c4c88a6506da28e201dc5c500760a9c24c82ca808708e42d685ab062e2dd201dc2390162073200ec011001e00240284005802201e405580a10012007404a809b000a0edc00780bd00aa06940b34005802201e40558009001e464c002401d802201e466480790022003c05591930012001410e4011802201e484f801d015a023c008810f021201d4039801d009500de5e88a82804301e48d1818900de09e401b81d120aa155c2d08021094d00de03c91a30312003c849801b018a058c1994035863219fa019ceb31fd6119c7fe401d802201e484f801c8043003c13c81ec803b0044215810f022601e403a806f001e002400e83cb0b8a1aa420684b3097600dc01d818923460e9403d8033044a00d45d38020807710ac03c800f05ee00ec1ce8c63000233cc2388020807707e40078225174e2ab201bc079001210342e2800f079602a4215800d037607e41128ba7006e0aa42bb80dc806f28ec26180cc803b0044215810f0212044c03c807500de003c00e84b3097600dc0218189234601ec13c8077006600d40109019007500d60048034808705fc17b886f141e284c4c38a1900f636a201bc011003a02a408481bb02ee00dc0c4812b00ee00cc1c480b2806f004405481bb239e0074089800902fe046c0848177001a12ec259842b021e01e4007812b04f200dc01dc51b01da013a01bca8114ce050452e401d802202a489a8011022601e400e803b234600da01dc011001201e400e80d7001e12f40848113006e05dc03c800f031204ac13c80770a3603b400d801f1f8900de00480d7001e008c17b80f71f2500760088109015206ec0bb800d001e12f4089801d031204ac13c80770a3603b48498e5f1dfe04c41278f64803b003c00880a9021206ec0bb91cf001a044c03c800902fe008c00e851b01da3f147d6805907820ad200ec079001e09e40978d5a803706048494011815e02ac00e90df003a0024137801d003602ac2158011097612cc047800f0012061401b8a0f1426261c50d8a19142a05f439a8c0109ee1fd43f987e30d861f442a28a0d073a050c0078a13130e286427b808f16f244245058a11074e06dc1e0843f142e104c1f980ee806f006c00780ab232600442598009001a0bc46b88037164e01940418114803b02ac008803b0b724374008803b0b6a1abc350801b015612cc10981a500aa007402480430c2600f485482968077006c66d80ab002212cc10e821b008e069402a8045017e00ea022c047051100ee0d28055022a) (ReplayFast.packedGroup 5 0x810f0002001c004912300060e741cf80051206037c02a81a5001e002c03080ab0146124c23d82f7035602e2004c001021e02ac00380050002038c00490c701be000c02a81a50e321c4c00780a323b611ec17b86f9028a0d8c6724009800e0014000800300aa06941cf91b7237a0c0405580a305ee338a003c0010012001c00681370d520bb2003c007000a000406f80030e321c4c00780092302028c8ed86f90be9003603c800300aa069410d800b82220002003c079000a00040aa80aa8003001400181730002001c0ae400180061c4c38e8005001e0024006807500f2044c008808f014602a40059019000201f435b4011800a000c0b9815f001a044c03c807506ae01540d2817500220bdc0cd8307015a004c0dd851708560d62008c005070e003c004829f001a00141c3800302e6057c03c8357035a044c03c8003073a1c4c1cf871d001202b4009842b0a6a07a401286b6801b02ac0018007801e001a005c1a323320172003c08f170a0b0a001c005001e002c0068011000a002c04c809f000e000c04682a2800f002c002814f225200140058011000e028c04c809f00120a8c2b08dda8023001c00480050016028c35a82ae801700140049181000e048c12980aa800f0014003800b011a000c0a791288017001c0378005001e002c080814d029600fa005c007239e001c037800500ea00ac0058079001e0024008909f04a6159419e82088023001c037800500ea00ac0028387000e01e40078009021244a40a982730aa61594138866f16e20c0a005c113000f02bc0558005001e003400580ab000a026404f8007054644242ad84c0801702ac002800f001a001c00780ab232600140518099013e0024005820b0545001e00380050156028c00780090d5a062a003c0150156001408581af000e0a3c0a880050132042c7cf80a3023e027c0138111001e464c00882f7002d0046002811f013e0264013810b1f3e0444007919301460cac21c8010802b02ac002800b0146026404f800f21be003400482090545001e08580ab000a06bc08f828f00060c54034812502a23e7c088800f2326028c00a800700320ca435286b30382014a00cc0050156028c0079193002a001c004802d0659001e0018005001e00240b78ed902d6001c00bcb7115820a0200ac1ff21bd004609284bd01fa0bbc04985530aca0804017400d866a04d2005c00519b609dc06f804d015603c418a4007801a11f2002c005003a00640038175006e089c0574001800217140058ce31a36007c08c400b873e005c1e08a4a800f006400384b30016386472b400b800e12ec2598019003a0014004800b00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27261 : (runProg 6 (evenMask 217) (s27261,get4 s27261 0) p27261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h72 h76 h88 h90 h96 h100 h102 h103 h108 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s27261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,Z7672,(R u1 Z3 1)⟩,⟨Z999,Z5187,Z999,Z999⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨(R u63 Z2824 63),Z6828,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4212 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),Z5294,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2173 108),Z6159,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3050 127),Z7043,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4414 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1382,(R Z5477 u102 102),Z1382,Z1382⟩,⟨Z2366,Z6418,Z2366,Z2366⟩,⟨(R u63 Z3235 63),(R Z7212 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4726,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1534,(R Z5662 u96 96),Z1534,Z1534⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6706,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,(R Z7490 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3849,Z7731,(R u65 Z30 65)⟩,⟨Z1025,(R Z5208 u90 90),Z1025,Z1025⟩,⟨(R (R u103 Z2024 103) u111 111),Z6006,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2884,Z6853,Z2884,Z2884⟩⟩,⟨⟨(R u72 Z285 72),Z4262,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1236,Z5320,Z1236,Z1236⟩,⟨(R u108 Z2219 108),Z6219,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),(R Z7092 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4498,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1409,(R Z5528 u90 90),Z1409,Z1409⟩,⟨(R Z2400 u102 102),Z6494,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7247,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z914 u90 90),Z5076,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5739 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6740,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7519 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,Z7841,(R u65 Z64 65)⟩,⟨Z1074,(R Z5232 u90 90),Z1074,Z1074⟩,⟨Z2084,Z6058,Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6908,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4316 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,Z5356,Z1290,Z1290⟩,⟨Z2300,Z6282,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7128,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R Z4544 u96 96),Z691,Z691⟩,⟨Z1480,(R Z5570 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6554,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z7316 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z950,(R Z5111 u90 90),Z950,Z950⟩,⟨(R u36 Z1723 36),(R Z5812 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2696 u100 100),Z6763,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3639,(R Z7554 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4174,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1111 118),Z5255,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2142,Z6110,Z2142,Z2142⟩,⟨Z3002,Z6960,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z489 76),Z4362,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1306,(R Z5428 u90 90),Z1306,Z1306⟩,⟨Z2349,(R Z6350 u88 88),Z2349,Z2349⟩,⟨Z3209,Z7181,Z3209,Z3209⟩⟩,⟨⟨(R Z720 u80 80),Z4664,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1505,(R Z5607 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7401 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z976,(R Z5145 u96 96),Z976,Z976⟩,⟨(R u36 Z1824 36),Z5860,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 Z2781 118),(R Z6796 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3716,Z7636,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,Z7688,(R u1 Z18 1)⟩,⟨Z1006,(R Z5194 u90 90),Z1006,Z1006⟩,⟨Z1933,Z5959,Z1933,Z1933⟩,⟨(R u127 Z2841 127),Z6833,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1184,Z5300,Z1184,Z1184⟩,⟨(R u108 Z2177 108),Z6174,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3061 127),Z7057,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4428 u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1390,Z5503,Z1390,Z1390⟩,⟨Z2377,Z6438,Z2377,Z2377⟩,⟨(R u63 Z3242 63),Z7218,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5058,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5689,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2577 113),Z6716,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z7501 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7751,Z35⟩,⟨Z1038,(R Z5213 u102 102),Z1038,Z1038⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u111 111),Z6019,(R (R u103 (R Z2029 u71 71) 103) u111 111),(R (R u103 (R Z2029 u71 71) 103) u111 111)⟩,⟨(R u118 Z2896 118),Z6866,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u72 Z392 72),Z4286,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1259,(R Z5328 u90 90),Z1259,Z1259⟩,⟨(R u108 Z2269 108),Z6231,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3111 108),Z7104,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4510,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z6518,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z7262,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z925,Z5087,Z925,Z925⟩,⟨Z1629,(R Z5748 u96 96),Z1629,Z1629⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3591,(R Z7524 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R Z5236 u96 96),Z1078,Z1078⟩,⟨Z2108,Z6067,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6932 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4324,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,(R Z5370 u96 96),Z1294,Z1294⟩,⟨Z2326,Z6302,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R Z4552 u96 96),Z702,Z702⟩,⟨Z1492,(R Z5579 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6566,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7336,Z3320,Z3320⟩⟩,⟨⟨Z961,(R Z5116 u96 96),Z961,Z961⟩,⟨(R (R Z1761 u100 100) u102 102),Z5840,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2700,Z6775,Z2700,Z2700⟩,⟨Z3661,Z7567,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4182,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u118 Z1121 118),(R Z5262 u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2146,Z6126,Z2146,Z2146⟩,⟨(R Z3013 u90 90),Z6978,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4372 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1343,(R Z5432 u96 96),Z1343,Z1343⟩,⟨Z2353,(R Z6363 u88 88),Z2353,Z2353⟩,⟨Z3215,Z7190,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1510,Z5636,Z1510,Z1510⟩,⟨Z2541,Z6642,Z2541,Z2541⟩,⟨Z3451,Z7412,Z3451,Z3451⟩⟩,⟨⟨Z980,(R Z5160 u102 102),Z980,Z980⟩,⟨(R u36 Z1831 36),Z5875,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 Z2792 118),(R Z6802 u88 88),(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3733,Z7644,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,Z7696,(R u65 Z22 65)⟩,⟨Z1016,(R Z5199 u102 102),Z1016,Z1016⟩,⟨Z1942,(R Z5974 u88 88),Z1942,Z1942⟩,⟨(R u127 Z2850 127),Z6839,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z267,Z4244,Z267,Z267⟩,⟨Z1191,Z5308,Z1191,Z1191⟩,⟨Z2181,Z6190,Z2181,Z2181⟩,⟨Z3071,Z7071,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4454,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1395,(R (R Z5510 u90 90) u96 96),Z1395,Z1395⟩,⟨Z2384,Z6454,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7231,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z885,(R Z5064 u102 102),Z885,Z885⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5721 u96 96) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z6732,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7508 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7763,(R u1 Z40 1)⟩,⟨Z1048,Z5219,Z1048,Z1048⟩,⟨Z2044,Z6031,Z2044,Z2044⟩,⟨Z2912,Z6882,Z2912,Z2912⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4298,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1277,(R Z5336 u90 90),Z1277,Z1277⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6246,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3115,Z7109,Z3115,Z3115⟩⟩,⟨⟨Z669,(R Z4526 u96 96),Z669,Z669⟩,⟨Z1452,(R (R Z5540 u90 90) u96 96),Z1452,Z1452⟩,⟨Z2478,Z6530,Z2478,Z2478⟩,⟨(R u63 Z3271 63),Z7289,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z935,Z5098,Z935,Z935⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5798 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6751,Z2678,Z2678⟩,⟨Z3614,(R Z7530 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,(R Z4134 u90 90),Z88,Z88⟩,⟨Z1084,Z5243,Z1084,Z1084⟩,⟨Z2121,Z6086,Z2121,Z2121⟩,⟨Z2977,Z6939,Z2977,Z2977⟩⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨Z1298,Z5399,Z1298,Z1298⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7160,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4608 u102 102),Z706,Z706⟩,⟨Z1496,(R Z5584 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6579,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z7350,Z3327,Z3327⟩⟩,⟨⟨Z967,(R Z5129 u102 102),Z967,Z967⟩,⟨Z1785,Z5850,Z1785,Z1785⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6782,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3672,Z7585,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4192,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1130,(R Z5266 u96 96),Z1130,Z1130⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z6985,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4380 u90 90) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1355,Z5451,Z1355,Z1355⟩,⟨Z2358,(R Z6390 u88 88),Z2358,Z2358⟩,⟨(R u118 Z3220 118),Z7195,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4700,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1514,Z5648,Z1514,Z1514⟩,⟨(R u49 Z2549 49),Z6662,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7437,Z3460,Z3460⟩⟩,⟨⟨Z984,Z5174,Z984,Z984⟩,⟨(R (R u36 Z1843 36) u44 44),Z5903,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u118 Z2801 118),Z6817,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3758,Z7649,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,Z7714,(R u65 Z26 65)⟩,⟨Z1020,Z5204,Z1020,Z1020⟩,⟨(R u103 Z2004 103),Z5991,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2878,Z6847,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z275 72),Z4254,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1200,(R Z5313 u90 90),Z1200,Z1200⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),(R Z7085 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4470 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1401,(R Z5519 u90 90),Z1401,Z1401⟩,⟨Z2393,Z6478,Z2393,Z2393⟩,⟨(R u127 Z3256 127),Z7239,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z889,Z5070,Z889,Z889⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5735 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),Z6736,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,(R Z7513 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7791,(R u1 Z44 1)⟩,⟨Z1063,(R (R Z5226 u90 90) u102 102),Z1063,Z1063⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6042,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u113 Z2940 113),(R Z6903 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4306,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1285 u90 90),(R Z5341 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6266,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨Z683,(R Z4536 u96 96),Z683,Z683⟩,⟨Z1470,(R (R Z5557 u90 90) u102 102),Z1470,Z1470⟩,⟨(R u108 Z2497 108),Z6539,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3291 127),(R Z7307 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z940,(R Z5102 u90 90),Z940,Z940⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z6755,Z2688,Z2688⟩,⟨Z3618,(R Z7542 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4146 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1093,(R Z5247 u96 96),Z1093,Z1093⟩,⟨Z2134,Z6098,Z2134,Z2134⟩,⟨Z2990,(R Z6949 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),Z4354,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1302,(R (R Z5420 u90 90) u96 96),Z1302,Z1302⟩,⟨(R Z2344 u111 111),Z6335,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3200,Z7171,Z3200,Z3200⟩⟩,⟨⟨Z716,(R Z4618 u102 102),Z716,Z716⟩,⟨Z1501,(R Z5601 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z6591,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z7380,Z3372,Z3372⟩⟩,⟨⟨Z972,Z5137,Z972,Z972⟩,⟨(R Z1815 u100 100),Z5856,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3701,Z7627,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4200 u90 90),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1141,(R Z5281 u102 102),Z1141,Z1141⟩,⟨(R u108 Z2166 108),Z6147,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3025 63),(R Z7039 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4404 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1367,(R Z5460 u96 96),Z1367,Z1367⟩,⟨Z2362,Z6407,Z2362,Z2362⟩,⟨Z3226,(R Z7204 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z761 15),Z4716,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1518,(R Z5656 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2569 113),Z6690,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z7450,Z3489,Z3489⟩⟩,⟨⟨Z988,Z5180,Z988,Z988⟩,⟨(R Z1897 u39 39),Z5931,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6822,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3762,Z7657,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,Z7675,(R u1 Z6 1)⟩,⟨Z1000,Z5190,Z1000,Z1000⟩,⟨Z1928,Z5955,Z1928,Z1928⟩,⟨(R u127 Z2834 127),Z6829,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4218 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1179 u71 71) u88 88),Z5295,(R (R Z1179 u71 71) u88 88),(R (R Z1179 u71 71) u88 88)⟩,⟨(R u108 Z2174 108),Z6166,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3051 127),Z7044,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4416 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1387,(R Z5478 u102 102),Z1387,Z1387⟩,⟨Z2367,Z6422,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R Z7214 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4728,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1535,(R Z5676 u102 102),Z1535,Z1535⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6707,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3498,(R Z7494 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7734,(R u65 Z31 65)⟩,⟨Z1031,Z5209,Z1031,Z1031⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u111 111),Z6007,(R (R u103 (R Z2025 u71 71) 103) u111 111),(R (R u103 (R Z2025 u71 71) 103) u111 111)⟩,⟨(R Z2885 u54 54),Z6855,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u72 Z287 72),Z4266,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1247,Z5322,Z1247,Z1247⟩,⟨(R u108 Z2223 108),Z6222,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,(R Z7094 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),Z4500,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1412,(R Z5529 u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6495,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z7248,Z3264,Z3264⟩⟩,⟨⟨(R Z915 u90 90),(R Z5077 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1617,(R Z5740 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2636 113),Z6741,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7521 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7850,(R u65 Z65 65)⟩,⟨Z1075,(R Z5233 u90 90),Z1075,Z1075⟩,⟨Z2104,Z6062,Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6913,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,Z5361,Z1291,Z1291⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨(R u127 Z3152 127),Z7131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,(R Z4546 u96 96),Z693,Z693⟩,⟨Z1481,(R Z5571 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6555,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z7317 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z951,(R Z5112 u90 90),Z951,Z951⟩,⟨Z1737,(R Z5813 u102 102),Z1737,Z1737⟩,⟨(R Z2697 u100 100),(R Z6765 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3652,(R Z7556 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4176,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1112 118),Z5256,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2143,(R Z6114 u88 88),Z2143,Z2143⟩,⟨Z3003,Z6971,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z496 76),Z4364,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1307,(R Z5429 u90 90),Z1307,Z1307⟩,⟨Z2350,(R Z6354 u88 88),Z2350,Z2350⟩,⟨(R u118 Z3211 118),Z7184,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z721 u80 80),Z4676,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1506,(R Z5621 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7404 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z977,(R Z5146 u96 96),Z977,Z977⟩,⟨(R u36 Z1825 36),Z5861,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 Z2783 118),(R Z6797 u88 88),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3719,Z7640,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7690,(R u65 Z19 65)⟩,⟨Z1010,Z5195,Z1010,Z1010⟩,⟨Z1935,Z5962,Z1935,Z1935⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6835,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨(R u108 Z2178 108),(R Z6178 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3062 127),Z7058,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4434 u102 102),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1392,Z5504,Z1392,Z1392⟩,⟨Z2378,Z6439,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z7224,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5059 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5693,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2594,Z6720,Z2594,Z2594⟩,⟨Z3519,(R Z7502 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7755,(R u1 Z36 1)⟩,⟨Z1044,Z5215,Z1044,Z1044⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R u118 Z2897 118),Z6868,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),Z4290,(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88)⟩,⟨Z1260,(R (R Z5329 u90 90) u96 96),Z1260,Z1260⟩,⟨(R u108 Z2271 108),Z6234,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3112,Z7106,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),Z4512,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1440 76),(R (R Z5535 u90 90) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2475 u44 44),Z6519,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3268 63),Z7264,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z926,(R Z5088 u90 90),Z926,Z926⟩,⟨Z1630,(R Z5750 u96 96),Z1630,Z1630⟩,⟨(R u36 Z2666 36),Z6748,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3596,(R Z7525 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5238 u102 102),Z1079,Z1079⟩,⟨Z2109,Z6070,Z2109,Z2109⟩,⟨Z2961,Z6935,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),(R Z4326 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R Z5371 u96 96),Z1295,Z1295⟩,⟨Z2329,Z6306,Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7142,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,(R Z4598 u102 102),Z703,Z703⟩,⟨Z1493,(R Z5580 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6567,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7339,Z3324,Z3324⟩⟩,⟨⟨Z964,Z5124,Z964,Z964⟩,⟨(R Z1762 u100 100),Z5843,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2718 49),Z6776,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3665,Z7575,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4186,Z141,Z141⟩,⟨(R u118 Z1122 118),(R Z5263 u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2153,Z6127,Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z6979,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z512,(R Z4374 u90 90),Z512,Z512⟩,⟨Z1344,Z5436,Z1344,Z1344⟩,⟨Z2355,(R Z6366 u88 88),Z2355,Z2355⟩,⟨(R u118 Z3217 118),Z7191,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4690,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1511,Z5638,Z1511,Z1511⟩,⟨(R u49 Z2543 49),Z6650,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩,⟨⟨Z981,(R Z5161 u102 102),Z981,Z981⟩,⟨(R u36 Z1834 36),Z5879,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 Z2794 118),(R Z6803 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3735,Z7645,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7698,(R u65 Z23 65)⟩,⟨(R Z1017 u88 88),Z5201,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1946,Z5978,Z1946,Z1946⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6840,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩⟩,⟨⟨(R Z268 u8 8),Z4246,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,Z5309,Z1193,Z1193⟩,⟨Z2182,Z6194,Z2182,Z2182⟩,⟨Z3082,(R Z7082 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4458,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1396,(R Z5514 u90 90),Z1396,Z1396⟩,⟨Z2386,Z6455,Z2386,Z2386⟩,⟨(R u127 Z3252 127),Z7235,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z886,Z5066,Z886,Z886⟩,⟨Z1553,(R (R Z5722 u96 96) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3547,(R Z7509 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7765,(R u1 Z41 1)⟩,⟨Z1051,Z5220,Z1051,Z1051⟩,⟨(R u36 Z2047 36),Z6034,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2920 49),(R Z6887 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4300,Z406,Z406⟩,⟨Z1280,(R Z5337 u90 90),Z1280,Z1280⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6250,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3116 108),Z7111,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z671,(R Z4528 u96 96),Z671,Z671⟩,⟨Z1456,(R (R Z5541 u90 90) u96 96),Z1456,Z1456⟩,⟨(R Z2479 u44 44),Z6534,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3272 63),Z7291,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z936,Z5099,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6752,Z2680,Z2680⟩,⟨Z3615,(R Z7532 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4136 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1087,Z5244,Z1087,Z1087⟩,⟨Z2130,Z6087,Z2130,Z2130⟩,⟨Z2978,Z6942,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4346,Z478,Z478⟩,⟨Z1299,Z5415,Z1299,Z1299⟩,⟨Z2341,Z6322,Z2341,Z2341⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨Z707,(R Z4610 u102 102),Z707,Z707⟩,⟨Z1497,(R Z5586 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6586,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3335,Z7352,Z3335,Z3335⟩⟩,⟨⟨Z969,Z5134,Z969,Z969⟩,⟨(R u103 Z1808 103),Z5853,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6783,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3690,Z7587,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4194,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1132,(R Z5267 u96 96),Z1132,Z1132⟩,⟨(R u108 Z2163 108),Z6138,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4386 u90 90) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1356,(R (R Z5455 u96 96) u102 102),Z1356,Z1356⟩,⟨Z2359,(R Z6398 u88 88),Z2359,Z2359⟩,⟨(R u118 Z3221 118),Z7199,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4710,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1515,Z5649,Z1515,Z1515⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7441,Z3465,Z3465⟩⟩,⟨⟨Z985,Z5177,Z985,Z985⟩,⟨Z1871,Z5907,Z1871,Z1871⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6818,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3759,Z7651,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,Z7715,(R u65 Z27 65)⟩,⟨(R Z1021 u88 88),Z5205,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u103 Z2006 103),Z5994,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2880 u54 54),Z6848,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u72 Z276 72),Z4256,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1203 u8 8),Z5315,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R Z2214 u44 44),Z6206,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),(R Z7088 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4472 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1403,(R (R Z5521 u90 90) u96 96),Z1403,Z1403⟩,⟨(R Z2396 u102 102),Z6482,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3257 127),Z7241,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z911 u90 90),Z5071,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5736 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6737,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7514 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,Z7795,(R u1 Z45 1)⟩,⟨Z1070,(R Z5228 u90 90),Z1070,Z1070⟩,⟨(R u103 (R u72 Z2066 72) 103),(R Z6046 u88 88),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨(R u113 Z2943 113),Z6905,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4308,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z5343 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6270,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3127 63),Z7118,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R Z4538 u96 96),Z688,Z688⟩,⟨Z1471,(R Z5567 u90 90),Z1471,Z1471⟩,⟨(R (R Z2504 u80 80) u111 111),Z6542,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨(R u127 Z3292 127),(R Z7308 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z941,(R Z5103 u90 90),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6756,Z2691,Z2691⟩,⟨Z3619,(R Z7548 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4148 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,(R Z5249 u102 102),Z1108,Z1108⟩,⟨Z2135,Z6099,Z2135,Z2135⟩,⟨Z2991,(R Z6951 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z484,Z4356,Z484,Z484⟩,⟨Z1303,(R (R Z5422 u90 90) u102 102),Z1303,Z1303⟩,⟨(R Z2345 u111 111),Z6338,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3201 u54 54),(R Z7174 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z717,Z4654,Z717,Z717⟩,⟨Z1502,(R Z5602 u96 96),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6598,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,Z7387,Z3373,Z3373⟩⟩,⟨⟨Z973,(R (R Z5139 u96 96) u102 102),Z973,Z973⟩,⟨(R u36 Z1819 36),Z5857,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),Z6792,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3703,Z7631,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1142,(R Z5282 u102 102),Z1142,Z1142⟩,⟨Z2168,Z6154,Z2168,Z2168⟩,⟨(R u63 Z3037 63),Z7040,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4408 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,(R Z5461 u96 96),Z1369,Z1369⟩,⟨Z2363,Z6410,Z2363,Z2363⟩,⟨(R u63 Z3232 63),(R Z7205 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4718,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1519,(R Z5659 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2570 113),Z6691,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7458,Z3491,Z3491⟩⟩,⟨⟨Z989,Z5183,Z989,Z989⟩,⟨(R u103 Z1911 103),Z5939,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2806,Z6823,Z2806,Z2806⟩,⟨Z3763,Z7663,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7677,(R u1 Z9 1)⟩,⟨Z1004,Z5191,Z1004,Z1004⟩,⟨Z1929,Z5957,Z1929,Z1929⟩,⟨(R u127 Z2837 127),Z6830,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4226,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1180 u71 71) u88 88),Z5296,(R (R Z1180 u71 71) u88 88),(R (R Z1180 u71 71) u88 88)⟩,⟨(R u108 Z2175 108),Z6167,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3056 127),Z7050,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4418 u90 90),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨Z2368,Z6426,Z2368,Z2368⟩,⟨(R u63 Z3239 63),Z7215,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4730,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1536,(R Z5679 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2575 113),Z6713,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7498 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z7738,(R u65 Z32 65)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u111 111),Z6014,(R (R u103 (R Z2027 u71 71) 103) u111 111),(R (R u103 (R Z2027 u71 71) 103) u111 111)⟩,⟨(R u118 Z2886 118),Z6860,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4270 u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1248,Z5324,Z1248,Z1248⟩,⟨(R u108 Z2224 108),Z6223,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z7096,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4502,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),(R Z5530 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6498,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7253,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z917,Z5081,Z917,Z917⟩,⟨Z1623,(R Z5741 u96 96),Z1623,Z1623⟩,⟨Z2647,Z6744,Z2647,Z2647⟩,⟨Z3579,(R Z7522 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5234 u90 90),Z1076,Z1076⟩,⟨Z2105,Z6063,Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6914,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4320,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R (R Z5364 u96 96) u102 102),Z1292,Z1292⟩,⟨Z2318,(R Z6294 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z7133,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R Z4548 u96 96),Z694,Z694⟩,⟨Z1482,(R Z5573 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z6558,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3316 u96 96),Z7321,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z952,(R Z5113 u90 90),Z952,Z952⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5814 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2698 u100 100),Z6767,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3654,(R Z7561 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4178,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,(R (R Z5259 u96 96) u102 102),Z1119,Z1119⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨Z3008,Z6972,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z498 76),Z4366,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1308,(R Z5430 u90 90),Z1308,Z1308⟩,⟨Z2351,(R Z6358 u88 88),Z2351,Z2351⟩,⟨(R u118 Z3212 118),Z7185,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z723 u80 80),Z4678,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1507,(R Z5623 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6626,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z7407 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z978,(R Z5147 u96 96),Z978,Z978⟩,⟨(R u36 Z1828 36),Z5863,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 Z2788 118),(R Z6799 u88 88),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3721,Z7642,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7691,(R u65 Z20 65)⟩,⟨Z1011,Z5196,Z1011,Z1011⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,⟨(R u127 Z2847 127),Z6836,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5304,Z1187,Z1187⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨(R u127 Z3063 127),Z7062,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4448,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1393,Z5506,Z1393,Z1393⟩,⟨Z2380,Z6446,Z2380,Z2380⟩,⟨(R u127 Z3248 127),Z7226,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5060,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5694,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z6727,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7503 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7756,(R u1 Z38 1)⟩,⟨Z1045,Z5216,Z1045,Z1045⟩,⟨(R u36 Z2041 36),Z6027,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u118 Z2899 118),Z6878,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),Z4292,(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88)⟩,⟨Z1273,(R Z5333 u90 90),Z1273,Z1273⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6238 u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3113 108),Z7107,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4518 u96 96) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5538 u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),Z6522,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3269 63),Z7275,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z927,Z5090,Z927,Z927⟩,⟨Z1631,(R Z5796 u102 102),Z1631,Z1631⟩,⟨(R u36 Z2667 36),Z6749,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3602,(R Z7527 u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1081,Z5240,Z1081,Z1081⟩,⟨Z2110,Z6078,Z2110,Z2110⟩,⟨Z2965,Z6936,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),(R Z4328 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,(R Z5372 u96 96),Z1296,Z1296⟩,⟨Z2330,Z6310,Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z7144,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,(R Z4602 u102 102),Z704,Z704⟩,⟨Z1494,(R Z5581 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6570,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩,⟨⟨Z965,Z5125,Z965,Z965⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6778,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3666,Z7577,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4188,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1123 u88 88),(R Z5264 u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R Z3015 u90 90),Z6982,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4376 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1345,Z5441,Z1345,Z1345⟩,⟨Z2356,(R Z6374 u88 88),Z2356,Z2356⟩,⟨(R u118 Z3218 118),Z7192,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4694,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1512,Z5639,Z1512,Z1512⟩,⟨(R u49 Z2544 49),Z6658,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7434,Z3456,Z3456⟩⟩,⟨⟨Z982,(R Z5164 u102 102),Z982,Z982⟩,⟨(R u36 Z1837 36),Z5883,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 Z2797 118),(R Z6805 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3739,Z7646,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7702,(R u65 Z24 65)⟩,⟨(R Z1018 u88 88),Z5202,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1948 u54 54),Z5982,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2859,Z6841,Z2859,Z2859⟩⟩,⟨⟨(R Z270 u8 8),Z4248,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1195,Z5310,Z1195,Z1195⟩,⟨Z2187,Z6195,Z2187,Z2187⟩,⟨Z3086,(R Z7083 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4460,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1398,(R Z5517 u90 90),Z1398,Z1398⟩,⟨Z2387,Z6458,Z2387,Z2387⟩,⟨(R u127 Z3253 127),Z7237,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z887,Z5068,Z887,Z887⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5723 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6734 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3553,(R Z7511 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7767,(R u1 Z42 1)⟩,⟨Z1053,(R Z5222 u90 90),Z1053,Z1053⟩,⟨(R (R Z2054 u8 8) u39 39),Z6035,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u49 Z2921 49),Z6890,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z5338 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2280 108),Z6254,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3117 108),Z7112,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z676,(R Z4532 u96 96),Z676,Z676⟩,⟨Z1464,(R (R Z5552 u90 90) u102 102),Z1464,Z1464⟩,⟨(R u108 Z2491 108),Z6535,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3273 63),(R Z7293 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z938,Z5100,Z938,Z938⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2682,Z6753,Z2682,Z2682⟩,⟨Z3616,(R Z7533 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1088,Z5245,Z1088,Z1088⟩,⟨Z2131,Z6090,Z2131,Z2131⟩,⟨Z2987,Z6943,Z2987,Z2987⟩⟩,⟨⟨(R Z480 u12 12),Z4348,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1300,(R Z5418 u90 90),Z1300,Z1300⟩,⟨(R Z2342 u111 111),Z6326,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3196,Z7167,Z3196,Z3196⟩⟩,⟨⟨Z714,(R Z4612 u102 102),Z714,Z714⟩,⟨Z1499,Z5591,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6587,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7356,Z3352,Z3352⟩⟩,⟨⟨Z970,Z5135,Z970,Z970⟩,⟨(R u103 Z1809 103),Z5854,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6784,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3697,Z7593,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4196,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1133,(R Z5278 u102 102),Z1133,Z1133⟩,⟨(R u108 Z2164 108),Z6142,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3023 63),Z6989,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4400 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1364,(R Z5457 u96 96),Z1364,Z1364⟩,⟨Z2360,Z6402,Z2360,Z2360⟩,⟨Z3222,(R Z7202 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z752 79),Z4712,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1516,Z5650,Z1516,Z1516⟩,⟨(R u49 Z2551 49),Z6670,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z7443,Z3467,Z3467⟩⟩,⟨⟨Z986,Z5178,Z986,Z986⟩,⟨(R Z1893 u39 39),Z5911,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6819,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3760,Z7653,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7720,(R u65 Z28 65)⟩,⟨(R Z1022 u88 88),Z5206,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u103 Z2009 103),Z5998,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2882 u54 54),Z6849,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z281,(R Z4258 u90 90),Z281,Z281⟩,⟨(R Z1205 u8 8),(R Z5316 u96 96),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 Z2217 108),Z6210,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3097 u44 44),(R Z7089 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4478 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1405,(R (R Z5523 u90 90) u102 102),Z1405,Z1405⟩,⟨(R Z2398 u102 102),Z6483,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),Z7244,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z912 u90 90),Z5072,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5737 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6738,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R Z7515 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,Z7837,(R u65 Z62 65)⟩,⟨Z1071,(R Z5229 u90 90),Z1071,Z1071⟩,⟨(R u72 Z2076 72),Z6050,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2946 113),Z6906,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5345,Z1287,Z1287⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6278,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3128 63),Z7125,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R Z4540 u96 96),Z689,Z689⟩,⟨Z1478,(R Z5568 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6546,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),(R Z7309 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z948,(R (R Z5104 u90 90) u96 96),Z948,Z948⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),Z6760,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3620,(R Z7549 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4154 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1109 118),Z5251,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2136,Z6102,Z2136,Z2136⟩,⟨Z2992,(R Z6952 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z485 u12 12),Z4358,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1304,(R Z5424 u90 90),Z1304,Z1304⟩,⟨(R Z2347 u111 111),Z6339,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3203 u54 54),Z7176,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z718 u80 80),Z4658,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1503,(R Z5604 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6599,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7392,Z3375,Z3375⟩⟩,⟨⟨Z974,(R Z5141 u96 96),Z974,Z974⟩,⟨(R u36 Z1821 36),Z5858,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),(R Z6794 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3704,Z7633,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z5283 u102 102),Z1168,Z1168⟩,⟨Z2170,Z6155,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z7041,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R Z5462 u96 96),Z1375,Z1375⟩,⟨Z2364,Z6411,Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z7208 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1520,(R Z5660 u96 96),Z1520,Z1520⟩,⟨(R u113 Z2571 113),Z6698,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3493,Z7471,Z3493,Z3493⟩⟩,⟨⟨Z990,Z5184,Z990,Z990⟩,⟨(R u103 Z1912 103),Z5943,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u63 Z2815 63),Z6825,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7667,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3794,Z7682,(R u1 Z12 1)⟩,⟨Z1005,Z5193,Z1005,Z1005⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6832,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1183,Z5299,Z1183,Z1183⟩,⟨(R u108 Z2176 108),Z6170,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3057 127),Z7052,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4426 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1389,Z5491,Z1389,Z1389⟩,⟨Z2375,Z6434,Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z7216,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5057,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1546,Z5688,Z1546,Z1546⟩,⟨(R u113 Z2576 113),Z6714,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3501,(R Z7500 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7740,(R u65 Z34 65)⟩,⟨Z1037,(R Z5211 u96 96),Z1037,Z1037⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u111 111),Z6018,(R (R u103 (R Z2028 u71 71) 103) u111 111),(R (R u103 (R Z2028 u71 71) 103) u111 111)⟩,⟨(R u118 Z2888 118),Z6862,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4272 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1256,(R Z5327 u90 90),Z1256,Z1256⟩,⟨(R Z2241 u111 111),Z6230,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u108 Z3109 108),Z7098,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1429,(R Z5531 u90 90),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6510,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7254,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z922,Z5086,Z922,Z922⟩,⟨Z1628,(R Z5747 u96 96),Z1628,Z1628⟩,⟨(R u36 Z2664 36),Z6745,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3589,(R Z7523 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6916,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4322,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,(R Z5366 u96 96),Z1293,Z1293⟩,⟨Z2319,Z6298,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R Z4550 u96 96),Z695,Z695⟩,⟨Z1490,(R Z5574 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6559,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨Z960,(R Z5114 u90 90),Z960,Z960⟩,⟨(R (R Z1760 u100 100) u102 102),Z5839,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),Z6768,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3656,(R Z7563 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1120 118),(R Z5261 u96 96),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2145,Z6122,Z2145,Z2145⟩,⟨Z3012,Z6974,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z500 76),Z4368,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨Z2352,(R Z6362 u88 88),Z2352,Z2352⟩,⟨(R u118 Z3214 118),(R Z7188 u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1508,Z5634,Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z6627,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7408 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z979,(R Z5158 u102 102),Z979,Z979⟩,⟨(R u36 Z1830 36),Z5869,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 Z2790 118),(R Z6800 u88 88),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3722,Z7643,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7694,(R u65 Z21 65)⟩,⟨Z1012,(R Z5197 u96 96),Z1012,Z1012⟩,⟨Z1939,Z5970,Z1939,Z1939⟩,⟨(R u127 (R u103 Z2849 103) 127),Z6838,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨Z1189,Z5307,Z1189,Z1189⟩,⟨Z2180,Z6186,Z2180,Z2180⟩,⟨Z3068,Z7067,Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4450,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,(R Z5509 u90 90),Z1394,Z1394⟩,⟨Z2381,Z6450,Z2381,Z2381⟩,⟨(R u127 Z3249 127),Z7227,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z864,(R Z5062 u96 96),Z864,Z864⟩,⟨(R Z1550 u96 96),(R (R Z5720 u96 96) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2598 49),Z6731,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,(R Z7505 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7758,(R u1 Z39 1)⟩,⟨Z1046,Z5218,Z1046,Z1046⟩,⟨(R u36 Z2042 36),Z6030,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2910 u88 88),Z6880,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),Z4294,(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88)⟩,⟨Z1274,(R Z5334 u90 90),Z1274,Z1274⟩,⟨(R u108 Z2274 108),Z6242,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),Z7108,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4520 u96 96) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,(R (R Z5539 u90 90) u96 96),Z1447,Z1447⟩,⟨(R Z2477 u44 44),Z6523,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3270 63),Z7287,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z934,(R Z5091 u96 96),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5797 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,(R Z6750 u88 88),Z2669,Z2669⟩,⟨Z3613,(R Z7528 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨Z2115,Z6079,Z2115,Z2115⟩,⟨Z2966,Z6937,Z2966,Z2966⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z455,Z455⟩,⟨Z1297,Z5398,Z1297,Z1297⟩,⟨Z2338,Z6311,Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R Z4606 u102 102),Z705,Z705⟩,⟨Z1495,(R Z5582 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6574,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨Z966,(R Z5127 u96 96),Z966,Z966⟩,⟨(R u36 Z1773 36),Z5848,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6779 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3668,Z7584,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4190,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1129,(R Z5265 u96 96),Z1129,Z1129⟩,⟨Z2155,Z6131,Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z6983,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4378 u90 90) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1350,Z5447,Z1350,Z1350⟩,⟨Z2357,(R Z6387 u88 88),Z2357,Z2357⟩,⟨Z3219,Z7193,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,Z5643,Z1513,Z1513⟩,⟨(R u49 Z2545 49),Z6659,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7435,Z3458,Z3458⟩⟩,⟨⟨Z983,Z5173,Z983,Z983⟩,⟨(R (R u36 Z1840 36) u44 44),Z5895,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6814,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3756,Z7648,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,Z7706,(R u65 Z25 65)⟩,⟨(R Z1019 u88 88),Z5203,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z1950 u54 54),Z5990,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2877,Z6845,Z2877,Z2877⟩⟩,⟨⟨Z272,Z4250,Z272,Z272⟩,⟨Z1197,Z5312,Z1197,Z1197⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z7084 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1399,(R Z5518 u90 90),Z1399,Z1399⟩,⟨Z2390,Z6470,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z7238,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z888,Z5069,Z888,Z888⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5734 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),Z6735,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3555,(R Z7512 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7779,(R u1 Z43 1)⟩,⟨Z1057,(R (R Z5224 u90 90) u96 96),Z1057,Z1057⟩,⟨(R u103 Z2064 103),Z6038,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2932 49),Z6902,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4304,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R Z5339 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6255,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3119,Z7115,Z3119,Z3119⟩⟩,⟨⟨Z677,(R Z4534 u96 96),Z677,Z677⟩,⟨Z1465,(R (R Z5555 u90 90) u102 102),Z1465,Z1465⟩,⟨(R u108 Z2492 108),Z6538,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3274 63),Z7296,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z939,Z5101,Z939,Z939⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5805 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z6754,Z2684,Z2684⟩,⟨Z3617,(R Z7536 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1090,Z5246,Z1090,Z1090⟩,⟨Z2133,Z6091,Z2133,Z2133⟩,⟨Z2989,(R Z6948 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R Z481 u12 12),Z4350,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1301,(R Z5419 u90 90),Z1301,Z1301⟩,⟨(R Z2343 u111 111),Z6334,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R Z3199 u54 54),Z7169,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z715,(R Z4614 u102 102),Z715,Z715⟩,⟨Z1500,(R (R Z5599 u96 96) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6590,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7361,Z3357,Z3357⟩⟩,⟨⟨Z971,Z5136,Z971,Z971⟩,⟨(R u103 Z1810 103),Z5855,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2738 113),Z6789,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3699,Z7604,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4198 u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1135,(R Z5280 u102 102),Z1135,Z1135⟩,⟨(R u108 Z2165 108),Z6146,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3024 63),Z6991,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4402 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1366,(R Z5458 u96 96),Z1366,Z1366⟩,⟨Z2361,Z6406,Z2361,Z2361⟩,⟨(R u118 Z3223 118),(R Z7203 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),Z4714,(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111)⟩,⟨Z1517,(R (R Z5654 u96 96) u102 102),Z1517,Z1517⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6671,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3488,Z7444,Z3488,Z3488⟩⟩,⟨⟨Z987,Z5179,Z987,Z987⟩,⟨Z1896,Z5915,Z1896,Z1896⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6820,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3761,Z7654,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,Z7729,(R u65 Z29 65)⟩,⟨Z1023,Z5207,Z1023,Z1023⟩,⟨(R u103 Z2015 103),Z6002,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2883 u54 54),Z6852,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4260 u90 90),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1235,(R Z5318 u102 102),Z1235,Z1235⟩,⟨(R u108 Z2218 108),Z6218,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),(R Z7091 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4486,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1407,(R Z5525 u90 90),Z1407,Z1407⟩,⟨(R Z2399 u102 102),Z6490,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3261 127),Z7245,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z913,(R Z5074 u90 90),Z913,Z913⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5738 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6739,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7518 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7839,(R u65 Z63 65)⟩,⟨Z1072,(R Z5231 u90 90),Z1072,Z1072⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6907,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4314 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,Z5350,Z1289,Z1289⟩,⟨Z2295,Z6279,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7127,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4542 u96 96),Z690,Z690⟩,⟨Z1479,(R Z5569 u90 90),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6547,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R Z7313 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z949,(R Z5108 u90 90),Z949,Z949⟩,⟨Z1712,(R Z5811 u102 102),Z1712,Z1712⟩,⟨Z2695,Z6761,Z2695,Z2695⟩,⟨Z3637,(R Z7553 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4168,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z5254,Z1110,Z1110⟩,⟨Z2141,Z6106,Z2141,Z2141⟩,⟨Z2997,(R Z6955 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z486 76),Z4360,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1305,(R Z5427 u90 90),Z1305,Z1305⟩,⟨Z2348,Z6346,Z2348,Z2348⟩,⟨(R u118 Z3208 118),Z7177,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z719 u80 80),Z4660,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1504,(R Z5606 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6614,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7400 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z975,(R Z5144 u96 96),Z975,Z975⟩,⟨(R u36 Z1822 36),Z5859,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R Z6795 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3706,Z7634,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4210 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u71 71) u88 88),(R Z5284 u102 102),(R (R Z1176 u71 71) u88 88),(R (R Z1176 u71 71) u88 88)⟩,⟨Z2172,Z6158,Z2172,Z2172⟩,⟨(R u127 Z3049 127),Z7042,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4412 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,(R Z5463 u96 96),Z1381,Z1381⟩,⟨Z2365,Z6414,Z2365,Z2365⟩,⟨(R u63 Z3234 63),(R Z7211 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4724,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1526,(R Z5661 u96 96),Z1526,Z1526⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6699,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,(R Z7489 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z998,Z5186,Z998,Z998⟩,⟨(R Z1922 u102 102),Z5951,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2821 63),Z6826,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3765,Z7670,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27261 ok27261)
