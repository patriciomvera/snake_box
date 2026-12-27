import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s38768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 108864469598278) (lf 57349)) (node (lf 121506840682645) (lf 927847087293972544) (lf 1062939679261524004) (lf 121506840682645)) (node (lf 106115288604825) (lf 11274911784) (lf 106115288604825) (lf 106115288604825)) (node (lf 51133398229021) (lf 9150666042126304673878) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 84122371432583) (lf 3375389) (lf 6789149491433807593480) (lf 84122371432583)) (node (lf 1400995) (lf 136349106503696) (lf 8707709980683172020280) (lf 1400995)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 882810539720867852) (lf 1892515) (lf 1892515))) (node (node (lf 13892722831) (lf 3391821) (lf 846753702739410956) (lf 13892722831)) (node (lf 10994736881380318601250) (lf 105563317338136) (lf 1062964968028962898) (lf 10994736881380318601250)) (node (lf 59929625501773) (lf 9150449847353957941294) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788191944845590604) (lf 1004411579561197604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838921751) (lf 3359103) (lf 882786897804951572) (lf 5838921751)) (node (lf 1466533) (lf 9150593950447406153752) (lf 1466533) (lf 1466533)) (node (lf 46734814781461) (lf 8855446067257749012544) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072789) (lf 1004411580500721714) (lf 2072789) (lf 2072789)))) (node (node (node (lf 1204363) (lf 8658067569) (lf 1004423676739420234) (lf 1204363)) (node (lf 778273) (lf 1135020366734786638) (lf 882796791798988838) (lf 778273)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 115461539487826) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 6198790635083801870468) (lf 3211559) (lf 828737105206640648) (lf 6198790635083801870468)) (node (lf 88859811120685952419553314) (lf 963849490866470928) (lf 945857083797553208) (lf 88859811120685952419553314)) (node (lf 12027664488512300269574) (lf 116561118134336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933))) (node (node (lf 720655664502898824) (lf 3178841) (lf 945832894541742092) (lf 720655664502898824)) (node (lf 25841409253391) (lf 7084369463003828371480) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 7084387493895012302902) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1062972118612672548) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410057) (lf 1080943082922860560) (lf 747687703466000420) (lf 3825410057)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1117009263874179148) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 101160438980664) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 17248952545) (lf 1004423677276291154) (lf 9463472261)) (node (lf 1826967) (lf 684626313297985552) (lf 8707854085975643488294) (lf 1826967)) (node (lf 139101174472891) (lf 1080956277062467624) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 1004400582565707784) (lf 778331) (lf 778331))) (node (node (lf 11476885643) (lf 3408183) (lf 666609716033650700) (lf 11476885643)) (node (lf 31338833174565) (lf 9150548910053085855760) (lf 8707809062073997606972) (lf 31338833174565)) (node (lf 1663051) (lf 119860592590926) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1004410478975811604) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013756563) (lf 3514795) (lf 6789149498030877360148) (lf 12013756563)) (node (lf 7583834153) (lf 8855301930079440338968) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192721) (lf 9298113876334496874550) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 105014501179430) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3959660571) (lf 11275624488) (lf 6936804524210208047140) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 954848888547278876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967253) (lf 7896161339924160348238) (lf 8120967253) (lf 8120967253)) (node (lf 8255135803) (lf 891816086688284732) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 79187223900077411688054791) (lf 3522827) (lf 630578721601978376) (lf 79187223900077411688054791)) (node (lf 10805813393) (lf 7600815242275805528080) (lf 1062942977796407338) (lf 10805813393)) (node (lf 1564855) (lf 9150593959243499175976) (lf 1564855) (lf 1564855)) (node (lf 140752589668512) (lf 105012488110088) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 79174300680324) (lf 3522881) (lf 8707610877302113878028) (lf 79174300680324)) (node (lf 7046897705) (lf 9297861658262689251352) (lf 108858631127110) (lf 7046897705)) (node (lf 1053955576127045770) (lf 138553095848026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960235) (lf 1062930883168428052) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 3441009) (lf 7453313349478921994260) (lf 117108525670547)) (node (lf 12550856883) (lf 9298086838244058185752) (lf 12550856883) (lf 12550856883)) (node (lf 118211795902611) (lf 1008911876090331200) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990835) (lf 882810541734133802) (lf 1990835) (lf 1990835))) (node (node (lf 51129237020685) (lf 14362632278) (lf 882795692287361060) (lf 51129237020685)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 8265105231896812109908) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599021) (lf 945863686705791044) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 90119) (lf 2056439) (lf 1004418178912763974) (lf 90119)) (node (lf 103914386137229) (lf 1116998271643877440) (lf 6789203551122010554406) (lf 103914386137229)) (node (lf 9150449853405433495704) (lf 119858042454056) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 53332555767837) (lf 9298167939321234718810) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 10268778631) (lf 3359007) (lf 6789167505832317108232) (lf 10268778631)) (node (lf 1315106069458231330) (lf 7600842263873569800208) (lf 8117450199120411656248) (lf 1315106069458231330)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1004411577950584844) (lf 1990851) (lf 1990851))) (node (node (lf 13892706439) (lf 3457359) (lf 8117450174931155845132) (lf 13892706439)) (node (lf 129205167055019) (lf 117657945423896) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 1080959575597350958) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 105014366961700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14429659287) (lf 3473791) (lf 990873288056635412) (lf 14429659287)) (node (lf 1548473) (lf 92369446043676) (lf 1548473) (lf 1548473)) (node (lf 51132995510293) (lf 9298276011418640646208) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 1004418177570586674) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 7158066364012550996100) (lf 8658034785) (lf 1062960569982378058) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 1080980469741125716) (lf 8707745999584586399782) (lf 86441664369572614215221262)) (node (lf 9224227824150620029098) (lf 7084387486198430908456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 630578720997998600) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 2885787659) (lf 3309867) (lf 8707709954294892953608) (lf 2885787659)) (node (lf 96218610196615) (lf 7896134284241535614992) (lf 1062950674377801784) (lf 96218610196615)) (node (lf 14430101703) (lf 131954281152576) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 860278798225293332) (lf 15369543845) (lf 15369543845))) (node (node (lf 87970662154376) (lf 3391835) (lf 1062926485121990668) (lf 87970662154376)) (node (lf 855780147877691534) (lf 8855256894083166552088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770998050958) (lf 9150422830154240180278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 1004400584578973734) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520954912905) (lf 864780748853870616) (lf 8707610890496253411364) (lf 88520954912905)) (node (lf 93696104730989123407855654) (lf 6862972507520915324956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1080981565829988428) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147497) (lf 945860937456959544) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1062964973599031378) (lf 10000375941)) (node (lf 1318945) (lf 8855121781696298680336) (lf 7231952432688632627242) (lf 1318945)) (node (lf 12953559197) (lf 9150512894450206359592) (lf 12953559197) (lf 12953559197)) (node (lf 1827035) (lf 1004410478170505224) (lf 1827035) (lf 1827035))) (node (node (lf 1155085) (lf 3211577) (lf 6789140486433576091660) (lf 1155085)) (node (lf 2751782921) (lf 8855446040869469945872) (lf 891820483728162884) (lf 2751782921)) (node (lf 58829979639883) (lf 117661971955796) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820840) (lf 1004413777510744084) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3309923) (lf 747678907372978196) (lf 1220629)) (node (lf 1369155863667130408) (lf 954846689524023320) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1728595) (lf 9298239977124063477814) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 1004418176765280294) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537361547) (lf 864783498371137576) (lf 7748461263454904713252) (lf 10537361547)) (node (lf 66524816023607) (lf 1080949679992700956) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549291054145634328) (lf 8043744299713359953998) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980598971) (lf 990895278490615868) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 6936642379230459625480) (lf 13355786375)) (node (lf 12953329817) (lf 9150341744470226436112) (lf 882803388868755506) (lf 12953329817)) (node (lf 4362543137) (lf 100067235512366) (lf 4362543137) (lf 4362543137)) (node (lf 876647) (lf 1062972116733624328) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3227973) (lf 8707628891700623392780) (lf 1171471)) (node (lf 92919941079177) (lf 6862945483724127797272) (lf 111057654382666) (lf 92919941079177)) (node (lf 51132727140427) (lf 136355548954736) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943819) (lf 860280998322323492) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 3252619) (lf 828743702276407316) (lf 117108525703317)) (node (lf 16308986035) (lf 8855392002071987912728) (lf 16308986035) (lf 16308986035)) (node (lf 133605092909203) (lf 8265069192104676802624) (lf 133605092909203) (lf 133605092909203)) (node (lf 2040051) (lf 909832139498405930) (lf 2040051) (lf 2040051))) (node (node (lf 85837127663781805736280084) (lf 15033983072) (lf 8707745998485074772004) (lf 85837127663781805736280084)) (node (lf 106115288719529) (lf 8855401011470265925660) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 8265123246295321624660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 990899676537126980) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 108864469794886) (lf 1106053)) (node (lf 6936696433977169445004) (lf 117653516156963) (lf 7231952430489609371686) (lf 6936696433977169445004)) (node (lf 67624059232307) (lf 138549740404776) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718556749) (lf 122605479125012) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9731907717) (lf 3522847) (lf 7453286321284087955464) (lf 9731907717)) (node (lf 11342749829) (lf 9150368766067990708240) (lf 909828285167910968) (lf 11342749829)) (node (lf 11953940565910645915652) (lf 116560715481146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 122604942393356) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3211601) (lf 909804095912099852) (lf 44531361882121)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 9150539919346505515054) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1004418176631062564) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429642887) (lf 10939924496) (lf 8707854076080038838292) (lf 14429642887)) (node (lf 12684927125) (lf 100066027552796) (lf 12684927125) (lf 12684927125)) (node (lf 14295916741) (lf 1008919572671742028) (lf 14295916741) (lf 14295916741)) (node (lf 7986896951) (lf 1062954527366152242) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483101701) (lf 8657838145) (lf 120952655151184) (lf 2483101701)) (node (lf 1564833) (lf 1008926174237950042) (lf 8707773021182350671910) (lf 1564833)) (node (lf 1548349) (lf 7896071247040891846696) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 860277697908342792) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 5033517067) (lf 3326257) (lf 1062924286098538504) (lf 5033517067)) (node (lf 100617059360903) (lf 9150512881256066826256) (lf 882808888037507132) (lf 100617059360903)) (node (lf 14430036103) (lf 14227767372) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570207763) (lf 3277149) (lf 6936714443421567451156) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 8043618169236979400728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 8265006136212335362102) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 1004403883113906214) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 720660063086346376) (lf 1008889885857701912) (lf 765702101975515172) (lf 720660063086346376)) (node (lf 101717107859607) (lf 7084369465202851627036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 1080983764853276748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 101162049855544) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 122610311299164) (lf 13221666949)) (node (lf 6509830173) (lf 7084252365015470014480) (lf 7453367404769078444074) (lf 6509830173)) (node (lf 1135012671898730652) (lf 8855392010868080934952) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510321745) (lf 1004413776705437704) (lf 6510321745) (lf 6510321745))) (node (node (lf 9887797105876965343236) (lf 3506491) (lf 738667310071709708) (lf 9887797105876965343236)) (node (lf 57727112241161) (lf 85772107743256) (lf 8707773037675025088580) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 136353669906516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028456) (lf 1004418175557320724) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10182981046451145187346) (lf 3228009) (lf 6936741465019331723284) (lf 10182981046451145187346)) (node (lf 32439284424723) (lf 1080947480969445400) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 9298113878533520130106) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 91266445205542) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698111123) (lf 11678277678) (lf 7231970443788607258660) (lf 14698111123)) (node (lf 35737953443865) (lf 7896134290838605381660) (lf 35737953443865) (lf 35737953443865)) (node (lf 67626206978075) (lf 9298122896727891165262) (lf 67626206978075) (lf 67626206978075)) (node (lf 16846250171) (lf 891820491177246788) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355901063) (lf 3457297) (lf 8707529810309797806088) (lf 13355901063)) (node (lf 15101075617) (lf 105562780467216) (lf 945853785262669874) (lf 15101075617)) (node (lf 1153027620231151800) (lf 116559910174766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 860277698176778252) (lf 1892581) (lf 1892581))) (node (node (lf 3154239499) (lf 3162439) (lf 7453313345080875483148) (lf 3154239499)) (node (lf 101166412513444) (lf 7822176175558769311768) (lf 8707854105766852788298) (lf 101166412513444)) (node (lf 59928551710789) (lf 7822239238048180518958) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 860288694903832612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312389) (lf 3187075) (lf 7453331363877431509012) (lf 10537312389)) (node (lf 12685090995) (lf 8265105198911463276568) (lf 12685090995) (lf 12685090995)) (node (lf 8929206032956583854226) (lf 8855392024062220468288) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582629) (lf 1004423674591936554) (lf 16980582629) (lf 16980582629))) (node (node (lf 86322065875085) (lf 16644333688) (lf 990882084149657636) (lf 86322065875085)) (node (lf 136901614297257) (lf 9150566931048665137180) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 9150666041026793046100) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980353213) (lf 107759119622212) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1138823) (lf 1958079) (lf 111057050402890) (lf 1138823)) (node (lf 8117414155484147122316) (lf 954876381639639118) (lf 828753597881057318) (lf 8117414155484147122316)) (node (lf 67623924949035) (lf 7895990182247599030312) (lf 67623924949035) (lf 67623924949035)) (node (lf 105180088500219139439820828) (lf 105015709261880) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 92919001391241) (lf 3260709) (lf 7231952413996934955016) (lf 92919001391241)) (node (lf 30239724216359) (lf 8265006115321614434320) (lf 945857082321141816) (lf 30239724216359)) (node (lf 1026937276495052932) (lf 136351925076026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 1004423672578670604) (lf 7315693637) (lf 7315693637))) (node (node (lf 82209907356971112272592904) (lf 3195219) (lf 945832893065330700) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 7895990173451506008088) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 8265123225404600696878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 90166933577764) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797333) (lf 981874338628845584) (lf 6789149506826970382372) (lf 2214797333)) (node (lf 846777896962130068) (lf 113260167282716) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510330671253) (lf 963886874261880908) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 882806688410271800) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 17249050817) (lf 14966128720) (lf 4630618117)) (node (lf 1564827) (lf 5756068777307456864272) (lf 1062940778772955174) (lf 1564827)) (node (lf 68723839311901) (lf 927833887450169384) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 1004393985495842824) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11476770955) (lf 3277107) (lf 6051198665889813790732) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 9298113855443775946768) (lf 909830485801779260) (lf 8486322021408760414342)) (node (lf 1622212) (lf 16107044940) (lf 1622212) (lf 1622212)) (node (lf 16040911015) (lf 860290892853379092) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3408225) (lf 7748371182666264117268) (lf 12013707411)) (node (lf 4362461201) (lf 7822284261949826400280) (lf 4362461201) (lf 4362461201)) (node (lf 62127843434513) (lf 1080963973643862070) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 891817740720455718) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 828750302635262088) (lf 10940022812) (lf 8707628904894762926116) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 8264979100320919928860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 1135030259721961548) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 1062972119954849848) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 129749620686943) (lf 4764803079)) (node (lf 4362346513) (lf 92368640737296) (lf 909820588586516522) (lf 4362346513)) (node (lf 516151) (lf 8265105207707556298792) (lf 516151) (lf 516151)) (node (lf 140752589668572) (lf 945830694914506760) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720907) (lf 3375425) (lf 8707601870102859120652) (lf 86321394720907)) (node (lf 31338833158153) (lf 7822122132363240767512) (lf 1062957271447371844) (lf 31338833158153)) (node (lf 129206509461643) (lf 136353804124246) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 105013293416468) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321931657363) (lf 3195245) (lf 801722104512135188) (lf 86321931657363)) (node (lf 11289668611578869858322) (lf 8043708241229526974488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020455122562727954) (lf 9150666026733141884986) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 860285396771553322) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 12886237248) (lf 8117414159328276348964) (lf 1286173)) (node (lf 11511056563710617518104) (lf 9150512887853136592924) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510733439179) (lf 8855446074954330406990) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 1004413780731969604) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 9740061023700435124228) (lf 3277077) (lf 7231862342004387381256) (lf 9740061023700435124228)) (node (lf 352291) (lf 117657408552976) (lf 846777890384609336) (lf 352291)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 860280996711710732) (lf 1876131) (lf 1876131))) (node (node (lf 5301985295) (lf 3162443) (lf 828739304229896204) (lf 5301985295)) (node (lf 1400875) (lf 9150341748868272947224) (lf 120953259130960) (lf 1400875)) (node (lf 59928551710733) (lf 7822284274044454305838) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 1004406082002976804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 3416479) (lf 846758100785922068) (lf 1237015)) (node (lf 12685041829) (lf 8265123213309972791320) (lf 12685041829) (lf 12685041829)) (node (lf 5704933445) (lf 8265105220901695832128) (lf 5704933445) (lf 5704933445)) (node (lf 2040037) (lf 882803389875388466) (lf 2040037) (lf 2040037))) (node (node (lf 121506572230797) (lf 1008901984982138926) (lf 945846088681275428) (lf 121506572230797)) (node (lf 16711688377) (lf 95668786282536) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294605) (lf 9298140915524447191126) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 1062972120760156228) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 108858027147334) (lf 90117)) (node (lf 103914654638221) (lf 954868679756505152) (lf 7231889380094826070054) (lf 103914654638221)) (node (lf 136902151184553) (lf 113260972589096) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 9298239994716249522262) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 92918464454791) (lf 3391773) (lf 6936723444023752441864) (lf 92918464454791)) (node (lf 1466531) (lf 138548129792016) (lf 7453367412465659838520) (lf 1466531)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 882782499154460684) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3359055) (lf 8707709956493916209164) (lf 11745222795)) (node (lf 10994736874783047434250) (lf 10201169944) (lf 1062970465587101788) (lf 10994736874783047434250)) (node (lf 51132727140365) (lf 9298023799943902789678) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314358860) (lf 909832139095752740) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10268893331) (lf 3383707) (lf 8707745989688981749780) (lf 10268893331)) (node (lf 1466517) (lf 9298167903037351002136) (lf 1466517) (lf 1466517)) (node (lf 6241820741) (lf 9150593972437638709312) (lf 6241820741) (lf 6241820741)) (node (lf 1876181) (lf 909832140035276850) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 111063493050442) (lf 1335435)) (node (lf 221207) (lf 963886879429279828) (lf 7748515307749944885286) (lf 221207)) (node (lf 103916399583387) (lf 8264961092519480180776) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766869) (lf 14966128703) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1138699) (lf 3227943) (lf 8707691939896383438856) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1008885487811264528) (lf 8707809059874974351416) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 117660629778496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676901) (lf 1062972117002059788) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724123619464) (lf 3211609) (lf 8707809035685718540300) (lf 79724123619464)) (node (lf 61026049810471) (lf 7822239225953552613400) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 837769591349788726) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 860280998456541222) (lf 16175194319) (lf 16175194319))) (node (node (lf 84626873552489231146975240) (lf 1134996725959720976) (lf 7748380198661611896868) (lf 84626873552489231146975240)) (node (lf 65424767508519) (lf 131951865233436) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151175) (lf 1135023662652096588) (lf 5839151175) (lf 5839151175)) (node (lf 16577781943) (lf 105015709139000) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 17248952513) (lf 115461539561554) (lf 10000343173)) (node (lf 1564815) (lf 7600743184681767469072) (lf 1062940778773151782) (lf 1564815)) (node (lf 12685107357) (lf 1116985074618302504) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 860288693024784392) (lf 778327) (lf 778327))) (node (node (lf 13624369291) (lf 3424567) (lf 666609717644263436) (lf 13624369291)) (node (lf 22542605918217) (lf 9298122862643030704144) (lf 990895279094595644) (lf 22542605918217)) (node (lf 50033081294923) (lf 123159127523406) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 891817739512496148) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3539297) (lf 6936723450620822208532) (lf 14161240211)) (node (lf 7583637521) (lf 9150449835259330035736) (lf 7583637521) (lf 7583637521)) (node (lf 12396716473473078771788) (lf 8265105215404137693238) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140753663541484) (lf 91265841102886) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6107144219) (lf 11274838056) (lf 7231952429390097743908) (lf 6107144219)) (node (lf 1515577) (lf 963856087936237596) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 8043735292514105196622) (lf 6510256153) (lf 6510256153)) (node (lf 16980599027) (lf 1004411581171810364) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 8707493781512778776584) (lf 9597689991)) (node (lf 12953329821) (lf 8043537100045640073232) (lf 7231952437086679138354) (lf 12953329821)) (node (lf 1564847) (lf 9298167911833444024360) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 122604674154504) (lf 843877) (lf 843877))) (node (node (lf 85771571798154) (lf 3547567) (lf 7231889365801174908940) (lf 85771571798154)) (node (lf 7046766601) (lf 92369177608216) (lf 1062958370958999622) (lf 7046766601)) (node (lf 1053962173196812426) (lf 131956428636256) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846266603) (lf 1062972117538930708) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408787) (lf 3457393) (lf 828743700665794580) (lf 14295408787)) (node (lf 12282388627) (lf 7896161310237346398232) (lf 12282388627) (lf 12282388627)) (node (lf 133605361361107) (lf 1080969471202000960) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 1004410480452206634) (lf 16309182643) (lf 16309182643))) (node (node (lf 51131384569877) (lf 14362894422) (lf 7748515306650433257508) (lf 51131384569877)) (node (lf 12416639145) (lf 9298113862040845713436) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 8855401042256591503444) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599005) (lf 945863680263340100) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 155655) (lf 2056431) (lf 990900782491205702) (lf 155655)) (node (lf 121506572181645) (lf 1135012667535679552) (lf 7231925408891845099558) (lf 121506572181645)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 9298276025712291807322) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 11342520455) (lf 3408159) (lf 765686708812726280) (lf 11342520455)) (node (lf 10773348921001831055364) (lf 7895990169053459496976) (lf 882806689014251576) (lf 10773348921001831055364)) (node (lf 11953940565911115702338) (lf 138550679928886) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990819) (lf 909832137485139980) (lf 1990819) (lf 1990819))) (node (node (lf 13892968591) (lf 3490127) (lf 882782499758440460) (lf 13892968591)) (node (lf 129204361715851) (lf 119856968712216) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551661581) (lf 8265069182209072152622) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 90166329475108) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12282159251) (lf 3506559) (lf 81370840432660) (lf 12282159251)) (node (lf 12416491669) (lf 8043537106642709839900) (lf 12416491669) (lf 12416491669)) (node (lf 121510330785989) (lf 954876376337989708) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 1004423675128807474) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 8658034753) (lf 1062972121162809418) (lf 1089541)) (node (lf 1319067) (lf 1008923975214694486) (lf 891803991053746214) (lf 1319067)) (node (lf 9224227824150620029082) (lf 8264979106917989695528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 1004379691844468744) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 5033271307) (lf 3178801) (lf 882780299124572168) (lf 5033271307)) (node (lf 127005338443943) (lf 8043708236831480463376) (lf 7305793462074738245692) (lf 127005338443943)) (node (lf 15503843527) (lf 136352327729216) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 1004393986301149204) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3490139) (lf 6125057704176870785044) (lf 1204243)) (node (lf 1071961176664260774) (lf 9150404799263056248856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978770998018190) (lf 864791189114060854) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 828753595129593894) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094446217) (lf 927831143637172248) (lf 6789167521225479897124) (lf 101715094446217)) (node (lf 93696104730989123407855638) (lf 7084333436405832597532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1117010363385823308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 1004418177973239864) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1062964968028889170) (lf 11074117765)) (node (lf 2214830105) (lf 9150269686876188377104) (lf 7453313361573549899818) (lf 2214830105)) (node (lf 16980123837) (lf 7896161319033439420456) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 891817738707189768) (lf 1827031) (lf 1827031))) (node (node (lf 42333143965709) (lf 3277113) (lf 6936714439023520940044) (lf 42333143965709)) (node (lf 7046766631) (lf 9150593946049359642640) (lf 909834882237677636) (lf 7046766631)) (node (lf 50033081278475) (lf 119860995244116) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040680) (lf 81370236452884) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46731190542357) (lf 3342691) (lf 747678908983590932) (lf 46731190542357)) (node (lf 1369155862459121680) (lf 963853888912982040) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 50033618231379) (lf 7822284280641524072506) (lf 50033618231379) (lf 50033618231379)) (node (lf 17181843694) (lf 990896932522786854) (lf 17181843694) (lf 17181843694))) (node (node (lf 12550643867) (lf 92369916100648) (lf 8117396144929766834212) (lf 12550643867)) (node (lf 31339772715033) (lf 1116978477548535836) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248956272664) (lf 8265105228598277226574) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846315739) (lf 105015977771068) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 7453151213295266594824) (lf 11208351879)) (node (lf 15100813465) (lf 95667175669776) (lf 882803390479368242) (lf 15100813465)) (node (lf 8657575993) (lf 102266258800686) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 860268902083624972) (lf 942183) (lf 942183))) (node (node (lf 1140973575) (lf 3260741) (lf 801717706465624076) (lf 1140973575)) (node (lf 101716168335497) (lf 7084306412609045069848) (lf 1062960569982255178) (lf 101716168335497)) (node (lf 59928820162635) (lf 138554572243056) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 1004396186398179364) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268876933) (lf 3424633) (lf 8707691946493453205524) (lf 10268876933)) (node (lf 133602945163411) (lf 9150539907251877609496) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056162730178) (lf 8855365002464456196160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980533461) (lf 1004413778987139114) (lf 16980533461) (lf 16980533461))) (node (node (lf 85837127663781805736280076) (lf 16107462768) (lf 909817291662245924) (lf 85837127663781805736280076)) (node (lf 106115288719513) (lf 9150548916650155622428) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029609626) (lf 8855419056655101018196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 1004423676336767044) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1138821) (lf 2023647) (lf 122608834904134) (lf 1138821)) (node (lf 8117288054694580748428) (lf 123151745384483) (lf 7453313359374526644262) (lf 8117288054694580748428)) (node (lf 33539064422427) (lf 6862972514117985091624) (lf 33539064422427) (lf 33539064422427)) (node (lf 51132995575837) (lf 122606687084582) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 92919001325701) (lf 3178789) (lf 801715507442368520) (lf 92919001325701)) (node (lf 15369314469) (lf 864770298393133072) (lf 8117477220718175928376) (lf 15369314469)) (node (lf 97926681115943859833552900) (lf 119859250413626) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 945860934504169484) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435957261) (lf 3244369) (lf 8117477196528920117260) (lf 5435957261)) (node (lf 1053937981793255562) (lf 138548666662936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 8265105211006091182126) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168868) (lf 990896932388569124) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14429905047) (lf 13087408144) (lf 1062930883168501780) (lf 14429905047)) (node (lf 1548453) (lf 102265050841116) (lf 1548453) (lf 1548453)) (node (lf 117112149942421) (lf 1080977167783411788) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1062972119552196658) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 17249050873) (lf 122610311200848) (lf 4630585349)) (node (lf 1826977) (lf 1008926176385433690) (lf 945847186716491814) (lf 1826977)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 738665112055087112) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 80396297311661228071944203) (lf 3162419) (lf 990866691792273416) (lf 80396297311661228071944203)) (node (lf 6715398561535624495238) (lf 7896161305839299887120) (lf 8707746011679214305340) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 14362001484) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535))) (node (node (lf 5570453523) (lf 3293533) (lf 7231862348601457147924) (lf 5570453523)) (node (lf 4362461225) (lf 8264979098121896673304) (lf 4362461225) (lf 4362461225)) (node (lf 44535523155985) (lf 8855301946572114755638) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 860290894061338662) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278484) (lf 1080953530968047640) (lf 7748398213060121411620) (lf 828750302635278484)) (node (lf 135802102669479) (lf 819740899189112860) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1135026961187029068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 122607895380024) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 1062970465587028060) (lf 13221798021)) (node (lf 2214797329) (lf 7600761199080276983824) (lf 882798990822244394) (lf 2214797329)) (node (lf 1564735) (lf 9150539916047970631720) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 74773166686216) (lf 8657838161) (lf 8657838161))) (node (node (lf 9887797112474236461066) (lf 3522875) (lf 7748371178268217606156) (lf 9887797112474236461066)) (node (lf 3825541157) (lf 7084252369413516525592) (lf 945863679390908484) (lf 3825541157)) (node (lf 99740291233316286277107722) (lf 138552693194836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 990896931314827284) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 765693305882492948) (lf 10182981044251920580612)) (node (lf 63225878470707) (lf 1116976278525280280) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 8265105217603160948794) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 122606687420454) (lf 7986896947) (lf 7986896947))) (node (node (lf 12550627467) (lf 13087653934) (lf 7453331372673524531236) (lf 12550627467)) (node (lf 66524816023593) (lf 8043708243428550230044) (lf 66524816023593) (lf 66524816023593)) (node (lf 50033349713947) (lf 8855419053356566134862) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1004411581708681284) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 6125057697579801018376) (lf 13356032135)) (node (lf 8265006124671490523280) (lf 9664299024) (lf 990889781536456754) (lf 8265006124671490523280)) (node (lf 9445602264933595545760) (lf 123156980039726) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 1004392886252634124) (lf 1925349) (lf 1925349))) (node (node (lf 5301723147) (lf 3211591) (lf 828739302619283468) (lf 5301723147)) (node (lf 92919873962120) (lf 7895963151853741735960) (lf 1062960569982451786) (lf 92919873962120)) (node (lf 42336231399437) (lf 7084387489496965791790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 828752497765449764) (lf 1941613) (lf 1941613))) (node (node (lf 14295474325) (lf 3219847) (lf 846758099175309332) (lf 14295474325)) (node (lf 12416606373) (lf 8855401009271242670104) (lf 12416606373) (lf 12416606373)) (node (lf 8929206034056095482002) (lf 9150539929242110165056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582613) (lf 105014769811498) (lf 16980582613) (lf 16980582613))) (node (node (lf 103914386186389) (lf 16644595832) (lf 90166933454884) (lf 103914386186389)) (node (lf 136901614297241) (lf 9150593952646429409308) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817037) (lf 8265123247394833252438) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104127525053) (lf 122608700686404) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204359) (lf 9445859000902036996286) (lf 122609103142986) (lf 1204359)) (node (lf 8117414157133615890572) (lf 963883580894396494) (lf 8707691956389057855526) (lf 8117414157133615890572)) (node (lf 67623924949019) (lf 8264925063722461151272) (lf 67623924949019) (lf 67623924949019)) (node (lf 105181121531399715726983196) (lf 105015977697340) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 10268844169) (lf 3309861) (lf 7453313342881852227592) (lf 10268844169)) (node (lf 30239321546759) (lf 8855301925681393827856) (lf 990893079265935416) (lf 30239321546759)) (node (lf 1630279) (lf 138550948364346) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 105012756545548) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3277139) (lf 990868890010124300) (lf 79724190736521)) (node (lf 3154468903) (lf 8264925054926368129048) (lf 3154468903) (lf 3154468903)) (node (lf 100949364644899552838074382) (lf 8855446057362144362542) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 122606553202724) (lf 7449960495) (lf 7449960495))) (node (node (lf 31337759285257) (lf 1008895936393117712) (lf 6936723459416915230756) (lf 31337759285257)) (node (lf 1499191) (lf 116558702215196) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 981901273039798348) (lf 14832803989) (lf 14832803989)) (node (lf 16712130743) (lf 1004410481391730744) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 17249018097) (lf 129749620613200) (lf 2483200005)) (node (lf 1826971) (lf 83572547584016) (lf 945847188192903206) (lf 1826971)) (node (lf 1423205656265465914) (lf 954855485617045544) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1135030266232471708) (lf 860280996443275272) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 13624254603) (lf 3309875) (lf 6124985642184786214924) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 8043744265628499492880) (lf 990895278289190972) (lf 8486322024707295297670)) (node (lf 13289160840) (lf 16643981388) (lf 13289160840) (lf 13289160840)) (node (lf 16577781959) (lf 1004406080929234964) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3440993) (lf 8117306064141126238228) (lf 14161191059)) (node (lf 7583834159) (lf 7896071238244798824472) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192781) (lf 7896134305132256542774) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 1004411579695415334) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269787) (lf 927831143905607708) (lf 7748434241857140441124) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8265006121918684200988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967255) (lf 1117024657037197388) (lf 8120967255) (lf 8120967255)) (node (lf 8389615707) (lf 882810542942093372) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4764852231) (lf 3260681) (lf 129757338239080) (lf 4764852231)) (node (lf 6509830161) (lf 6420223621556246741008) (lf 8707773023381373927466) (lf 6509830161)) (node (lf 516143) (lf 8855401018067335692328) (lf 516143) (lf 516143)) (node (lf 123709958095008) (lf 1004418174752014344) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 86321394720901) (lf 3408193) (lf 7231871351402665394188) (lf 86321394720901)) (node (lf 57728185999397) (lf 7895909108658213191704) (lf 945863680867319876) (lf 57728185999397)) (node (lf 129207314768011) (lf 123159932829786) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 81370840555540) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3244397) (lf 6936804515414115024916) (lf 10268876947)) (node (lf 11289920815357227327522) (lf 8265069170114444247064) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020456222074355730) (lf 927847081589702720) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023667) (lf 1004400584847409194) (lf 2023667) (lf 2023667))) (node (node (lf 18143888187405) (lf 13087801408) (lf 846766896878944292) (lf 18143888187405)) (node (lf 11511308769138242404392) (lf 9298086840443081441308) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510733439131) (lf 9150593980134220103758) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553852) (lf 107764957970500) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 9740061028098481635332) (lf 3293461) (lf 738665111048454152) (lf 9740061028098481635332)) (node (lf 417827) (lf 119856431841296) (lf 7748479288848530505784) (lf 417827)) (node (lf 581699) (lf 102266795671606) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 860285394758287372) (lf 1925351) (lf 1925351))) (node (node (lf 9731956875) (lf 3195211) (lf 8707691942095406694412) (lf 9731956875)) (node (lf 32438747488267) (lf 95667712540696) (lf 1062970465587003472) (lf 32438747488267)) (node (lf 51132727140421) (lf 7896071250339426730030) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788193594314408036) (lf 882810541331480612) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3691192343) (lf 3441021) (lf 8707709960891962720276) (lf 3691192343)) (node (lf 12685041813) (lf 9150566928849641881624) (lf 12685041813) (lf 12685041813)) (node (lf 5704933397) (lf 8855401031261475225664) (lf 5704933397) (lf 5704933397)) (node (lf 2040021) (lf 1004410480989077554) (lf 2040021) (lf 2040021))) (node (node (lf 121508719730843) (lf 1080959579020197934) (lf 8707809048879858073636) (lf 121508719730843)) (node (lf 12416524441) (lf 100066832859176) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 8855446079352376918102) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 909835989198389318) (lf 974943) (lf 974943)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 122608834707526) (lf 155653)) (node (lf 121506840682637) (lf 1008911880586788928) (lf 765703201487142950) (lf 121506840682637)) (node (lf 136902151184537) (lf 116559507521576) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332555767885) (lf 9298276023513268551766) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 9731907719) (lf 3490077) (lf 747672311913824264) (lf 9731907719)) (node (lf 1351717) (lf 7084333429808762830864) (lf 882806687403638840) (lf 1351717)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315))) (node (node (lf 13892706443) (lf 3408207) (lf 7453367388276404027404) (lf 13892706443)) (node (lf 10994736881380117200906) (lf 113259898847256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 927837185985052718) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 909817291058266148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 3408255) (lf 8707754996888236507156) (lf 10268893319)) (node (lf 12685090981) (lf 9150666008041444212760) (lf 12685090981) (lf 12685090981)) (node (lf 6241820693) (lf 9298167925027583557696) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461781422292) (lf 1004413779524010034) (lf 1135043461781422292) (lf 1135043461781422292)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 111057654505546) (lf 1597579)) (node (lf 221199) (lf 1008922871206674467) (lf 8117450189224807006246) (lf 221199)) (node (lf 138001394393259) (lf 8855256902879259574312) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 129755190755423) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 1006739467) (lf 3162411) (lf 846751502105542664) (lf 1006739467)) (node (lf 88859811120682653817520134) (lf 1080943082922934288) (lf 990893080071340088) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 119859653066816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876165) (lf 860277698713649172) (lf 1876165) (lf 1876165))) (node (node (lf 87970662170764) (lf 3277145) (lf 990868890815528972) (lf 87970662170764)) (node (lf 131403384971431) (lf 8043600154838469885976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998051014) (lf 7822257256844736544822) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 1004396186532397094) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 10939990040) (lf 8117315080136474017828) (lf 84122774184073)) (node (lf 30239992635415) (lf 136349911810076) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 981902372551442508) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 101161445752888) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 17248821441) (lf 115455701016658) (lf 11074084997)) (node (lf 1826959) (lf 7895891089861657165840) (lf 7231925411090868355114) (lf 1826959)) (node (lf 16980091067) (lf 8265069178910537269288) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1004403881100640264) (lf 778319) (lf 778319))) (node (node (lf 13624500363) (lf 3506487) (lf 8707529812508821061644) (lf 13624500363)) (node (lf 57727112241189) (lf 8265123208911926280208) (lf 8707854098070271393852) (lf 57727112241189)) (node (lf 58829174317131) (lf 131955220676686) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1004411578487455764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161436819) (lf 3162467) (lf 7231871355800711905300) (lf 14161436819)) (node (lf 7583834129) (lf 9298023787849274884120) (lf 7583834129) (lf 7583834129)) (node (lf 12396716465226540220432) (lf 8855446061760190873654) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541484) (lf 122606687223846) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6107389979) (lf 13087604776) (lf 7453313358275015016484) (lf 6107389979)) (node (lf 35737953558569) (lf 981870486714155036) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120868889) (lf 8265096221399022469198) (lf 8120868889) (lf 8120868889)) (node (lf 16980599019) (lf 1004413780195098684) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 6051198663690790535176) (lf 10134560903)) (node (lf 15100813469) (lf 8264898028930557345808) (lf 828760193340211250) (lf 15100813469)) (node (lf 1581121) (lf 9150666016837537234984) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1062954524547579912) (lf 876645) (lf 876645))) (node (node (lf 85771370446980) (lf 3178821) (lf 765688907835981836) (lf 85771370446980)) (node (lf 57728185999369) (lf 6420223625954293252120) (lf 1062958370959196230) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 860278799299035172) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 3482023) (lf 7748461254658811691028) (lf 86321931657349)) (node (lf 16308953267) (lf 8043735262827291246616) (lf 16308953267) (lf 16308953267)) (node (lf 120410819158163) (lf 7896134310629814681664) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582643) (lf 891817740988891178) (lf 16980582643) (lf 16980582643))) (node (node (lf 51131384569869) (lf 14631067738) (lf 8117450188125295378468) (lf 51131384569869)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 1004418178778546244) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 155659) (lf 2056415) (lf 990900776048754758) (lf 155659)) (node (lf 121508719730837) (lf 113260637044812) (lf 801732000116785190) (lf 121508719730837)) (node (lf 33539064487979) (lf 131952670539816) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 9150666047623862812768) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 84122371432581) (lf 3473695) (lf 8707628889501600137224) (lf 84122371432581)) (node (lf 10773348921001831055364) (lf 8264925050528321617936) (lf 8707746009480191049784) (lf 10773348921001831055364)) (node (lf 11953868503918561476612) (lf 105565599039546) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1597603) (lf 1004413776973873164) (lf 1597603) (lf 1597603))) (node (node (lf 1187857) (lf 3539279) (lf 8707745985290935238668) (lf 1187857)) (node (lf 129205167022219) (lf 123155503644696) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 8265096203806836424750) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 122606553006116) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14429642899) (lf 3539327) (lf 1062930883168305172) (lf 14429642899)) (node (lf 1515685) (lf 8264898035527627112476) (lf 1515685) (lf 1515685)) (node (lf 14832804051) (lf 963883575726948428) (lf 14832804051) (lf 14832804051)) (node (lf 8121147479) (lf 105015306682418) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 872488965) (lf 8657969249) (lf 115455096930384) (lf 872488965)) (node (lf 1319063) (lf 1008923977362178134) (lf 909818389563260966) (lf 1319063)) (node (lf 9224227824150619963546) (lf 864783492532666408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 860268901815189512) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 5033287691) (lf 3211569) (lf 990866690986868744) (lf 5033287691)) (node (lf 100616656707719) (lf 8265069165716397735952) (lf 882808886426894396) (lf 100616656707719)) (node (lf 13893165191) (lf 138551351017536) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 860280997248581652) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3539291) (lf 6272631656766815633428) (lf 1543675923)) (node (lf 1071961176664260750) (lf 9297978751853001097240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 7822284278442500816950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 860288695038050342) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715631349897) (lf 1008889885857439768) (lf 7231889378995314442276) (lf 101715631349897)) (node (lf 93696104730989123407757334) (lf 7822203199355556839452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1135024762163740748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034745) (lf 990896933730746424) (lf 8658034745) (lf 8658034745)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 1062972121699680338) (lf 13221601413)) (node (lf 2214830097) (lf 9297843639466133225488) (lf 828755795293700138) (lf 2214830097)) (node (lf 139101174472861) (lf 8043735271623384268840) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 1004411577682149384) (lf 1827023) (lf 1827023))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 7231862344203410636812) (lf 9887580933094851559428)) (node (lf 31338833174537) (lf 9150666003643397701648) (lf 8117477227315245695044) (lf 31338833174537)) (node (lf 99740291233317385855918146) (lf 123159530176596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196222757368004648) (lf 122605479264276) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10182728842672787832836) (lf 3178857) (lf 8707610881700160389140) (lf 10182728842672787832836)) (node (lf 1369155863667081232) (lf 981868287690899480) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 63228026200147) (lf 8265006138411358617658) (lf 63228026200147) (lf 63228026200147)) (node (lf 17181843692) (lf 1004423674323501094) (lf 17181843692) (lf 17181843692))) (node (node (lf 14698127515) (lf 1008898686447255592) (lf 828752498369429540) (lf 14698127515)) (node (lf 66524279136297) (lf 1134992876326453276) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 8855401038958056620110) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 122608163815484) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3375377) (lf 666607517010395144) (lf 13355835527)) (node (lf 12953329809) (lf 100065222246416) (lf 909824988243640370) (lf 12953329809)) (node (lf 96718788228421268288241696) (lf 105564793733166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 666609717040283660) (lf 942187) (lf 942187))) (node (node (lf 3154255887) (lf 3293509) (lf 8707664920497642422284) (lf 3154255887)) (node (lf 101716168319113) (lf 756688305382555672) (lf 8707809069770579001418) (lf 101716168319113)) (node (lf 44535388921869) (lf 138555109113976) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 860285396368900132) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 3449251) (lf 7231970434992514236436) (lf 117108257235077)) (node (lf 133603213598867) (lf 9298113859841822457880) (lf 133603213598867) (lf 133603213598867)) (node (lf 8043744303020015894674) (lf 7896161332227578953792) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072819) (lf 122606955659306) (lf 2072819) (lf 2072819))) (node (node (lf 85837127663780156267462668) (lf 16107044931) (lf 8707773020082839044132) (lf 85837127663780156267462668)) (node (lf 136902151184567) (lf 9298122869240100470812) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 8855446078252865290324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 107759119401023) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204357) (lf 2023615) (lf 1062958376529264710) (lf 1204357)) (node (lf 8117414157133615939732) (lf 123156241842252) (lf 828753596270444582) (lf 8117414157133615939732)) (node (lf 67624059232299) (lf 7084333443002902364200) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556701) (lf 105014501302310) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 10268778629) (lf 3195173) (lf 8707664918298619166728) (lf 10268778629)) (node (lf 1026913085091496068) (lf 7600923328666862616592) (lf 909828286778523704) (lf 1026913085091496068)) (node (lf 15369674949) (lf 123157785346106) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 1004418175020449804) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957257) (lf 3293521) (lf 909804097522712588) (lf 5435957257)) (node (lf 1053944578863022218) (lf 6715398552731947221016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806795) (lf 8855401021365870575662) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 1004423674189283364) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 89619861962768) (lf 6272640672762163413028) (lf 1253401)) (node (lf 1548437) (lf 105563585773596) (lf 1548437) (lf 1548437)) (node (lf 14295916693) (lf 1117005965339246668) (lf 14295916693) (lf 14295916693)) (node (lf 16712130803) (lf 882806686598291512) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409392645) (lf 17249050865) (lf 12818645072) (lf 1409392645)) (node (lf 1269911) (lf 1080987066810892384) (lf 990883183661285414) (lf 1269911)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 1004392885984198664) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9597722763) (lf 3195187) (lf 8707854069482969071624) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 891816085681651772) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 14630469708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3318163) (lf 7453223277486374420500) (lf 10134659219)) (node (lf 3154452497) (lf 9150422813661565763608) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192783) (lf 9150449851752004452406) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 882810541465698342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 1116976278524944408) (lf 8117333094534983532580) (lf 828746454143238280)) (node (lf 100617327796375) (lf 7822239228152575868956) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 1080987063388209228) (lf 6510272597) (lf 6510272597)) (node (lf 17249018041) (lf 1062954527768805432) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1105927) (lf 3457287) (lf 1062972122370768988) (lf 1105927)) (node (lf 4362346521) (lf 7895909104260166680592) (lf 882798992432857130) (lf 4362346521)) (node (lf 532543) (lf 9298113868637915480104) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 122604673957896) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9887797112474035109892) (lf 3277117) (lf 8117306059743079727116) (lf 9887797112474035109892)) (node (lf 2751766537) (lf 702645109854011416) (lf 990899676335702084) (lf 2751766537)) (node (lf 129207314800843) (lf 123159664394326) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 990873288258060308) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981046450943836164) (lf 3342697) (lf 765693307493105684) (lf 10182981046450943836164)) (node (lf 63225610002451) (lf 1134990677303197720) (lf 63225610002451) (lf 63225610002451)) (node (lf 102157552558725185994768402) (lf 9150566947541339553850) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 1062954526560845862) (lf 8255332435) (lf 8255332435))) (node (node (lf 14698111115) (lf 12215148598) (lf 846766895268331556) (lf 14698111115)) (node (lf 66524816023577) (lf 8265069172313467502620) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 9150566958536455831630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 909834889686761540) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3178773) (lf 6789140484234552836104) (lf 1122313)) (node (lf 303139) (lf 113259361976336) (lf 1062947375842918450) (lf 303139)) (node (lf 1153027620231151776) (lf 131953073193006) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 860278797688422412) (lf 1990885) (lf 1990885))) (node (node (lf 3154239495) (lf 3260743) (lf 7748461250260765179916) (lf 3154239495)) (node (lf 101166412513416) (lf 8264898033328603856920) (lf 115455700910160) (lf 101166412513416)) (node (lf 59929625469003) (lf 7822257252446690033710) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712141) (lf 1004403882979688484) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14295408773) (lf 3375485) (lf 7748479269057321205780) (lf 14295408773)) (node (lf 12416606357) (lf 9150548914451132366872) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 9298113881832055013440) (lf 1744981) (lf 1744981)) (node (lf 2072825) (lf 122606955855914) (lf 2072825) (lf 2072825))) (node (node (lf 121506572230805) (lf 16912769148) (lf 1062939679261327396) (lf 121506572230805)) (node (lf 12953526441) (lf 9298167905236374257692) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057755) (lf 8855419057754612645974) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513899808129212) (lf 1062957277017636932) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335431) (lf 2105473) (lf 945866985240674378) (lf 1335431)) (node (lf 270363) (lf 1008919577168183374) (lf 846767996390572070) (lf 270363)) (node (lf 94905178124558541550665754) (lf 8855220874082240544808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 107764958093380) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 11342585993) (lf 3326245) (lf 828737103596027912) (lf 11342585993)) (node (lf 30239724199943) (lf 9150449830861283524624) (lf 101162049732664) (lf 30239724199943)) (node (lf 47834057990151) (lf 12885524544) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 122604942589964) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 3293523) (lf 76972793921548) (lf 88520417976457)) (node (lf 3154468879) (lf 8855220865286147522584) (lf 3154468879) (lf 3154468879)) (node (lf 131405532717255) (lf 9150593962542034059310) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 1062954526426628132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677893641) (lf 1080943082922598416) (lf 7231871364596804927524) (lf 1677893641)) (node (lf 31339772796967) (lf 117658213859356) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 1008922871206674508) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 1004411580903374904) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 17249018081) (lf 129757338239056) (lf 4630683653)) (node (lf 1237135) (lf 6420151563962208682000) (lf 8707809049979369701414) (lf 1237135)) (node (lf 1423205656064114716) (lf 963862685006004264) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1826911) (lf 860285394489851912) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3326259) (lf 6789068428839538032652) (lf 11476787339)) (node (lf 1384489) (lf 8265105194513416765456) (lf 103361072988220) (lf 1384489)) (node (lf 1622152) (lf 16912449612) (lf 1622152) (lf 1622152)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3473761) (lf 738671709728833556) (lf 12013723795)) (node (lf 7583686673) (lf 8043645190834743672856) (lf 7583686673) (lf 7583686673)) (node (lf 53331750395921) (lf 8855392018564662329398) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194641) (lf 909832139229970470) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946378259) (lf 963859940924637212) (lf 801730900605157412) (lf 1946378259)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 1135039055815114828) (lf 6510272537) (lf 6510272537)) (node (lf 8389615675) (lf 1004410481660166204) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 6789032397843495747592) (lf 4764917767)) (node (lf 6510092321) (lf 7084306408210998558736) (lf 93465468338218) (lf 6510092321)) (node (lf 1581247) (lf 9150548923247225389096) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 990896930509520904) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 702640716170477700) (lf 3440961) (lf 747674509326467084) (lf 702640716170477700)) (node (lf 57727112224777) (lf 8043483061248158040088) (lf 990899677141106756) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 131956025983066) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266891) (lf 122605479460884) (lf 8255266891) (lf 8255266891))) (node (node (lf 117108257235091) (lf 3342701) (lf 7231952420594004721684) (lf 117108257235091)) (node (lf 11289920813158002606098) (lf 8855364980474223640600) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410953392339) (lf 963875879145537600) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 860288695306485802) (lf 2056435) (lf 2056435))) (node (node (lf 33537319477269) (lf 1335372) (lf 8707709969688055742500) (lf 33537319477269)) (node (lf 11511308765289750265880) (lf 7896161312436369653788) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 138003542139083) (lf 9150666037728258162766) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 107758515519556) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9740061028098951421958) (lf 3326229) (lf 738665112659066888) (lf 9740061028098951421958)) (node (lf 1351843) (lf 123154966773776) (lf 8117414170323392626744) (lf 1351843)) (node (lf 614467) (lf 105565330604086) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 860288693293219852) (lf 1990887) (lf 1990887))) (node (node (lf 9731956871) (lf 3260747) (lf 846753701128798220) (lf 9731956871)) (node (lf 58827831894059) (lf 100065759117336) (lf 129749620686928) (lf 58827831894059)) (node (lf 59928820162629) (lf 8265006131814288850990) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749317144652) (lf 1004410480049553444) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5838675991) (lf 3506557) (lf 7453367392674450538516) (lf 5838675991)) (node (lf 1548467) (lf 9298140881439586730008) (lf 1548467) (lf 1548467)) (node (lf 51132995625029) (lf 9150548936441364922432) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980418773) (lf 891817741525762098) (lf 16980418773) (lf 16980418773))) (node (node (lf 88521223348365) (lf 105564055633984) (lf 990882084955062308) (lf 88521223348365)) (node (lf 16711622825) (lf 102265856147496) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 9150593984532266614870) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 909835982755938374) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2105535) (lf 945864786217418822) (lf 286725)) (node (lf 121508719763613) (lf 1080969474624847936) (lf 765703203097755686) (lf 121508719763613)) (node (lf 136901614182553) (lf 117659019165736) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725987057749) (lf 9150593986731289870426) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 92919001325703) (lf 3522845) (lf 8707610875103090622472) (lf 92919001325703)) (node (lf 1315073083908046852) (lf 783705505100316688) (lf 7748515317645549535288) (lf 1315073083908046852)) (node (lf 1728707) (lf 131953610063926) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 891817738975625228) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3440975) (lf 882782498147827724) (lf 11745222791)) (node (lf 102816082649227) (lf 116558433779736) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 1008901980485681198) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 1004413778584485924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282175639) (lf 3441023) (lf 8707773011286746021908) (lf 12282175639)) (node (lf 12685090965) (lf 9298275989428408090648) (lf 12685090965) (lf 12685090965)) (node (lf 5704818709) (lf 9150666030031676768320) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 97862910869554) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 122609103339594) (lf 1335443)) (node (lf 778267) (lf 1008922875703066708) (lf 882796793409601574) (lf 778267)) (node (lf 7010609527555859234970) (lf 9150404808059149271080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 860264503768612872) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 1812045835) (lf 3244331) (lf 846751503716155400) (lf 1812045835)) (node (lf 100617059377319) (lf 1116971880478769168) (lf 8707854095871248138296) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 123158187999296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 1004392886789505044) (lf 1876133) (lf 1876133))) (node (node (lf 87970662170760) (lf 3359067) (lf 8707854071681992327180) (lf 87970662170760)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 8855274924974350483510) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 860285396503117862) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094462601) (lf 13087473688) (lf 747687705076613156) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 138548935098396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1008923970718318668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 122607895183416) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 122609640210514) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 8264825971336519286800) (lf 801734199140040746) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 8855364989270316662824) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 882810539452432392) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3522871) (lf 6125057699778824273932) (lf 7453250302387237781643)) (node (lf 3825541159) (lf 8855419019271705673744) (lf 1062952873401057340) (lf 3825541159)) (node (lf 58829979623499) (lf 136353267253326) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196226605860044900) (lf 909832138022010900) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 7453232284685629177876) (lf 7748434236364146507923)) (node (lf 1369129474180055056) (lf 927825091357147160) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 12396716473473078755344) (lf 9150666024534118629430) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175186156) (lf 945860936248999974) (lf 16175186156) (lf 16175186156))) (node (node (lf 10537361555) (lf 783718705078321192) (lf 828752496758816804) (lf 10537361555)) (node (lf 35737953558553) (lf 1008892084881031196) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967193) (lf 8855392031758801862734) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 1004418178241675324) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 6789068426640514777096) (lf 11208302727)) (node (lf 10805780625) (lf 8855193839290336739344) (lf 846774593460338738) (lf 10805780625)) (node (lf 4362575929) (lf 9298275998224501112872) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 1062924286098661384) (lf 942181) (lf 942181))) (node (node (lf 85771571798148) (lf 3195205) (lf 765688909446594572) (lf 85771571798148)) (node (lf 101716168335525) (lf 6715371531134182948888) (lf 990902974870585418) (lf 101716168335525)) (node (lf 44535388921925) (lf 138553498501216) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 1004393987374891044) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537345173) (lf 3506545) (lf 8117396136133673811988) (lf 10537345173)) (node (lf 12550824083) (lf 8265096191712208519192) (lf 12550824083) (lf 12550824083)) (node (lf 120410953375891) (lf 8043708263219759530048) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712098005) (lf 891806191083634730) (lf 16712098005) (lf 16712098005))) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 882795693897973796) (lf 85837127537679366701088780)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 9298122900026426048596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050861) (lf 990899682979577924) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056383) (lf 1004423676470984774) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 116553870311459) (lf 6936804525309719674918) (lf 121508719730829)) (node (lf 33539064487963) (lf 136350717116456) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057693) (lf 9298276029010826690656) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 92918464454789) (lf 3490079) (lf 6789203534629336137736) (lf 92918464454789)) (node (lf 1315106069256880132) (lf 8855220860888101011472) (lf 891813886658396216) (lf 1315106069256880132)) (node (lf 11953940561512599404548) (lf 12482871354) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 76972189941772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140957193) (lf 3178833) (lf 891789697402585100) (lf 1140957193)) (node (lf 837765199679471754) (lf 131951596797976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114947084) (lf 8855392014166615818286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168874) (lf 945860936114782244) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12282159239) (lf 734172510832263184) (lf 990873288862040084) (lf 12282159239)) (node (lf 1515669) (lf 95667980976156) (lf 1515669) (lf 1515669)) (node (lf 121510330785941) (lf 981897974504865868) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 122607492726834) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409359877) (lf 8657969217) (lf 122609640030288) (lf 1409359877)) (node (lf 1319055) (lf 1135024764781297750) (lf 909818391173873702) (lf 1319055)) (node (lf 9224227823600260169882) (lf 7822284270745919422504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 1004384089891045384) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 2885902347) (lf 3244337) (lf 74773770665992) (lf 2885902347)) (node (lf 127005875314855) (lf 8855364976076177129488) (lf 7748515319844572790844) (lf 127005875314855)) (node (lf 15503909063) (lf 13825065036) (lf 15503909063) (lf 15503909063)) (node (lf 7986815079) (lf 1004396185324437524) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3244381) (lf 6789140490831622602772) (lf 3422724115)) (node (lf 1071961176664227982) (lf 7896044216647034552344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 8043645207327418089526) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 828753597277077542) (lf 16040714415) (lf 16040714415))) (node (node (lf 6789122479188201341064) (lf 1008895936929988632) (lf 7453250307880231714852) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 8264925057125391384604) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1008926169741606988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 105015709335608) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 120959097700444) (lf 11074183301)) (node (lf 4362346525) (lf 85771570872336) (lf 828755796904312874) (lf 4362346525)) (node (lf 16980091037) (lf 8265096200508301541416) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 909832137216704520) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 3391803) (lf 7453223273088327909388) (lf 81000833945388945089052676)) (node (lf 57728185999399) (lf 6198808653873847435288) (lf 909834883848290372) (lf 57728185999399)) (node (lf 99739700883462732043010058) (lf 131955623329876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044840) (lf 945860935041040404) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 6789167512429386874900) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 1008889885857775640) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 9298023806540972556346) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 105014501376038) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 1080956280485314600) (lf 8707691955289546227748) (lf 12550627475)) (node (lf 66524279136281) (lf 7822347314543632957468) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 9150548944137946316878) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1062952873400983612) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 666607518621007880) (lf 11208417415)) (node (lf 15100813457) (lf 102264245534736) (lf 97863514849330) (lf 15100813457)) (node (lf 869299194305118368) (lf 11677564974) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 106994141370981130044981282) (lf 1004384090159480844) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301739535) (lf 3342661) (lf 7231952416195958210572) (lf 5301739535)) (node (lf 828755251310133384) (lf 7600815246673852039192) (lf 990902975675990090) (lf 828755251310133384)) (node (lf 51132458688581) (lf 7084369475098456277038) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 1004400584444756004) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295441557) (lf 3539321) (lf 7305757411287486660628) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 8043744270026546003992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929188018558074372242) (lf 8265096213702441074752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990869) (lf 1004418177033715754) (lf 1990869) (lf 1990869))) (node (node (lf 85837127663781805736230924) (lf 16107724912) (lf 945846087204864036) (lf 85837127663781805736230924)) (node (lf 101717107875993) (lf 8265123215508996046876) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 9150593983432754987092) (lf 1810525) (lf 1810525)) (node (lf 16980484285) (lf 107764958167108) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335429) (lf 1958111) (lf 1062972120894373958) (lf 1335429)) (node (lf 8117414157133615939724) (lf 131952334995532) (lf 8117396146029278461990) (lf 8117414157133615939724)) (node (lf 32439015923739) (lf 783718699239850024) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 105015306608690) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11342520453) (lf 3227941) (lf 6936804508817045258248) (lf 11342520453)) (node (lf 1368103) (lf 7896071233846752313360) (lf 8707773031077955321912) (lf 1368103)) (node (lf 14295801989) (lf 131953878499386) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 990896930777956364) (lf 7047258149) (lf 7047258149))) (node (node (lf 5436088337) (lf 3162451) (lf 8707773006888699510796) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 7084333434206809341976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 9150548926545760272430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 105014367158308) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 927831143100301328) (lf 6567788577942053109796) (lf 1677910037)) (node (lf 1351829) (lf 10469605404) (lf 1351829) (lf 1351829)) (node (lf 14832804037) (lf 1135020364117164108) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 882810542673657912) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 17249050849) (lf 6980100176) (lf 2483134469)) (node (lf 1269903) (lf 1117015863829921888) (lf 91266445082662) (lf 1269903)) (node (lf 68723570860061) (lf 9150449844055423057960) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 860278797419986952) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 10403029131) (lf 3227955) (lf 1062924286098735112) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 9150539902853831098384) (lf 8117459208518689669180) (lf 8486285992611741450374)) (node (lf 13356277897) (lf 15033172044) (lf 13356277897) (lf 13356277897)) (node (lf 16040911047) (lf 1004403881905946644) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 3375457) (lf 738671708118220820) (lf 10403094675)) (node (lf 7583686697) (lf 7600923333064909127704) (lf 7583686697) (lf 7583686697)) (node (lf 53331750412305) (lf 9298023804341949300790) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211053) (lf 1004410480183771174) (lf 7584211053) (lf 7584211053))) (node (node (lf 828750302635278472) (lf 1116999920173121560) (lf 765702103586127908) (lf 828750302635278472)) (node (lf 135801968418983) (lf 8855256896282189807644) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120885333) (lf 1117015860944044108) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477880) (lf 1062950674377728056) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 129755190755432) (lf 2617319431)) (node (lf 6509830169) (lf 8264843985735028801552) (lf 8707746001783609655338) (lf 6509830169)) (node (lf 516155) (lf 8043744278822639026216) (lf 516155) (lf 516155)) (node (lf 141302345474209) (lf 945860934235734024) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887797112474236461060) (lf 3350935) (lf 738667311682322444) (lf 9887797112474236461060)) (node (lf 7046766629) (lf 7600761203478323494936) (lf 107759119499332) (lf 7046766629)) (node (lf 120410416439435) (lf 131955757547606) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 1004423673115541524) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981046451145187332) (lf 3178861) (lf 8707628896098669903892) (lf 10182981046451145187332)) (node (lf 63225878437907) (lf 7896134288639582126104) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438002440724053245970) (lf 9298167921729048674362) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 1062972118746890278) (lf 8255332403) (lf 8255332403))) (node (node (lf 14698373275) (lf 12483584058) (lf 7748479277853414228004) (lf 14698373275)) (node (lf 66524279021593) (lf 8855364982673246896156) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608357357895706) (lf 9298140911126400680014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 909834883244310596) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9739988966106397196292) (lf 3195157) (lf 6936714436824497684488) (lf 9739988966106397196292)) (node (lf 319523) (lf 116557896908816) (lf 7231970454783723536440) (lf 319523)) (node (lf 1153027620231119008) (lf 136351119769646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 1004393985764278284) (lf 1876163) (lf 1876163))) (node (node (lf 5301723143) (lf 3293511) (lf 8117396131735627300876) (lf 5301723143)) (node (lf 101166412497032) (lf 8855193843688383250456) (lf 1062964968028782672) (lf 101166412497032)) (node (lf 51132458688525) (lf 864786791067549742) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930637) (lf 860290893927120932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822122132367603810436) (lf 3391869) (lf 8117414150532183326740) (lf 7822122132367603810436)) (node (lf 1515699) (lf 9298122867041077215256) (lf 1515699) (lf 1515699)) (node (lf 6241820755) (lf 8043744292016778559552) (lf 6241820755) (lf 6241820755)) (node (lf 16711983317) (lf 882810542271004722) (lf 16711983317) (lf 16711983317))) (node (node (lf 103914386186381) (lf 95668450983982) (lf 8117513238520078680100) (lf 103914386186381)) (node (lf 12953526425) (lf 9150666010240467468316) (lf 12953526425) (lf 12953526425)) (node (lf 53332555816989) (lf 9150566962934502342742) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056863) (lf 1062957271447494724) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1597575) (lf 8658067577) (lf 1004418179181199434) (lf 1597575)) (node (lf 270351) (lf 1080977171206242382) (lf 7453367402570055188518) (lf 270351)) (node (lf 94905178124558541550600218) (lf 9150368779262130241576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 122608834625599) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11342651529) (lf 3162407) (lf 8117396129536604045320) (lf 11342651529)) (node (lf 56628540203047) (lf 927820693310636048) (lf 1062950674377605176) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 113262583201856) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941733) (lf 1062954524816015372) (lf 1941733) (lf 1941733))) (node (node (lf 720655664502898824) (lf 3342675) (lf 1062926485121794060) (lf 720655664502898824)) (node (lf 7449468967) (lf 9150368770466037219352) (lf 7449468967) (lf 7449468967)) (node (lf 113813078204559) (lf 9150666020136072118318) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 1062939679261450276) (lf 16175194347) (lf 16175194347))) (node (node (lf 3825410069) (lf 1080953530431176720) (lf 7453232293481722200100) (lf 3825410069)) (node (lf 31339772796951) (lf 119857237147676) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 1080980466318344268) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 1004413779926663224) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 17249018049) (lf 990907373118521426) (lf 4630814725)) (node (lf 1564823) (lf 7084234350616960499728) (lf 990883184466690086) (lf 1564823)) (node (lf 12953559227) (lf 1008898681950797864) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 801715506838388744) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3359031) (lf 6936642381429482881036) (lf 13624270987)) (node (lf 2751782949) (lf 8855401004873196158992) (lf 1062952873400860732) (lf 2751782949)) (node (lf 1605768) (lf 116562057658446) (lf 1605768) (lf 1605768)) (node (lf 15503777959) (lf 882786897200971796) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3490145) (lf 8707601874500905631764) (lf 14161207443)) (node (lf 4362412049) (lf 8265006119719660945432) (lf 4362412049) (lf 4362412049)) (node (lf 62127843418129) (lf 9150539923744552026166) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161873) (lf 1004413778718703654) (lf 7584161873) (lf 7584161873))) (node (node (lf 1946378251) (lf 1008895937198424092) (lf 8707664933691781955620) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 927827290380402716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 1135043453861691468) (lf 8120885273) (lf 8120885273)) (node (lf 8255332443) (lf 891817742196850748) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 630578719991365640) (lf 4765048839)) (node (lf 10805813401) (lf 756683907336044560) (lf 1062942977796210730) (lf 10805813401)) (node (lf 1564859) (lf 8855446054063609479208) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 702640716170477700) (lf 3506497) (lf 747674510937079820) (lf 702640716170477700)) (node (lf 3825541129) (lf 8264843990133075312664) (lf 1062957271447568452) (lf 3825541129)) (node (lf 981897982089117834) (lf 136354072559706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7181262891) (lf 1062954525352886292) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312403) (lf 3285391) (lf 7305739396888977145876) (lf 10537312403)) (node (lf 11289920815357025861650) (lf 9150512885654113337368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605092925651) (lf 981890277923455040) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990867) (lf 882798990016897066) (lf 1990867) (lf 1990867))) (node (node (lf 33537050976269) (lf 13825761358) (lf 7453367401470543560740) (lf 33537050976269)) (node (lf 11511308769138242289688) (lf 8043735265026314502172) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510733373595) (lf 8043744303011894837332) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 122608700489796) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740061028098951421956) (lf 3490073) (lf 8707601867903835865096) (lf 9740061028098951421956)) (node (lf 1368227) (lf 131951059927056) (lf 846777891995222072) (lf 1368227)) (node (lf 680003) (lf 12214435894) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1004403881369075724) (lf 1892547) (lf 1892547))) (node (node (lf 11745239183) (lf 3293515) (lf 8117414146134136815628) (lf 11745239183)) (node (lf 10994520702000933650442) (lf 102264782405656) (lf 990907373722501202) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 8855301942174068244526) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408012) (lf 891817740586237988) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3691175955) (lf 3539325) (lf 882786896194338836) (lf 3691175955)) (node (lf 12013838485) (lf 8855446045267516456984) (lf 12013838485) (lf 12013838485)) (node (lf 51132995624981) (lf 8265123235300205346880) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072805) (lf 891810589130145842) (lf 2072805) (lf 2072805))) (node (node (lf 103914654638229) (lf 107215269232704) (lf 8707854084876131860516) (lf 103914654638229)) (node (lf 16711622809) (lf 105564391079976) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605901) (lf 9298167937122211463254) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 1004413780866187334) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p38768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x515e033807309750c9e40d8327048d515603986bf0969514e08381030051124623c8490a8a311843cd818707791976314865c953f14ec54f544f88c603fc9a7544d849e10cc0e081e8a89707a4443c8e3110d512604d944784ce06baa22c7c90851510e2e085b71af151062e085b718b150fe2e285c10b6e2dc2a1ec7210e3e1a3aa1dc461030e0ee24b5c96d12d550e6a1c943b15d60f24573543b87aa0f3c610543987ae0f341e98b20a86f019c02180a0a7c71aa49f1543591662392a13c479007a054c9f28490984f309ca13467f8cfe2e92a19c64b0f4212bc2d854318c96023ca0e87a10b6150be13581b2a85b1214377868e8cff32ac2198c98803f19fc00f82b88857117c215542b845608d40d74d35808a019c0504c279a6a0f441e38c269a6b30dc1e58d34a853014c24c542796562be41e28b42a82f505c12f82350429509609d8570a8475064a0e542180360282a0fc5770b06478aa0ec0670571506e324864b0ad5506635e86b910350d7613d835ca82f097c0d74d01867a34022b7c487027615baa0ac7c90855504e41c8472a823121c2b7540f8d46039aa06c95310bb24d442e540b88ba09a42258472885b117c216540988be1f2421654078dde031418a432f88c60cbaa02c45d04c611baa01c6950d99500619593ff8e5a1ca4347448d88f21232330c8410cc111de4228476a7fb1a5424853fb84fa0b9c1de82baa59b140c27f84ed25994fe6089811520b94fde40487ff0f6d4fd641087dca7e706242d7485188fa1b7c42893eca7e300e49f553ef845608d40d853ed84f202c418253eb8d32124a452c50b0d321b6c23c8279015200e418288a5092523b649a88eca7d308ac11a81b6a7cf4d640a9487b926a21ea9f2c8ef10fb235c43e53e380a6039a047c6bf011d14a632381010a514f8622e884504e211ca9efc84504e211d29eec0ff02494f6e22693d9907211d29ebc82508d94f5631f882d0a8219529e9c26d08e94f4623c84fd0d32123a9e7c69b0db609e4054828f06064f3699a8892a48b49241d79244a79722cc43a53c98f8a20cc40d53c78906193432584b4852b09bc14a41b9908a06e29e2c0b1060522ce4b888b2825332dc37b8ce6824704a41178122950b0cdc1a08a848373191c1388660836b06d411681b8a78705142b943ab88b20eaa9e0c033091e01dc9dfc85911cd4ef62da85bd16914eee019848ea773120c036810b09694ede1d7808e86d700a40c2836b07794ed602580e6a76702ec26f53b1839a072426f53af8c961c4c01481c7048d2a7e2a08535153d079e31f865503ce4eb649c888392f2220a9d5c189036d1f163e287c30d1d4ea6136829581fe049a073c27d0529038e071801301cd0ade13f82b6a74f02ec270408f84fe023a9d2c45d107e0fb423b53a3a7464b649ce92caa7474e8c27984f1223d4e8e975850b22214e8622e8476a73f070c2eb539d89f213c488353438c9a042c9a1539b8176138a9ccc483065e14a403984b4a72f1f2c2b185e8a72b4e5496c8509223d4e56283850d220d4e4e91c850b21b94e4688d92fb0a164b529c7c8df127f250449f538d80924cdc014538b830e09a41f581b6a713191c315865c843709c423b4219843208ac10d428d8d2e0a329c3c6b500be12929c2c267036d4e0e145938180f24dfe44a885992e621629bec7250e914dee13788450e994de613a889305194dde10780e4a6eb0434070537392b6225a9b8c84911c94dbe16b828a851f09d401b828ea6db1b6437e536b84ea0a3a9b4c6db0df921e612f81b2909b23ac426887902a94d9e247870126c723a44adc96912b522969b188a4a6cb1e940c983bc91f323e49b1c97111c94d860d481a5048d4d7e0988154a6bb1e940c985aea6b705549acc89926af257c43c5355845224a44bc888aa6a71c8c3a45351845e08b41978811077d0096373868f004a0c529a7c725065d4d363e385e8a69302e406e474d8c8e1982381c48526911bfe38186650dfd1d1e3a388030e994d2e36c84f50e014d2637780c509c14d1e3e88428a68b19a43655337826e04d4123489fa66e227a9a1c72f0a514d06231872f065d4cfe231832ca67b1934397852ca677061c1f281aea673193429448f7926a23da997d32f114923c64b888f8909321244784007800e000435982a2a66f25c44a648ff890223fa8d7c6db0db246ba99ac97111494cce00380030db60c0a998c189048d253e36d86d924a1246e426891a91e71ac4251484b9096253a45cc84d117122a642588f2914322844b988b490a3134442888a8a65f25c44ab532d92e6228247fc6a50b3a1262194c4630651214642888fea65725c444f5329916e229e4b488a6a64f1acc3665325927a21c64b28870a647098406d82128e2706340c880288e1f1c4c339870e830b063c0c58028830706140c1802888eb117423a408f80e60ae2041c083011e00a255bc5c30b8216d45ba4ab5956e2ad42dd8ab2a64315dc2c19286a63f43dc087909ea63b1cfc39e92a8a6374c6c94484f325254c6e27b850925054c665a98db70b7a36aa98bd317252e142c941531789f213cc946531584fe007c33f82ba851709d41455313900e1ffc0e5842aa6231cf439f92c6a61f1cf439f9274a61b201c402930b80d601bc1234a9186760d145485309809a1262983c4790b0e1232982c25d08d9) (ReplayFast.packedGroup 6 0x236a0b2c16502b200a2a6ac845299150c6416943127a9534e194832f0e520c52a68c89d11dd533e11e81ae8baf1f0426185d6a99b06141df54cb813a048aa64c26908024e82a63c5ed0bd653162ae863aa9871ef43078823127253064af87dca97f0264a5ec267023d52ee0c383bca973012406f436d8f9a0db2493c0fd024d0db60e7836d085d22064938880a96f1f7ca5ac88712fd52ce0808126a9630714a57c7c1083d4c8e12f809b264652ba9cad39503d552be0c181b0a95b08bc11e81b0a957061c1df54a980ce0adaa53d4310ca95296132874ca94707342f554a1846e0482a4fc7bb0bad527646b897ca9374dcc380548b84a2522aa4cc1d70fa617aaa4bc14b03d15256254852b292720442d85491883e0be499f487390e6237aa47c0ff267d52363169478a9174f549d681eaa91306240a481b0a90f03fca3a5485a71e1952a3bc83128ed520e05d80e4a90307ac9d68654a8ff09ac3a6547d84de197aa3dc26f0e9951e6132865ea8ef0f4449554758e4a4cfaa33c72f267d516e3dd85d4a87308f40db54318fbe257c49c542388ba11daa00c15d03654ff613193a0a7f7018c0328246a7e309a49d053eb8452251a9ebc7230a554f1606e93c1803202829ddc4a90b614e7e3dd8968a73b1c8c3a553998e4a0caa469c8d312854e560648122a723118ca33536788c64e62193c463064d4d469fd82b686d711841b5530788f24d9a196c27f06594c162319400984f09fca1141e784a2079a542c4792781263613f945a931709fca184025850200924c4d39527211976323865c930f142c9f8498580664ff2428c0b110a1260ea1c8c2693030d0c542497988aa4f5a4bbc47927d525ce23c93ba92e31b7c9e249698c824e7a4b2c23126a1086e420821a91e711ec479428d84ea0a324a0c4eb273924d634b936e86b309ec1ac428784ea0a1a180c27906010c1613c8304860709e418146558c7e195224fc47b093d129623d84a4875b11641d642a584ee0a92150c27705410a8e13b82a289a311f426843a988b20ea21d3c459074d0a2613a828885ff09e417f435f84f60d7a1adc27b06b524ae22a930488db1154236448f88f2123a471c03d260d122e23c848a892711e4249455788fe155a250c47b0941128e23d84a2894f11ec253455388fe154a2adc47f0ab5155623f85548baf19042eb45178c8a145a42ac8e310a902ce47180b291c3238c47048d391c6234a463c8e3118d08a64a08228910b2504442490b9282242a46bc941125521ce4a0887290ff250443f400f91ae003a458c8d71161227646b889c90d7235c435485f91ae217a45ec8d71179213e49a884e926724d44994915926a2452434c93510d1247649a891c80c32594030496392ca258a484c9651211257e4bc8976925325e4494490192f22402467c979119d22464c1889090a7260c42949279306249a481c983120523364c188cc917f260c45f493192be24c2492c95f124923564af88d49197257c465492f92d224ba489c969122522be4b488ae90cf25a4433492392e6248a488c973122123264b988c8915b25cc456488f92e2223a423c971108d245e4b889168ffb26243fe494b931a1ff24a4c9850ff9251e4c587fc928b261c3fe489193021ff2337c9470cdd223e4a2866e911b252c3374889929219ba114c88f04512186446822890ab22441144853911208a2059c8610165018642a8060801f214c007484f909e003a423c847001d51ce02885990931107622b841c883f115c20f45d58c82175228dc6450a3514663228518899f11f426744d388fa134a266c47d0999156623f8558a8b31204a2c544588be51129a6c6492699198632386609a6b0ba469a541388ba504a23bc27108ed507613f941ca61312049845429890250a29f9c64b27e550b6140942ca82b117ca0a5425890e5092a05c3f728154ede35f93b6a7ab096c9ea53ed8dbe4fb29eec26d27b94ec624293b0a76712149d953c38ec64f0a9cdc485273551c634d828ea71309949c453a7890a4e9a9c3c47b270d4e5e3249396a69f118c9a7534788be4d1a195c46306550cc623183308a5b1934296430f85020c3a189c28106250c461408310a8df121498445e58c92179224cc4810931139624284e489bf121426f44dd890a1372293c64d0a4d149632685248a57193429543bb88c20eea1dfc461077d0f0623083c08ad7121c2b5442f88be10ba214c45f0851109e22f8426857309fc15c42b584fe0ad215dc27f05750c5614083148ae7121c2b9456d890e15b2159c27f056516ce32585b28b63192c2d845af8c9616ba1dcc46107710ef623083bc86df0a0c1b7431785020c5a25ac4830969138624284e089c712142714571890e15c22d5c64b0b5516b632585ac88e31174238447388ba11ca237c45d08dd17b632485ec8bd319242f445e78c92179a2f5c6490bd5196e323865a8cb3191c32c465f8c8e197aa2ac48328a951461f99450a8371a8c9da5407890e506a346c281280d007e346801ea7b7098c9ed535d8c964d729b2c46126c923fe02888fea8db1c943a5546b86ba4f2c0aa5469824e01ac15b432d85660ae435c832c9117222c114546782764cdc9f993b8a8cb00f4248496d82aa4f9424848c392da230aa31c267024d51860979426a8bf098c23a545d84d211d2a2dc06b28a60adaa2cc6a10931)) (q (ReplayFast.packedGroup 6 0x2b9e468826d296e03fc9ee80b92b7a56ccac4867b0ce61b9c15c941d276a0044072844927be383c63186c52b9514b6468826d01fe4f7405c95bd2b66562422e852d17062b3e9ef84771293112421f83e12b6d14b6468845d0a5a0f8423b8b0c8a5b14b413694b701fe4f7405c95bd2b66252456783150dce573a567c8d104da03fc9ee80b92b7a56cc22e843f27be11d456f80db03964c324a4c8d104da03fc9ee80b92b7a56cc0ec8949062a10fc9ef8b0c929302e4ada452d9042234413680ff27ba02e4ade83252b660be4a5b845d15f22bd49ef84770862112421f83e1159e1a34574808f15ce14b422b87bd29be1e3c57788cf919e19144a448d184da52dcad988d12b920fdc571826d2b920fdca5b88d12b125744ae995cd1625574eae483f704da52dca8d88d1161d5746ae483f704da52dc468951b161e09b407f93dd017256f4ad995c907c2023c1fb94b711a2546cac4870f2ba21b1458855d1a5fa55bc29a8b04ab9f02e418a8b110cf619cc362941d276a572aae6c6f71605572e85b82d52401572613680ff27ba02e4ade95b305024e842378801087e0c5433d86852b724ea2ae3d5c32b1557163078bf6ab831a74248558f88ba4e34ac782b892931c5c4a455b98082019cadf941cab4310fc346844904da03fc9ee80b92b7a0c94ad9852d01ca023c024958f830e560aa5bc3f91ab320fc9d04bf7886e52da468d58f1ab2546c46885c72b72208c12b826d01fe4f7405c95bd064a0a5cad980c919d22e943078bf7087e11d423787ff07c2023c644817b1976183caac853b127624e446189010a1e130429683a7198e0d3c261842b03ae337a5fbcbf72b41563e13680ff27ba02e4ade95b308ba036c224940508ea0f843ff88052b824ea26acd51b0b8e56e4ac78ce897ef326421b8ba491a3171cadc825704da4f7405c95b305f203241e193a108de20fc4218431089210fc18a86730dce4ed460795c32b1e2fdc6ac860f29be070446855c385c20b4c90055a1993252dc5d2558bab160b8c16a91ccab17428416b9074aa374f7405c958aa61b007c40287ff261a091c15c951b2b4156e6ac495b9089250141fc85c719d9570600f828100ce5074014867b038e0c54a8d8246ab7309b407f93dd017256f419282812b720f8408393a108de200421f83150d0a56fc02093a8ab7f06140148363077956f6197880308ea10fca6955b9a7ba56cc07f826d2b7211d4401832f275211744028041003e0a0405c80670052566c047883f100256242e385bd0b563812addc7130b6156e6ad993dd017203fc21f94d32b6f0c54adac67b0572004407255b3813a4ea29c6c0b905024e32ad8c0b901c904a60948ce2ab5f012c17b55ad990e56ae1e7817b0f1e0eb2ad4cb0d2b4f1714666551b85020c1ca8d842aab4b16fc2e28de0883f070421b87bd083d568e49d88c3074d33860c98246973f2e7c67085f7174d2e7e2fa860f173d2b862fa8ae082fb05ec0be8c82ab4319ec18a559f838e0842acec5c72631566e0a1813f048d566658986f7161d565e2ae85aaab2b17045835593a976061c1bd81b297c7182c306860517c556466db8b4f0b8a3672ac7c6f7197556361fa88032741562e4219505087e0c54373937cab13112c9ec558787c20cb4ac2c01100320392ac1c3f7035d5606132862b0cb555feabf8acb0a5e2ac2abfc53d0a66376aabec45f0396091aabdc6210cbd544e08487232a2555e60e5842caaef1ffc3a55575970e17d45bd557382d206c2ab8c53b0a6a3652ab2d5651c1955be397810b0a5555b625b82f6aad702e4a045529aa52123aab4c1012acf027409354098dce0c4a223c4472811107e466841eaacb36ec2978ddcaac7558c5658acd0a762a9aab1d5630a7a15046dd55639c1a14fc6db48d191a207aa083c10705620cbaab0c15d02da00a2aafc04101b955762ae85aeaa9b1cbcaa6555b8dda0c52aacc2510a76538a5f9c7bb0fbd2f2e5e58bf30c2e36da5e5c60f0c162f2aaabc909127955560c985b0aaa70d0c60755518756231e463894aa94f208ca53554fa8a60cbaaa6c10b065d552e0e58214aa934d0c3469466a80350040db81b502da060aa00c0870126060ca008028aa8f21544865545908a197aaa1c7ff100655062f5953f846e4ce26aac7bd0f763552a9ec3e927422004401952eaa7752d40f548d1910a2342a5bc1c10f7a52dc0f555398d2a123aa9bd4b50fb954d60c493baaa6708dc2f55531909619baa97c2a7065e08f41df552d8aba4d72a33c10b28cd54ae43588eeaa531b34a93c84b11cd54960269458aa47010c9fd8028aa4308dc093551f84de1982a8ec88303d5546e09e8028aa3303ec092551784de545641b874caa2712b42955511895212e2a87c9291271543644288deaa1753442485509845e1d32a83c22f08e9541642193d2a91b20dca4653af81b64ebaa6ec1c129b9540e0e381c9005154060c485b0a9bb10dca6e53d984da4f62a7fc929120950260e59408a9fb200440487f4a9f7035438094f990d62572a7bc79d103553d6261871d0a2d53ce131884308e953c636694ef90962252a76c803065d53ae01c80d4a9d31f4421654e78f8e187c3fa54e5838210cc0f554e38c1e208c32a545d90725172a70c80b0859537e0e094dd8f7a107aa6dc6e706214cc63259330a9b3210c3a554d792be) (q (ReplayFast.packedGroup 6 0x3d54afd889712b603c46a88f3303be10e473a87011aea3cd427e8f409aa303c41c4837d1e5a3c9c1e3835c9a972e44772803b2c220bf47a58a0b113621ec0a98155112622cc078845f0fda067c796838906ee3ccc793843308720d7c6a887590b1a3d1a614c74f06bd280e5c88a031dc9282e5c88ee500764dac501c6971e9d0bf6b088b911dca00ec17e8e371416226c43d815502a6078c0cd8a02941738dc5c88ee505aa571a501cf3307123cb217ecb911dca00ec17e8f350d3a280c44d936a94072e44772869d2c2200ec43d88ed02aa124c0f185071e663d543f78a0a85fb17bc11f845f100e08c440a845d0d4a577c3c085910cbe3d1c2d782fd03b2280a17ed61117223b9401d815510ea245c25b8f391e82168c3288da70aaa17fc6ff40f197223b947a786971a9600ecb08936b113621ec0788f3307123cb417e8bbd833e054a17ecd4b01ea03c479982fd1763083c22f845d0fe2114217ec2fd1e6a2ef42cb8bb105fa3cd473a8b911dca3d3c34b8d4b00764dac44d885d28b2011c71b82dd033a57da5dece751a960524118823908ba3d2c10981e117292ec67aa80f11e662e447728f4f0d2e352c01d936b112a212c1c48f2d05b61ebcafc42fd9cea2ef479180f11e662e447728f4f0d2e352c01d936b112e256c44d886908be118c22e8c6d191a0bf45d88f55185214242798f4b1e7a1fcc372869f0e2130a65c88ee51e9e1a5c6a5803b26d6226c434889712b603c47998bbd1e46117c22e8c8d08c631b417e8bb11eaa57f40ec87ef08a12ec622f845d0a161c045d895fc977b03c47998b911dca3d3c34b8d4b00764dac44b895b113621a422f846308ba536c188830f1eaa1b4c051850b01aa1c045d8c1d90faa1142078c45d1a9605241188239086203c41088e7503be2e52078c0f12bc63c9a078cf4f17223b9422f845d06ee58347968f4705b62ec40788c2897632e447728f4f06ee3cb421886971a9600ec9b5889b10f658440a482310472118422e8e750422077c5d8814d079e57a45de40f197223b947a786971a9600ec9b5889b10f6584407881550b0215fc79a8d751e9503c65c88ee51e9e1a5c6a5803b26d6226c0f184371e9603c42c08f351aeb1a94b094c2985e230a26a7c4371919352e754838f1a9533be230846308ba33bc1e78b169a973cb45c88ee51e9e0b6c22e8bff17220bc2505c1d908be1174501c1e308a23cca07ac5851e9503c643d961117223b9401d82751c2a117c229846108c611740a98155049603d46ba8d4b19f234b45018775038205ec6b980f12b5503d643d8b911dca00ecb08815502a6092c13a8e1508be114c230846308ba1dec3c08d891416353c69b8d032b5607040bd80f1918a08a407a80f1109d585e3af8784ac2b3ccc1c4819f1e59584e2cb9308ac2304c40978f472c1a3c9ab07c5bf0aad583622f84612c1705143b1836eac131b9438455fb8db657ec791532980060014182932906bd581e6c383cf1a65578e22f845d191a57d4af14b91871a3cb45c883932bff119c7994b91972257d4791845f08ba32341c083932bfe3c9aafac45f08c657d25c8c3931cea0e34796845f046208e4230845d1e660e5c754821103be2e445c98b95079210d433f8775174d581665583c71911536e22f846329b5580e34996018e761bf2affc40d1e6557f605480d4abf7117c23186d30db20c5c0628f3c90cf219c44b55f98da21ce47a055f780fe04447a055f581720c3aaf9c1e102a957c60a99359051957be3588059094957b604f81b6abd700ec0a99359051557a640388150f6d579e3589402abcb1d640998556abc7103479155e18d4a577e0238498abbb1d7ca1255db82de06caaecc46108c6575e03382b2abab115c3de8890917f22fc46c55d3807e122cae8d4d10515573e140827f0655573642194c8ab9720ec3a255c98f7a1f7aae3c03b050d56f6065824d03d556e6420947cab6f09ac0c4865f2b6b20042d855a190061d32ac7c6e70e11561e11a85ecaa8b06240d8551b900220443a254df808a00a2a3cc26908dd4ea603d930da6fe0a2a6acc057006601ec9df848c9857075c3e985e897ef03ec07e8028811b18ac41e9478810307240e3808d010200a220ec1c10f7a1072577c2712a892ba641185f50ca92b9e2f984c30a5e4b9a567c79303020eb24a4c26d119f100c6ac4685886e325a00fc26d08ba03fc9ee801f267e0ca44018475274211241fa958688ef183c0f5401f803e2344a8d958908ee04a2296c8012b7d007e00f847784da03fc9ee80b92b7a56cc22e8ace803f546c468801f19c5041e30b8bf6803f234413694b701fe4f7405c95bd064a56cc17c82812b12117400f83f7274211dc2378801100a10c4224843f19ca0c5433d86730d0a1b9cadc93b52b42563c08395c71856233c631401f84da03fc9ee80b92b7a56cc2968ae710422ba41f0845d129211d49d4801f01720a040208067283a4c34014867b039e0c524a4c26d01fe4f7405c95bd2b6614b4573882112922ba2467c7bd08ae20845c68c23188a537c3c788ce95d3234413694b701fe4f7405c95bd2b660a04064845d274211dc2378801089210fc67283150cf619cc34295b9276a2ba45c68c2b04962fdc30b8c3e95d30f5cac54ae791a2562422e8ae708ee339a573c8d127ba02e4ac483e115ce0c5421f93df19cd) (ReplayFast.packedGroup 6 0x3996a85828a8cdf117c230846305660ad400d900086ab117c23083550cde3e44732801b1f6b1d841b74e659f22118423182b305760af43558fb51df639947fa4fb588be118423182bb0cfa0dbc09c82b3057a583479990431f6a3bfc80390351d85410e78e90491dbe40d601f828d0b02542a7dac45f08c2118c15d867d06de04e435582b3057a58347da8f0f1d4a160401e84912c22239a7dac03f1f693e46799846108c63ddc7be8eed1f2200fc82190350565410e01f80671c7a0b747da5035857a3ed6b09828a8cdf3fbc78b8f8d007e58341c190431db216045c8435586aa3fbc78b866f1f6a398280ac0b9062d3ed6799901100b23c5c01f905708c2118c16a828b1126226c424885d11da01e44b9810d021e13c474d902301763d2c15d801101c13d2e33d86ab274e1444251466f807e415caec82bd0516226c47693d120690d5e05480d086ab0d541ab961d0cde391c7fa95d9057a399639d8e4f9e960a22337cf33007e19bc73290152bb20bac15e8fb5051a22544258e3b8f5e579a337c03f2c3a57f472796190cde1b6cb0a8e3a9caf3d2c9b5466fabfa393c33787591cad393e01f961d1c9e5856aec82bd2c29395e01f846108c6588415e82b3056a576447980190cf6395c42484e311ca176424785071cb9588601f961d2c2919beafe803f08f2587413d866f111a22a444e88f3057a0a32479cf3308c2118c15982b52bb2015400c867b1c96393c270851111e55876799846108c61aac35882bb00ce392aafec4f1007e57ee9b588f7913623b4247435786aa3ccc23084631df638c477f8f1d2bb2019c35882bd05761cec33e86cb129a25444ad83571e0613c49b6435788f209ecb0c8ee90db6223c1ab86fc86ab09ec799845f08c2118c47b82bd05ba0acc15a8efb1dfe3c7402a80190cf619f4355847900660c5c77486db06aa3c0c270851111e6212445488e50cde25cc1abc7592c3a3c3a1aac6db08f209ec22f846109e202c424788e5111e211c1ab83551a4523de79988f71fa23bfc80a803f0516226c44a885d11da212c248873b08c2118c36586d10d560aec02a85c500f523deafe8efb1e3a57ec47b8f02abf700cc358805909e2123c47288ef11ce212442f95fa91ef00cc358805908f609ecb0c8ee90db623dc4a988890d9a1d3c3ac8f0f2c3a123c47288ef1092217c252961f8b7e01eab0ec46108c6141c2858f131ce216342ec80bb0ae2138c00d961b8cf60aea47bc0330d62016447b885d11da129403d85b9092157f63588059006257f2b09c6b12c25586622f84630dde031418b56158516584e44a9611909657fe39d86caabfb0a2c449889b112a212442e95fb9096129403d85bf0d9912b635284acabf313ac37e4f5591260a227a5d4ef0d9512b6078846108c657e415984ad013e3d52256c0f108c2118cafc82b3102a3ccc11f85b1095a201c1188f4b0f4e1d3498cd5671b4e56745a54f4b902a3ccc11f85b1100e08c47a582eb0f6e1d3498c55f981e2019c7a555f782262a92af8c19d1e45578e4239378aacf168498c85bb0b7e2d3aa78c5cf1789407616e828ca00319f41b74f55847e08c40d880511eaa12627fdc3fd1b5512b607884ad1e953eb609781529f47246c47a4f838d2e53c41464f6980620a327aac23f04623d3e0b781b09e973ccc25e4f4780320382256c4ad1e66576417582e9057a400481a8fa31e121ac43d78f418d2e1b3479ec955113a0a2279cc5bf0b8e2af2565cac1149616f45654f358c8a03e41144f27833a01ea791c12f2be13a1e44d887b033a054a713c759111d12b6799845f1032090c23084630a5612b4a1484990022004c00a802b00a2011c02682b305760af433d867d062e13841b78e2709da3b1c7fd8f691c9e3c0c7c1847b04f202a402c812f1e46571a713ce9b1cd63a1c73d8e8b1c4e39c473c847b04f604bc02c80b1051a3c8e427889a895b12b47938f23101e08e42c885970bd13c9e40382310b2e197c79384e91e663fec811823f1032201c40a85b10ca2164480e874b0b461cfc6fd4f3388c2118c796c6bf00e60aea793c4611e4e023caec84bc9e4f090c1189567209e201c118865f095a20547938e5d05d61edc7d687af2afd3c9e8278239101e17ac40382310cbe20643a581150e7e2abc5648ae7158d3c8e230846309ba137c33d8019057512b640c824308c2118c29584ab095a0aea754c6e52735385634d936b26e64d2a07ac01901bd03c607a8ea91c2a03c2772c03f0d3a124c477889d26d539d6449889b112e23c4434895b09a2034429c86fc9c6f068403d4e15871e0e54aff8f2c9aa302ac44d886901a933d634b803f0af22e46a85936a94171ac424f42fd8bb24e6a07ac2fd01ea584467a8b911dca00ec505889b10f6053417e8575100e20542c3857b1e6a3d1c6ba86a50ebe39d40ef8f331a970e243f887b70f0933d617e85750b0e067479a95e11c6d280e39d86fa85fb58445c88ee50076282c44d887b02a658546a8961105fa3d2c505889311662e44772803b113621ec0aa81531406352c7aa95fb112e256c0788e1508be114c231843308721bec4178f231e5a0ddc79383590eb21d5c3a9817b1e8e0eb42c688c319ea1c644a24f23ac22282c5c88ee50076362644d887b17793546b0882fd1e96282c44988b317223b9401d889b10f605540a98a031a96)))) (q (q (ReplayFast.packedGroup 6 0x12b27d4d37307063efcaf48ed9007e58341bb8fa90b023992af4c2bf01e151860959426a6e73efc7f753298636119c1a3504f81e2118c22e831b08ce31b2821c2bf0515408e18d8348a02b117c2319014a00f0b047324fbf87063efcb0690071d9e15e4808c03f01e20b14805d50b0519401e7df803f01e20b141469001913623b47e8c58709213efe07882c5051222544258fbe9f97119c61a4fbf81e21acc16286cb0e7e3f6a7dac31b1ec13ebe22f84630dce40527c8c5cf09a53df6010836e9ee70a247b2d3730df93d2e35887390d953bfe06a860326953b0e3d786cc9d6b1cfc3654e8b881a4ca2730ce792c323a2a364c73b0d91397635886ca9c971d2c092873f02262aba58bc33d068a2c5a723c13102a538563eb8e149c870f1c53648f791ee0a2a479c1a1209112b622f84611f690d5601f8e6481e312b4078835511e63ccc25d4e3d85ca00cc47788e710be212c03d83cf280538ee1e78e2d87aa31f26afc67b0e212eb600880e691e70ba4aec4355895a0d54337c66f0d2e1a5477d466f9fde1a7478b4355895a03c47998355175a19bc7f79011007e23cc8008e6100b2357c145889b10ba23b403d80790922117471683fd1c7617146554e3b88c60ce42e28c769c5b118c22e8e2797f20ce45ff4d5f85aa3982479cfaf11e60af416c95d91cc123ce7d7803f1e664044145889311364cd442e88f31cc2016403d9043032a3b646af869f0eea0e0c1ca8f8d1f96536c3888f730dca10349f690229abf3ebc230845d05ee260a479c03f0516226c476846108c6019c15d86710cfa57a424885750b065844827466f81e212b45d683550cde1e9c6af869f0eea38b44798e2d08c2118c01f828b1f2222544258e3b00ea389c35582f7056938ee799846108c6587472586c900ce1ccc15d8e318cf61c22716c2bd05b60b74aec8e429abf03c42568d5e9c4f00fc14588951096500a337c0f1095a2eb41aa846108c619bc2ba8e27007e1244477889d05160af415a86710cf61e043884e27895a03c434f878111e60af416e95d91c8d23ce0788f33095a3f4435888f3112a212c36587330e1d23ce2308463051600c4723871100ce586a337c0f1095a2eb41aa866f1e7a23ca337c46108c6117415e82db05ba0ad4aec866f1c8619c433e8e471c7a0e3c20487851c5a06543f6812f1cba1624a1348f381e212b479988f31fa21ac436580f1095a2eb41aa869f0e6633bc3b687ed0e1a3ccc7e8847b04ea203c22f823908c2118c33d86e50dce0aec7ea85eb1ec2015400d8067016215c41b78e4705123f847bb8031112604cc4234cef8d3e1e14341870891e703c42568bad06aa3ccc01f828b1136226447688d50922123c47994db1eca33bc7618383072a58947be8fbf201610343098611087933be34f85810b12401c805875f2c2123ce07884ad175a00fc145889b11da124435886cb0b0e03c42568355175a3e44358803f0516226c476848f09222174449884919de23cc71690010f5e3ad2479c38f0e66118423188f300ce0aec338867b0e1923ceb128e5d09de0bdc4794cef80b241242dc84a4975b0d5477d8f1708f2389ca309629175a212447296231d4a0e3cb128ef11e2638ec718858313092eb61aa8efb1c4e3c5ca3096291e663bfc3588cef1d4a00f4b1188ef10fa217cafe8f130b123d2c15e86cb0e663c4c752845f08c2118c34f8bad057619ec33e87090fde3bdc0f1961302a92eb615e8f131d4a3ccc77f82310472118c02a80671c62412403c819b1de20e2477b821503c60cf45d655fd86aa3bec7138f1728c258a47998eff0d621184231869f0fda1e1433e8683056a1c2415e87330d953d2e2308463056a57f433e81952c2933be1aa8efb1c4e3c5ca30962919de58947894d5f9e66400425d4cefa8c2357c7998eff0d620e3c7a58ef111de217c71d8e3100b20b94af386cb209201e40ca83d5067a33ba71dcf331dfe576415e8e3a9abf3ccc77f86b1006638c48008ef11abe0e5477b56299e663bfc78b86b1129a254c42488ed2c463a94b148f4b1e254c5637293a69e973ccc77f846108c64c5413f869f071e0e547788ef71abe1244247857d09de14247878f031ce21d7c09d86e501760124347802900aa3d2a6afcf331dfe203c11c846108c611740008039006612947388e310b42019c15d84670cfa3d2c2b78f030bda3c3c27785cf1abd58a64a988ed2c463a94b12c69f2c49589e1058176ac4b1184231838f0fda1e1433e82b50576019c17b5623807a1244b10c5810b123c3c789875f2c3f1a7cb08c7ed0f0951867998eff08c2118c2ba9461057a58447188067057619c433d961f129a254c42488ed0922122c00080391ce23d2c78184ef1e26166c01e8ea4ac3f1ac436587330f021c22b0ac45f08c2509cb09c12b025e0dbc77654618aea19bcafe8eed032a05bca308ea4ac231ac402c857508f226144728849094a239c42588ef10be00ccb0f95e6abfb118422e898308123bc2713cf331dfe3c5c23084632bd240041fe8e3105660ad43378019003619ec33e8eed0ef6117c23183171dd209ec02c86b108f257f447288490946129428885a109c250447818f0f0dbe389aafec479130a0e3c9d4c5871d493e4601f8f910515412602c807aa08700ec0cd82d9275140d63af813b0b2a5042800c2eb2bb13e4644a884b2bcd) (ReplayFast.packedGroup 6 0xae245bc6b10d992286743828a8ea73e8c2aa46c989f21342337c87d02a5114e25a8069097d10f601080e488771d7c14fc5d928490a7601f95c0847f0a7411f83db053e1a74b08429f8d3a00fc2ba950a853b08fc1ed84ad01e23ddc7408ebd053a0e747cb83891eee03c475e829d073a3e5c097803b1f760a7caf486650cce1a6c7fa8faf1ec21034ae3835f053222dc4538300853f3eec7bb8ebd025e00ec2ba88931136225448b887b109605540a981e3032a3f9c14f82bd025e15d4078858d1fc21d642ab85bf0cde4c9c7f7429f88c211743bd8408853b03c415f803b025e03c421d843c847f0a7c14e823e887b10f4449828b0cce198c1ae88a1054110f699588b3175510eeafa8fb4847f3a04256823f1eed0d466798f60847f57d47b08ebd01e208fc118846108c60e247cb81b3073a067c18d8b14853b0a7c1ed84ad01e208fc1188461053a39ec73583891cfa0e740d98587033e2c8a17dc85311b10a7614e8583053a161c5d88ed2853b0a74afa8f5905f60e247ae42fb81e211841ce8c80853b0a747c6869d20210a7621d80f108be118c6488c7106a20bec34e803f08f209dc14c829d2bc510ee2308c8085ff04cc17f43a58d3a0d4e01f936a86471a74190c03f17210bfe3ac8558853f0f6c14f82ff1f750c5e79a894685ff3ae401f869d200257a214fc3db095a03c417f8e811cf639ac01f869d025e4dac449889b1132225c44a889d116621ec47688d512b6212c14f835f0cd61d3c18b8e9f06421e9c74d82c528050c8634f961f0f0a3a5c3ea81e308790c5e99a83a51cc213c42c38492853f04bc14f858702a90a7e2068e611cf204bc23c846108c611740f1843708663a5c18b8e9f0fda34dc6818353053d0c5e27886d90e010a7e078827708be118c14f829d111a211c36980a3062d0bfe1ed84ad05fe3af401d8f7701e20e6419083231fea1a6caf48893112a4cd442583a51ec2405433986830f0a0afc3d38fef0d661b221d2c0f1081a1b6c18d830086473ebc34f8f61081a04bc078845f08c60afc18d95c71826224c1fe88b318521e12190cebd01e2117c118823908c61f541908ff51f5e1fb47b08fe7042a10340f1831b17510c8601d8e1d0d3657a44498899112e4cd445988d512b60c847b09619202a3f54369870109d63f6a190c12f01e2114c20686db06020c141af843b087a0d6437d8323064202bc3a98757105e07741d293ea85ff00fc34e95e9113623b417f8fd11d610bfe01f869d2bd2225c4ad889311664cd44b6858705fe3ab4b0c8faf202a3b1c76f86d309e2580476c42ff881a33cc18082ff0cda3486006835e99e70c6c0784c9b8dca1c424b6c69d26510f6e2568efb1ce20f6c4b68c9b1d4a0e3c7784c9b9dee3bb464d81d9007a04bc2c3815510ea4d5c45988eb2bea3ba4206835f0cce1242678c35f117a223264dc5871dee57d4774840d08be11746488b93191a1e045d9c439193525b62568efb07b60e24778480f8a0e25da1edce7112da33cc5d985751dda03c41ce83c308be118422e8ef707320f6c787848702761d7c2b8880f19e23ba2407c049078603c414b880f0472118422e82812c3202e42f5802904160b1c23381771842021c17743db81e20e743ac813306ba22d446482c708ce0f6a679c39527512ece9d48cf31dda03c41ce8bb30af23c3a5dac6730d061e125d9c575176a1d7c09d85711e3a082c2ec8f03072a13c477b845f08c211745d98d2b0866348a679c7a70aea33ccb108ea499e73bb47d78ee901e20e7422f846108ba0e5477b8cf1881a119c6904bb58b063c4a4b6ceed01e20e74738880f047225b433386991e3a33cc6928d291d4a33c45da8f0f0b3604cc78985e906ba3aa445d8f03123a173c2ac4d29825e00f40a993cb06b93496078839d08c211747164cf39f5e3ba422f845d19e6103477b87ef08a20e540ec8ea5025e00f4a354cf388be1184694877b1a4925b677680f1073a117c230845d12da3a9469c8cf31a5a34941ea8d3f072a1dd477b84351a8133ce776896d1d4a03c41ce85951e1e04cc6798f089a733a94078839d1a7204cc6788f0e9a733a94078839d1e122ed4679c5950b363c3c789875909f60d74a1a848a976b117c230845d176933c622f846108ba16545dacd2d164634941ca81671dee10cc5da496d9ce23bb401e812f01e20e74163896d03b20554afa88751dd24cac459831b17570a84335835c92db3c2477680f1073a2064403846112da3c743a484fd0e7a34e24b6ceed029203c41ce83c308be1184231845d1f5e3ba418d8cf107321e0422844adac1a12b474983811df639c4787838306ee0df47528ef11dee3efc2c095f51dd225b4078845f08c6117418d846719e633e45d584370f02340a4b6cea5007a07644b65373ac1e054a803c31b06053a4e2568e930d2a0e0478b4e9387023bea256d60d01e212b434e8fe106ee0e0c7cb8ebd058200ec7df95c7113621ec6c4c57b177912b6b0680f107064dcc01f8d89095a3a4c735858106ee401c73e5611807e57a6af4828a895b12b4afec021002a0382994d5e906a93ea600a802101bd3b3e24993630df936269b983831f523624735960d1d9e03c4160810d007e0df41458eb91136225c47688af0af2124c9948ead2c323ebc76384f11dbd36267d493730b0e3efc078803f058236241454fbf8256)) (q (ReplayFast.packedGroup 6 0x2b645968edd02ce2d527d1c80510261eda5aac0371d62416c34d8f911eea02a436d8b5510c621ac434933512ba226c18186fd066e0a2a7c8c6490c9a3e3606286ef09c92d5601b8eb120b60d5c5aa8ff31f1a398c08890389f1b23447aec5a3096e404a5aac47f0c8e19245aa85750afa41445b6c7f10c692d5605486db006e1a6c4c388e511de4cd444e8303066a0a2a596cb2d1d62416a596cb2d006a04c40a4847f15b2234412082330362168c2bd9013029e4d5c25b88eb130e3fca596c6470c9207640f081df20a23f343f88636964f4d5c47588e295b32d543ea8ad90c8e192431886370aea076459385970b3616347f98edd208e00f447181311eb92c9e3248ad90c8e2d543ea863111a22db475890270ef6191c3248b2709862cb2593c6470c9a2c9a5aacb5516db2db481c4f1da0b63b1c7f98f0f204e13e46ba8e9c9e1f192432684df09ba004c33984989d8f3c3c278902696db205c40286470e862db45be8b4f0a622dfa5bec52f0a6a2d425b6c6470c9a2d6c5b2cb470a762d72079c0f301ee211a5aac6490c9a3ac48138b6516fa2d842618b5496cb1fb456c4b2796b616ec5af4ad9a0a2191c3248ad915ba2c9c119823b16ca0e3c10a4b6587122c9a3edd4d70fb52d1632586491d8d2cc62848492965b2de42dd8b7a95b32c9c828823304762cb43f7838f042a2b62596c80d100a0e243fa4b27a0a2191c3248b2715b22b7656e8b2d16f2183c5be4b2d8bee180c5c14ad98c8e19243c0876d280e411c2bb8b6516ce17dc56c4b279f6641444068241100a08cc11d88130c922cb47e68473042e08540b983831d9e0ef42159047164e1fd475490270aee173c5b24b278c922c9c59e8b31086a2df2596c2410c8e204c324844f06fa11241de8b2716f22c9459e8b7d0792181c5bd877b16c92c9e3238649165a2e0c59f8b270bf60f245b3877b17012cb62fa85f1168a2cb45b683c90ef655d2784c5a320252346323864b0c923c244688b6f16e23c7482885f50f022dda78ecf1d1fe6193432588d116ae19245b78b4b09863da678790269e3b165c7844eed8c9619243238df30c9a372c6d393b31dd92346784824104662344aed4f098c8e192c3248f091e3a41447b48df30bf2369a7b4d0510c96192430285f11b493c7678488d104823da478e8ff320723af447f94489ed3192c5844f1d9e3a192432386330c623ecc402864b0466082c1068e9d1f9a11cc3f6905b0a16119c6ae4f098c8e192c3268dc11bc23c246cc4f359e6a3c7678e8edc9e6b3b3c79a4f5da7ca053a491c5c91246239a468c8d11eb3205c402874a9e73082c0714f0f8c9219349d98eb11d3a142c82d4ef789ba409a75ec6470c96193475e8abd154214bc5544ebd8c96193475e85370a7a363275ec6470c9619346e585331b4d2346323864b0c9a3c3c4689039153e372c29c8abc91a3234475e809b0c92192c6d28241046606c447f8ff31dee41442cd8ecf1bbe3cd62bc90469def192c32486471be618143068ddf02d22f9275ec8d10482191c32582330c92193475e8dcb1b4e130c81393b309ba3ac404d8e9d0ce6416c286850b1dee414275ecf0f0c96193475e85350a76363275ec8d1048208cc04d8ebd03613c762c08f139db2411a75ec8d11e1e20b432586490c9a3af49d990271e3a130c78985f10bee36640b48bc29e27193432493b3204e3c7426180c90292192c828820b1e262f0a78ec0c90292192c3268d8d0be641441058bd11e27070c0f34ebd9d7a2342787c6470c9619346fd8dcd1b523c2629790389def3fcca3981b09d7b0914119809b024123463258817100a234477b8b7291a3192c75e8af30c8e2dc440b824506860cdc1a08a4516322cec468933e9d7b205c4028ebd1def1d14326864b16ae19245b78eb11ded3af63258817048a2dcc7848e9d1d7a398c175832f16320cec1fa8b3a9e1319343258b570c922dbc9d98ef796963bb626190269d7b0324122864b046601d408f810f148900b6016810f261a01fa74fce9d1dda3a7c3d7838f1cfd3a7e7768f031d7a3a7434a8e9f12a623b477b84909e0715d42bc8ecf1d293af674e83971d793bde01f8ef1872e39ca776ce9d1cde00f434a85870922239c42588ef113a3bc474f82e11dd93bc6737803d0d2a161c24888ef113a1ebc776ce7f071a0d4c7394ee98fda18c2767c64b0c923b3a76fc5750b023a5476cc75f280d3b4e10886329d9f04ec2b64ec7890e4f0a75ec2d71ce53ae61cd835c9d133a24a2a8e769d6319243268ead8dca1372752c6470c921fcc3184e9f8d2a192c32695e71d1251549938e769d3732f465b85f519693a5e3e981d708593a4e36c86991d9d3a1e1348405274139f613f827d05e12b86222941495bb2b745708ade9cf720ec3db43ef87de0efa73cd5270d9539d634a8e718f5e0b3c3664e6b85c657fa730c22b29412b2e79c8aca9c5b102c18a4d4190f624749b94d3f80be0a8a38dc2a3054a1c6c3c795509a7302ac27b8f9090c302ac36c8e7480c301844304d2b8a9217bc6954d378fe63492695c5e50b9e13dc6cd4d258dce1c42691c6e70e19340e0ef935b26d533ce37284e099232d242e38d9c98531bbc2714c138d263d2c5d8d4ef05152eae28287390df92ea62828aa4964718c40e6863a962b0b747b4496d8db21ce4afc46c981561b6436448d5875e) (q (ReplayFast.packedGroup 6 0x28947f981691d3a00e42ba88a509e621342464969944a3fcc0b48e9d00721d442ba88a509e61234477887d0c9619242e79047090e4f0c2ca8f8f1dba04bcaf948a5a04e3ed40b48e9d204e3e447ba80a904f228947f9803908f21d442ba80b11c4618f450890510b363b740cc819702623ac482d850b12ee2394477884710d602a401c88a501aa03440e287c112d203ac9aa4a1182d23a745128ff300721d442ba8b55091a23bc43e886b14223b745aa81691d3a3e447ba80a9144a3fcc01c80d503ca0e547e64a1182d23a745128ff300721d442ba81e126bd19be324864d276505a65128ff30c9219349d990270cde05a228ac849122e155c2aa866b0986127a0b4c751185e41440b48a131dda193432493b3204e18bc5128ff30b363b7401e858d208e15d40588e230c9618f45428da51b5a28446c688e50ba61452509c64d0c921d4461790512766409c058859b1dba06747318a251fe600f42c6904708f215d432385bd0b464dcc809905b00d24f1c34c8ec70db21aac2488a131b5e23942a7888e82d330bc8288a251fe61d4405881950c8e370c82d8ddf0ee63b1cab381689bbf30bc7d790509b87191c3248d2d8fda18da617ca251fe62d5454288ef113a34b41cb8f1b007e30ba696c0b116aa2a14477887d0bde28947f987510aea192c3248edd0b3e00f40cf848727863ecc7c7812f07123f340f18154985f28947f9869d0ea202c40ca8241100a08cc409839507060e3c3bd828b1f6611cc1de82bd13052a165128ff30ea215d424688e315092d565128ff309de3da2512c7510b22411c058859d1dba067473184b72026168c2cb90510c8e192c81c86511b4e3bb42818e9c8ea31d447f986a511fe12640268a24965b2cb4323864b1bca16f46f74b2d8c8e192c56cc5c72b49289674e8ad91f9a3b6482380b10c8e192c119823b1dba08440ef857b14492ba66ba8647046608ec32488ff1da52b6656c90510ea23fcc57488ff1db92ba63a88ff31db2411c05886470c9615fc0ce8e63096e404c2d190390ca2378256cc6470c9223463f886308ea33b64823857911a21d4401e8a85807e3b741cb8f1a91a31a7478d838d11a128965ee85bd17c123460588241100a08cc4098fb307023e3c1de839707263b747e684730336398c46883cb07a234b2468c4671a5a30bc1ce82e91ea5128e02f86b509451d4624888e509123b64823847f0c8e192c324864d0ea237a46f08dc5144a153c5aa867b0d56223c2648ef68ea302c4323864b0c9216f46ef88d11bce17d431890508a2b1eec41185bd04ae245c23f8131032e155c079875110aa250c4a5851515d1234605885bd0c96171c3ba8de48cdf139c81c4169832a191c325816880b7016c4234169ab3a369a058c1690162411a0b4c16920a23c4c59690271eba3fcc278864b0c92121c9e18f8f11a23b7401e8589025e19bc4bb48d19fb62b620b4cdc30162411c2c78fad1db902c659690271fc202c47ba828101563a7405180091b863c4c7ae8ff30d3213c456c88d11e6a3b740b4816d0b46404c241956100d2398c54280de9e6b3f8400680031e6a23bc43e8dc30aea054a986c67306293f8679a88e511e2370c2ba8f13165a409c7ae8ff309e21b642698fe11dba3eb498690469f5b3d747f9803d1e6a23bc43e8dc30aea192c324848727863eb47c7530da61a40e27f0cfe11b854c9e03493c69e6b370c2ba8f131eba3fcc34c8b2d204e371e278848a9b873c4c7ae8ff30d321bcc40b88050c96192481c87431e6a370c6e3930d208e3b3c2b694611db94c367898f5d1fe61a64596902709e223442a8854f261a398c99388e509154c9e7898f5d1fe61a64596902709e21b6423e864b0c9a23c42688513202651540348f53278e09dc355888ea61b3c4c7ae8ff30d322cb481384f10db211f4325864d006625cc47288f109a2144c80994551ea609dc02b88469b8f3cd47898b2d204e1934265873d1b8d3cd67ae8f351fe5370e32686491b86191c6f48817100a40e43a1930c9ebb3d7482390118b223b627aecad911a2090411985a3202612dc47f81b09e272b64468824104663c4c8088f5d1fe540462448f130aea416c596902715b22344120864b046619249938edd036200f49b98487278616347c79051025e13bc80853738d3e205c40290470b3e168c3f6901300d24f1c33d93298e961c22993cfe11e25357e3388d5ea02b13a432885131b213c4e80a8f12a61b14d46f55015a0b62cb481386470c923ba482885cf0aee37a432890389dd3191c3248ee89ebb16442ce8f5d208d40460a9935711d6123278ec7ed1e39400635094729fcf13cc2494fe182de2b627aecf5d03613a960648647046608ec32486331d4a08427edc16f1d9d3f46323864917de16ec5f84fbf8b263b3a1a9d4d106a52cb65968fb5a08e3c2632586490c9a137c26e80210d0615ca337c66f11dd2cb6324864d165a4ecc74e4a85821a2a125aac64b0c9a114c7844b2d965a3b741cb8b549f5f191c32486369e3b166c7da4b559f223dd40548ad9165a3b74758905b0db6191c3248f1b0d3600dc5aa816f1f5e3efc31987d520b6076478e94fa9f7f3ebc0b78fb58c8e19243184faf9f9a416c064880d100a08cc11d90510fea085c3eb81e5174d2d565968edd1d62416c323864916aa143428590511fe608342cc863296ab) (ReplayFast.packedGroup 6 0x3522a5c055019e152c78e8a0f872e3c822a5c0cf00aa003440b88050de61d142cd86df141e1cec2a54a0f872e3c422a5c64b0c92333c66b854b19b91c06323864911de23a44358700841b083431948d18c8e192444d889710d21c064ad80d50e0207643ea86348e371c6c2cd86df203e226c47688d115d23f62468c47f0af2261a3dfc6b300ae0b44151478989e63fe238dc20d0c8e19242cd8b6c8df31b9c18a46df8b1e3b3a36ec6b30d62153677394551e011346279848e82ff54ac24740cf9d92033c76685131d9a03240068817048a2014119864d1c9503de32386490b2e234457440cf9d92032412282410c8e08cc76280cf1d8212dc71781b11d9a048408884ed14823af42de8aa2819f0154764817f0c9a192c76294551d5609dc23e800d12ee032432382330476192434a803909e6033c24788ed1d4a3b8c36c80f711121f543a78635280e0844768854d0e35033e0068ec909e600e434a80550aea124c06787d501ee1fb477140f791d2256c27986950db21cec37c40cf80aa032432382330476192406782110c6d033e76484f30072003434a85750926239c42588ef10d6239447888ed1d8a01540bf864d0c9651547558277015611f44bb8e110c8e18f432486dd111213443df86df0c6e1b3436581d9104e1c5c067853901ed1c6e764800d0c9a192c76294551d5625dc27980390d2a124c473884b0e761b7c36540f791ce212c472932b0d9a1e244a3890b0a3203dc07c82a28dbf0b3c1628a0e8dbb122476286d90dbe3abc771864b0c9a34dc338845282ff02ac2f780c9001a191c119823b0c92193450881d9042210c45098ec10d2a00e4279817f0aea18bc2498daf1b1e36cc47288ef11e221ac26980cf0db21b7429b825b294d05fe762823304760324508821114263b040068805102605fc7178069278e19c433e8d4a82ff13cc01c86950c9a192c76294551d5609dc055847d12ee384431e82d100ae123c47288e71db24cac478884710963b4415284d302fe04cc36686cb1c7a1b74413871a9427191c324859711a12846323864914223b042cb86329423003405586470c921a5401c84f3091e239447884d30db234b47714a0f9d6e0e1475349778c96193435986b11d56515476248fdaa8e145a2a8c551093a211a452c64b0c9a1acc35888639e6e51547e945fd858a0a322a7c49b09711326028945882c3192c32686b30d6202c67a69455201d015600680b110c623fc45281611fd613cc01c800d0d2a3b6482080ab08fa192c324864d06a636646cd8d8b141e124c2a7855109922394423888f00aa127447e43539db215e48204161914a20344bb86951422160c0b042178c8e19242fe835282c313dc76c80c902c2085c8264a118afa34aa4bbc4f71db219247f289698b9e32d210bc647046608ec3248d9b1b3a17d42fb8da3042e2f02452ced9203e40847ec857d0a1232c210bc7ef042d218e76c80c9046608ec3248ed71d92084c76885cf10c615dc5ef48639d923b5c76c8ed10b9e13dc4068d2b0c8e19241a9c6091b5d02c6064800d046608ec0588ed71d92084c05584f70aea218c48b88a51d4e1a5c01b828f113621a447680d5092607947608ebb0b220df476883531d6522963bd8393071a3aec75b81e50f5e2e92431c77b015613dc324886311260a3c7538393071a3aec75b81e501aa00e476085911da2173c3d78bf0851f1a5c14743538b9e0bfa0b0c50d0072124c47288ef11d223c4435895b114902c600685750b3a16540588353015209e40b0904120423fac23f86df0d2a00e4279849311ca23bc48b83831f1604cc3ac8557001e223c2d1805511fb1aac9e3900e82c300342ba859d0b2a02c41a980a904f2032411d8245018e23f480f8fd90d2a00e4284849311ca23bc48b89690cda05841c18f8482c3165480f847f0aea191c325864d02660bfc2ab800f0b4601547ff93c70906515434095611e7e015c72880430052406c0b095670ca21dcc5e386031b7125a648b847f015209e41c18f8502661d642ab800f111e168c02a86ab278e3ffa47ec6df12d23f942e788fc92d31b7c27b86950072124c47288ef11e2227469c8397126a3c42426c40d27d90d4e7b18f6b1ede3dc434a80390b9e3f9c472891705fe0e0c7ad40b18b2a16742ba80b1109a0d4c7f28fd91fd6173c36c88fd9a7223f448d82ff07063dea1a9c00d12d20d4c1cb8f1486a711e41a9898692d311e44c388e912b623bc43588e511e2142c01c800d0d2622941cb8f0705ae574a452c0ab0db2134c0558efe909b00348159055209a3fe427985cf0d2a00e424988e5122e0bfc1c18f92816316542ce8575001a02c41cb8efd1e2a3c44783869500722cc43a8c5cf11ca245c17f83831ddd02c634f800d016215d42ce85950192192c119823b0c92085c3a88fe51fb23fac7de85cf03ca2f943bd8fd08ea300dc34b8b9086a71a5c1a941698d3e02c63f78d24801b28947f9800d1e361a740b48e9d00721d442ba8b90801b02c4452800d1dba067c1c68fb2801b21345128ff302d23a7401c87510aea02c42ca859b208e41445aa848d11ca23bc475891710d624c406a8619001a16f42aa48a5914a0e5c76e48a582d23a740ef83931f9921360b48e9d0ea202c44b490510b363b740cf8fb3109a077c1c48fcc909b1d444b490510b363b742c690470262))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c18a4b91a64e3cec17594a917220e347804b91972200ec00d900517e31a5c16b8bb111112e4600d8817048a03347808697267e40142a88f911112405c7ff895112b625b20b0d32702c126de325864d172125de76c8b54914b00f424888e5116604bc1ae95ab284d1b76325864d1c3e515470941619e760bac03388d4803705844db86b10d66198c33586ab0c96192436e8b55090e4f0c3c48ed90b221d7c4bb88a50ae600f4095801b0922509c9e388e5033a3cec7268f8111662fc25b6c85910ed2cb601d81528dbb2cb42a48161136e1ac435986630cd61aac120823b071a0e3c1bb83890dba25dc0a3803b02622db40a9887526ae22cc44c828b05ba2ba425b8f3b1f022fc675c8a0e96db00ec2408817048a067457484b7008e3cec7e1827f05d6019ca548d030052284405c933e965b26dc452838d19ea1b722bbc20b0c65058635886b30aea3b640b08b550af222920b0c5750d621acc76c8b550af615dc02a81611aea28424dbc6b10d6626dc02a8a1116da2d5459685770af205846ba88a4965b1acc3588a85136e033436e82db041a1ebc40988050f6e198c5ef88a5048208cc2ce8b2d16d657b46294bdf807e402a5b6c9b70f1208324dbc6b30d622a143d78813100a1edc120864b046619243268149033e06cc4db8b6d026204bc5aa93c317233e04a2a8f2896db0904119814903661ac43598a85033e204c40287b70f5e191c5c0864b16ea16d43248b7b0cc6509c45295670be603dc0b04b558c9619347a4945520112ba6325864d1c9a515471c4a858c9619347ce94551e61289613a8cf1111e00149bc4a118c9619347444a0f85d65072501c2c505ba38e24b9c6830cea1c4236ec64b0c9a1b723a8c279063625c22a8c20d019a015400686490f1215447888e731d5223fc78e8f071dfa3c5434a84ef0afa1d4424548b981720c4a33fc20d00aa19fc74c45518aa208341c78fa28aa325cc2a8854b041a003447f86970f1222947f28f37071e3e6c1c18f7b0eb204cc1ce835d116a22e49968899054a00041454551841a1e244b9855111fe3f922a8c64d0c9651544b9894b041a01542a888ff1f3623fc7e986491d523f640068f1d1fd6173c32586490f5e168c6fb49738a96003434b820d0f120154324803f1d3e0a2c754889b11da123c2488f1d0af24104277901e92970e3c10647898b2a3b3a2a5c2d7001908360668055001a39bc753854b1dc61a5c1068ec1007e1e2449ac8ef113a24d23c4c6491d523b24247849109de15d47748ed6841b1a7c3248ea91d9201346ba8ed70f12083476648898d2e0b5c75a4789893216444448ed08a971e242a5488d8c92193405d84e48f131b6436d8ec91f223aba2a5c00d019a3a9c3c48ed11db2221c2c885751d823b5c28386970a96122a3c4c0cd1d4e0154737800d0f123b046ba8ed70cde3b2427a88898b9e191c3248daf0ca23b323c4c6490c9a1e249d98ec88f131a5c01f84f1091e23bc44e936e819b234400680cd0f12252c7718d751d821a544438ed112ee192432693b31d921b64278847f0d4e0e041c68eb31d6e09ec3ac8133111a222445e88ed06ba25cc9da839d1c5e0ba4755494b9aea3b0434a88871da211fc353897728361fb41c082bd0e1e1c4475987330da609ec3ac95310d95234606687890416191c324859b0c651e2602a83971cdd19fe74f90011d090a86359831b073a0a82066c397019a01547378ed71dc6193432493b31d9213d440688050c8e0e4c3fa8e9a819b0154006880d100a08cc11d8649072e39bc76b804b1d523b241c08393071a3acc21582151d763adc23980e5019a02e47688eaf0b9e1034649455191fe3a12263c5f31c15083676b84e91d91033676c877b0f5e19fa02ac0551d6201547c880cd1d5e00341068693098e221c76887891e1e3b0401c85790aa212423c4cf911d5e1b6c05486930b2e1e2476048878b1a3b62263c20d019a3b5c286800d102e201432387431d9a1ce43288db4819b083406680551f2200341cb8eeb110e3c5446884c71df9234601c850d0db602a434986470c92160c983848f11ca23bc48b886b0706035477786030c1e0bfc6f485951e21221e7c88eeb0db602a434980cf1dfa1e2601c87018a161c0238dc88712951c0698387d51421154636d80a90a1600e4380454b91d2256cb0044c78b3a3c3a106cee3019a283a067c5991e1d033602a8eb1001a0a3c44a884b05ae1a5c02a80cd12ee57fc77140cd902e20143a2800d019a033c767828f112e256c44d88ed006e1a5c324864d1e1e1374369820d20aa41347fc857d16610836b00850b0a1a3faa067c28f112e256c44980370d2e09d432586490c9a3c2426f84dd01460064369867b278e033c39d960119ae337466289ed0a1a41042a8900e819f15d444d88ed006e1a5c82a8b310b3a3fe2066c00d019a1664324864d09be137400c867b278e12e2066c28f112e256c44d8869006e1a5c32386490c9a137c319863109ba028c0ec87d50da603340898a032079015600686470c920154067854b0d2e00dc78e828f113621a446884c72056083431980ab03b203545748788841b191c324820c898f003434b8037051e131c38d48d1913623b42ba859909223f647fc84c789f21b64055859b11a1131626384c51981284e35494289423191c32486310c6e15d40ec84932a56) (ReplayFast.packedGroup 6 0x134601c84d0805b0b540164d03806e340a5d5c69317553a4e2788e929cd71a4c7354f2380763c8a23bc25108ed3cee1f29592984f57646134ed99db226426e3c6991b8d2adea1f8ab69a7317dc69c4f37806e0a2a79ac03b05153cc601c8fe69e531a54a324e758d6639d2598c03916613c963498f4a92db1a4c4b64f1b84d2560a789c0f929e9175e0e285d69dd71a747754e7390864e820c7c18f1ce515f62ba857c842f184c10b43ef830e0fba20ec43708393c3e132957a9e130944a714f0184d64eaa4c3c8370cb9261623c898692e311e44c2427984f225c210dc45d043524ae418892a91a305244684eff8b2a577277bc10127ad3bb641c940a8e031c047a94eeb807e123a774d25d063648da773c22b046e049276ec6cb0d621acc916922b096e134491048738a6603bc12c897910e6046276cc33513813b4e4ec8ed186662702767c04d29053b1eac582d305c241f275ccc390a6e30fa759c0a90db60c0a757c5d909c53aae34586890e2600a425885b09d4b1e94aaa43ab8f1e0eaa74fc0b9016a4cfa74ec6552aae146274ac1cd0bd13a26132865a9d0f097cab944e58dd2139273bc06d048d39ce15683be9cc701d43538e4f85be562a28dc0f90e3a146a726c26101fa091a725c12f142138f635982a29c73193408082469c5b093c12c82551471388e31f86431bf92ade55b8b81156e16e46fe4e1f8e4e1a3a709c80b2671384607785390e2e1462705c7610f09377e05c83149b8720fc7434d8984de04926a5c1bb046e52422bec57b0af934e60e1825103d534de12794e499e30d1453e4add89d6144c6c949b795ba40444db8cf101ee4102678c9b700c233c456e85a301ee09141199033024a3af2696ceb120aa141481949b780c233c456e86470c9608cc11d86490bde26dc2d188ff042633d46958da70c0237ca695c64b0c9218342fb8da499eb191c325864917862f942f98be6936f17bc6788add202208cc11d8e9500aa052410981e10c8e26dc8174cf195ba404403086470c9a19bc6ba8cf119ea407c80a902e99eb40446ba88ff19e219bc323864b046608ec32485a319ea406c2e78df31b4a183427a860b17ca40f46fc87ef042933d640b88050c8e192c32686511b4e372c298874b1bf533c633790412042168c40b88050c8e192c32690330a26372c6c6853b0e963732660c9170aad30be2d195e4977b04c40978f889723312c2dd8c4e96ab192c324875f0ae52b762a78060942300ec9ad828a8e03018424d87010971228600084908e031c0479f806101ee22847a6470194223ac47ab86930e02165c78747019f223c947588f570db619bc73b80a900aa00d43808f36942319bc73b805502923d343238233047619bc73b821303c23d144dbc6510a062f1a450c6470c9a40547a247898a6231122beced90b0e3f922a6c6a703b511fe17480e684f70ba49f1406188fe131413d869510c6014c348849904f61a54431847f098a03340a4806115d2090432582330c9a165c0d880b1033a165c0a4857c84f711fc262827b0a9a018457480cd0292090432582330c9a165c0d8819d0f125154807857d8c8e08cc11d86490af91e260308ae908fe1314066854d04f606740a48233048206c42cb8647047619247a6857d87261e0410a8adc84f7218c2a6857500c22ba423f84c5019a09ec0ce94268a9b11fc26280610a9a014c25f454d88fe13143538061093212fa262c64b0c9a153223fc78916aa11fc0308ae900621314106857d11421674431898511de227480e48a1898a018457482dd041a15f42a882850c961934450945511fe12ea450c817100a1d141798f570e763142262c4c500c22ba416e827b00621a5c450478980c22ba401882dd0c96192424393c3136e3b643c485752be20832431c64b0c9a218a2bec05514220834323864b0c9219342ba8ecf16aa2e44a2a8bbd1fa615f42bb900e977b23fc1064b91841a15d47678b5500aa2844323864912ee3cdc2be85771e9925de2ba86dd8d4a4c2213dc131025e09ec5aa8763136d13162ba857b12ed0186030900500c23cec40b880504661d2c39f84c51f8611d436e8f0105d20e3454282e11f951b7639f801b0d2e0b5c72744c580c20e4c780801b072a08341cfc03b17e109ee3258649025604c42b98b5480c3192c32694551e8a1cfc326864b28aa09ec77384b71e6e018410685870d2a00f424888e71096006c36387af071a2a1213dc64d0c96515425b8f3700c208342c38695007a1244473884b1e8a006c44440618c9a192ca2a8f45096e3cdc030867b02921e2402a80cd0aa22d545088ee71eae15e4446803f09fa1ce47498f3e83b70ba40b0c04501cd01869938061136e05841c08f0082c301844db8161070608320b0c061136e2d145aa8161150a00ec16d86970516226c43d80eb82623622030d3271e76019c03a86dd0036205c12282410c7a204c324864d04f60d3c5c88a85077a0ae415d82bd05d23c0499f86971f223ffc23e8c2f025e00ec1458893113622cc43d8869177a2d543ac888f06ba0d7c660839f142202ac42384c501aa03440e081db01d60182660cf911ffe11f405c8cc0977b3b642ba8bbc998322cc13d888f06be1b4c7164c2f9e760ba47808697057a0d3c13d801b00aa0834508878916aa1d641ca80b91f223ffc23e880d047610ac1448893111e)) (q (ReplayFast.packedGroup 6 0x303482d8a5929f6302c5fe8fe10c1e3c240e087bd126e522ca1888cd279e5372abbd5f12bf23d8c1fb83f907c210fc2258c0d1fe61cbc38a905b14b2300c7f08bfd15c6303c5fd824d0c8a03bc410845703821ef4abb55f9abe211247b155f19ec6200c9ef847504d257c2af9c49b0b6157c61fc95ed981657a657195e78b8e303a193c80b102e200c408950b064d578e3078f09275a07baa7dca590a72300a82dd05b17113fcea7d8c0d14fe0cd463a4f639fe630347b18a7eabbb38345c295db8b7a3802612cc3507923092ae9c2e1058e469a83ed31d253e1cec94e4c47988e41f462f55ad80de0ae2840d5ad21420b2c84055ad85c60b2490c53078ce619c49ee93070249569605d80e0ab3b2bdc63285bf18b5564e57b8c510b86317aac5c56100512ae655c8b851be2170c7064d6b9ac636042978d6aaaeb2d0c6c185c31ae555ce0eb842ea0fb14bc620407380e60ada839d073059641f2a85c06f2a1551ae07093c382064f0a44fc89f0d954dbe415825528d54d7e5578ac90a5e2a9255ccab916fe17045b44ab98b8e17146f64a4d949a171455c532d8e764b6245fc8bf1cc71cfc39e9192917f463439d918a8d0b1a1421886a7265a55cc731935f013a027c1788a7f161e22fc654942319c61de47c048bf84a60ce463a82a7190e0f1c3bc8ce9105622fc9b7535f90063034aba91bf14fe1de49af8ce8aaeb3034731880319520cfc53f877919d2026caba5583900620443db4e6385ee30347318ec6aaf710fc225844907c2325c6758ba3190e115c0e087bd103e55de3c7817b27d555d6587947b284903d600880f4aae70e243425567961a55562dd8b08aaa729f41a18c0aaaa3171c2df8cd4aa8f14c45395531962233942de8cd8aa573014a94c34314ed53eea7d8337068629aaa93cafb066e2b8aa85c3b1057153ee52c833d17f153d651d833d15f5539657d85c718e5538e7c9809929432c0419d8afaa92351246555473867631baa35d5ab117f22fc236546587922bf2a30d07901322c42a24c33b18ed50d61e383cb17fd50a600f8a7ca65b1a9c06b4f8984de19cc33882952659035e7c480d72401108e21183149f131cec7c454258b8e338aa0aca3b06862b8aa05cae306822c02a03c3d507ae2ffa9e9cc7d06822fea9e5c0a309c14f0e05c8328a7532c041a28a3aa71f554c5405379a6f20cec1a08bf8a6f32ffc19b8c6ca6e714f465c536f852e0a9cad653678b7e335a9afc803067e32a4a1193a119c609a42e38b0ea6b729dc1a28ca09cc339849aac23d023d4cb6093930782021cc2915d38f1255474e089811520c546fe13693a0a19732ac1a08c0ea0f332ac828c34515013f6e5408fd3867a31da7c9cf93067a0cec5384f9398da0d1453548d5868a2a0a342c80311aa3f4c34284710d4e3e4c65491db08ce47327cec193054e0efa7c9d1db10061a1423891cd08ce3e4c3bf8cac9f274734233880308e23f6a1f7c2a707dd1a1640588030d4e476c8288f9d195211d4a2f822b174641e47c986849f3b1a9c8ed8f9d20f31dfc6754f9d9016200c3ea84391eae3e745d1505b8686293a730c6730ce22064730811f1c7203fc3985027a04e29ca828c6a701ad411e6768b132073171c67340d78e7a47ca069c0d70006034a813c345193940766088fe106824f4c65650178a6e331280ac4fd1971404e37b8ff89fe73fcc538834114b1402e51d85c714f93fe664e834118013fce1a1834517fd3f9e0e5842a9fc330441a18a829fb71bdc64e4fd391aa1a9c9004fd181fe0ca27e6cb0f07f23e062e38ce89ebb24f44b1874091ab23547c0873b100611c465486a71f9a47047e882f705e2019c338880b10061dfc7ae8ceb1eae0aec21c83252af22e8a7e8c6a7100611c46548fcd2382202c40b8c0d0596562c8cc8c271ebb19cc401877f1eae0d847ae4fcd8d4e0b8460682f705e21de467483c907aa2c3c6438099054e3f2e53f8fad867231d27c0c80311aa11c440886a723ba473c23387b70f5e32aa46ac8d51f023eb27d1c0ff04c2049a7c0c73b19720a4c3528fa30efe3e027dac4fd0a0a43327d9d1e10a1643427d6cfad11a93ebe05c80e09f5b0a4c8ee877f1f023e2639f91f49ee710b4abc81d301c9235635388d50e76303416582e3197219cc3388fad0d4a3dcc27e84eb0a0a467483c91df1f1243327b9c6730efe3dcc8d04fad8ce619c48cd907729521cbc35291d10a1613c486593a723a53e8e8e884fd23a923563538fa30e7e23527d1c6a723e93e760e58f9386ee10aa7c7c04101c13e26a54872f274d3e1633496029eb71acc365894d12a64cac4768007091d23568ee8c0d05960b8c8d48f5b0ee223527c0c80b10063d5c67583f506ee32a4215843903962e8a7bace79091d3dce4018f5706ee3d727b7c37308552356339867120fe019ca5488d5064a3d748df91b9081a325c3628c989eb719cc338880320fe019ca5488d5064a3d748df91b91eae3d6c206834119193dae130811e9ed330445c4843917fd3d8e19f8ca89eaf33ac64b8f57086a517c6544f5d901610a4215832501820c4a7adc47528be3d5c1a1826d149e29bc21b8a829eaf2e8c3428cea9ea706b40504f4ba7724d9a7a4c6952a513d1634d8f7290c313ac4304f3f901655da1b5c68906d53aae3ce8eaa85430b2c1504c13806e304a5efc69517bd) (q (ReplayFast.packedGroup 6 0x4cd437a84f112ba445438190e692c744a439f911e92c30a2c79b803f22152576759827906064f2c88a493b806200dc83148c5868a29ca43fcf37279a3aca437cc9f068a29d23c8c1b919c50e9e14283f505ed068e5878a7f190e33a41a482532b5605ec45688c5112a21fc14580310076068a193c3a7064d105e8468325210d0e9e401945f01c50c9e040868512760c9c6548a7f0672257453f8c750e5e3314077864504b2115404f8b0f13da010403a80c9057a1a4438a8cb901c214cc05c93c302320a5c17582a710de21b464388c3120605ec1e383ad0a2e214c1d3929d249a1abc3c886d9082e289247ec6db11fa1bf24aeca7f067231d43978cc514fe0ce463a809f161e010465c80e10a664f0c17582a7253e0f1c64343279f26027c02080e1064e4f0a47bc03f11ed250e96c873f25bd0c9e175907d1f260a9c19393a9079e1de483c493b8d4a12fa47ec95712ba4cd444e9333051502be36d8c750e5e3314077828505e60a9c6438ca904b2115417b82bd0d221c5465c853307f62c3c0bd893b0c8a09e418180af11f924fe2998cb892774cd47aa4929a64a0462480c6b51a7d1d06116874c864f31f41a28a6c81033f840408741064d220e401886787f246fa3a0c26d260d1c6eaa895308a1f22b444a828a864f02047f083271952303465c833318ea1cbc07f8cc50246049404d824904c209bc5878ba319c61834418852f0caa250c47094770872143c6754677849e127621c8978864f02047f086850e2a4de47fc872f01fe0c9c16b8341093a026c5808c9f0a6219cc092824904c209bc5ca8ca70c1a20b432a85c3127a32844b184950e824e8c4c486f709ba188c656449d9ff24de43978c9f0a6203fc38a811f1f1209241338261194e2c045ca882d0c1a170c32a8ca1127a258c3a086f70efa32b2193cfe126f203fc04083271b12302a193c327093a2b8ca03877921950c9e7fc832728161276133809b1cc10c9e9bc80ff024a2ffc12e93790e5e300c298882f045a09845c4860d0caa24dc4a188cd11c224ac2188326883b24a446d43279712200c193877f20390c9e40883c3286a4f4c1de877f069e0d84608841d17f90ac69bc8c0c843b00dc10e8356843f00dc069821d90ce0a2a0fbc5c7183d06f60e1953b17e502060de81b9100606f47f091bf0102338c1fb8fcc83df3e045874081837a3f84ac48081066e06f434282d71fc21c54a18801f171e31e46398c6f10421bdcaac853b1eb906fe6e18ba4837b3f8491581ef0d0a02047f081bd19c6143c654833318ea1cbc66282bf05a633ac10e84311256237c49f821f01fe19dc3388819102e098406c80db03ee083c12382b1197256b43059216837b0d04653834126f21cbc64f8535105a0afc16b82d30cee1c541938cad037a06fc5ca41ef9fc248ac04081ef093a338c287c77d0ee2130666785c119d112761a08ca7064f1df43b88ca10b82432a0f7c68501020afc1698fe103de32a46718ceb066609744188c750e5e331410e843108da237c49f8327043f2e8c10f8f08864f19c4193421d866631d43978cc5106209746758677043a2e8c21c860f08da237c49f8655043f14bc65c421d866631d43978cc501fe20c412e8ceb102e200c13080d901b60ac465c8c870a5e182c32a893b1286230c4708acf1256335c7ab87132af907be15f82d705a619dc1a08ca7195a06f45ca871526f21cbc64f8535105a06fe784893d12c6404a0ded3790e5e327c29a882d01fe1c54408826101b2036c1588ff927a61bdc305874112c2259c461893f12162b3c32a8ca3043e1c4ca7d40819fc21a146068803010246fc915877f26f21cbc6018c0b0a6a2ffc12e882f1386032413a869110161c5460881ef17123da43078f092bc624dc49c803b1206220c1458d3908ee224c6048225037606f40df8e9d0a2e211c260849d0bda17aca628c0683df4de43978c030a6a2ffc12e80ff105e032433b86750ce62064405881704c2036406d8ff9274e1bdc30586551272240428784c3181207342f682470bd604fc2c68713282107b60f6821d03dd02067f08081286203245c4880304da11d42188c0d0e2a56241fc83e1087e30446078bfb17fa20843c7845903821ef438d81b918151c6e31f871b08ed50c6401826d089211d2040c38901010c9e07f826101b207dc221832729a502060408c0b1fc248ae13795a0a027404c3a042b19032205c0c2957d048e534c0e382b1005102064018c0d0efe4de43978c03078614d4040901d97122ffc80e8f6924563c22040cc0d26f23f8407f86771032205c13080d901b650c40b38183048e02049f75431a8161de42e390ca9fc31a147f08ff30e5e3d8c4018a7f198a50c423894232742338c1318537174610c421f844b192e33aca618f08a8633f8453f8ff30e5e331407786451ec61c54a458ba3049a50c2a7dd5f30a3150c61fb83f9161e33a4abd85c727be338a7f0d4311fe61cbc18c8f6310060d0c53a948b20b653ec2389423274229f41248535086210fc2258a6f1fc207043de860f1e12529c49b8939119a220ca6e93cf08ed53ee1a18a750c8a0afc38a83f707f20f84a0a938f14da209c22c878f0b8e56ac53e88c327be251421f844b14de1ef47f0548b9ec6200ca2fc44928bd50c67f9872f1ec6200cabb847128464e8413184311fe60c647b1843f0896) (ReplayFast.packedGroup 6 0x3d8c07f809b0102099c08f8c0b28d2301475585b5180d0fce0c383f32709502e1b294ba9d57206440893f3266255142b480b700923aaa915c725271e3d8c9158725271e3d8ca4280812986502c4f78b0f19c64ffc2e394ff8ece33a2a7dc5bd19ad502ea618725271e3d8ca428081281653ec1a089db194e4ffc2e38767195553ee60594690ece579aa5ad4b50b5d530e39294c3161e534e66794c58b86338aa61d48b271e502c1a08ca70b863282a5ac22d024d522e6058c050b862b8a9c7c01f271d278e243848313d216ac2de89e2a90b0a0413f8fd0a82b17142e08b0ca71f4e049c754078abe4fca9c7c1b9290a501c3b38725282a4e3aa42c7250e521cb4040946913260d0c4f589ef27fd264e4c989910d1d51a64e089c527fd505639294150b8e3b1aa1ac55f0b55501e392938f280e1c942e19414a8631a3c2af935ca82b5054587538faaa6338a763d38f19d1393e7278ec6a80f54ac66753f1866631c2846d08d18154f4e540833918ed342e6858a7ca79b09ac33053cb813e0bda9c0c8031cc14dce04d8122a6670cd453946058c0a181c65e493b8b6224ec2d553258bae4c5ea7f8f12a60f17b411a85b2a5cb1f74930d4b503d14976008801904c2039290bc52f1d39481614b82f0a3a7171c62150e7981e32ac1998c76a11b31cc1998ca6a1170b5c15f9084a04f10e45d05017a02e409a831c5c7194d409e8f982bf246d4076a549468a02f0b5c16591a0a02732dc7f0c5c716050b2617182c905aa469a439c0cb087221ca313c62729453f3664e833918dd3eb657d83391601342e653833918e52a26544852f1519086e1fa821a9a0b341468385331a15341629b853d1a093e2640188111eb93da613886609ebb100c3db4e279c4e3d74538833314d53d7652c8e279c4e0cfc19a8c6c9eaf0d849b24f5583260f02040c0811dbb1a7c3a34ec3889253ca75cc64f0a7a3ae2730c3f727e1351e0d584be9a7f33941e78c84981317dc6044d39a02e29fa512c5bd18b927b6ac4870e938729f419e8c728fe71fcc577479388b21e4c4638ace92cf171c62f49639f02338a4b0c22b0bd1250e1ea83c71a8d25061308e3881031a7c040493f8b8e302a49ec6290cb124ee0c685709207171c83c4901854e0f8c178487f8b8e2bda438c36115c121b643682e305ae41ea436d1f305aa42ba398c831290a24aa37acf930d9329fc35acfad19510ac6158937919520ccc63a46af8d4212fa342cb0115f60cec587451987ea46fa253c6b11f0502a62de8de2810319e434282850152020404e82f707fa129c33c8685050a02a4040809d05ee3e241fd8b0d07f61e0caca8b10894f19e434282850152020404e82f707fa129a28bccd30c1632c2253c6790152020404e8f890f061064ad38ce48833170c2e38cd0882f06141de83a98282091a1d3cee90e7a490c18d9260868f4c5c87d90ef09e243c2193cca706030cec63941a398da0f5457d41198d6a129a057c031162a01649c040a981021a14193834714fe02a40578119067232a41fa942326e6338a08ccc750e5e03b649f8cc4815f027c5878075100602bc3978c75067203b465483f5284611c49d08ce304c62e8c08c80cb19710466129811910e224f4784844b19d502be33986710e6202bc33986710e620c64662809f161e094c15e869103460bac19282a7190e0c04879887f24990c061e7877919d1068e03a86910e2a25040d180371e6e224c44d8895266a23b44258eb31dba1b2c35987032409068e077811921ba21b435989030d9614644a6932b120102be18c809f161e1a4415e911f25fa0a3c44b8895115e212c1a486cb0da20f54359929f05d648e2054c68501020c9c1a38a7f050a0bdc054872f0d9231d2054c68501020c9c1a38a7f198a24fc40186910d0a02041938347050a0bdc17982970ce619c43988319054e068c15e8a7f078633141928c8701520e9c05790e483470f0c15e84652992100c0d140a981de0c6438a893b0516224c44b8895266a22bc425834923a60c0408790b7082e1b2c054866906050c0622c864521d244a413c86cb0da2145c33486af1056241c484830111861ff420c83a88d930ce41fa8ca88947064c1df43a79e6e043c449908b266a3aca1a3c8030dea0a143388811068e1cbc1d3808b09460bc423893a1057608b41be83bc8947200ca6483a70a220af434882eb0806250c39e873b246e447479b8893109223c425186c925c21474974495da9ca0cf480549438a221a444b180370516224c42489430e7e044c9218a73094613fc97284b725bd250e288923909464b8c25b851d095206e49d19318868f0af433986910ce21cc418c8943068e1cf439d8941064a447479b8893266a3acc92e49418d22447401b8f371126226c99a932b11da3acc348923724ba240438192e125d212dc4a0848f25ad0d1e33986710e620c6437a8465057a0a1434883f505e20c944b180370516224c44b8895266a22bc425834702264bf483e925f01520c0c3348ec292870e9c37a486f87ea508a37ac6a51f261cbc18c82bd0d221bd401b828b11264cd4437873b1d66409c27c850b259e1c0c92a486f8d220af437a80370516226c4768f930e5e21bc339895d1286409c24885792746262497b85d909b9257608995468deb3e4c3978319057a19cc34889630e762584885889311ee)))) (q (q (ReplayFast.packedGroup 6 0x1fd24f9c9a7272e501c6658803127a020438f89f2999705e408f88030d6a51ec53f4cbf997e32c42618ccaa80f200c08f9397134e51eca0349e993d23012a03c5c527e33284638833914ed4e5e4d3942304e2047c40183f50cc251ec7f9538f845a16ba9c4d525097d3c4e2978f1293e71c443a349e9a7e232824d3c9e90102269c0bc8b0f134a4e224f4c9e919ca02044f9817919d227c4a1e85c30ede33424f4c1790102171c67189e913ce4e26a1e876f064d4d6e11e8126a5cb08f40924e3b9f5a28ea4edd3d31955157e2e38d0a8833157c2d743ef8c2a4b92193c327162210646724327a82a551c6664179823e05e4401832707de51fca50432782f2047c19383ef29421ccc15894e311070fec7554327823e05e419383ef29421ccc15889db023e05e44f785c1292105e608f817907de200c8df83f507ee549a1f7c11f0e66220c158882707dd220e1f7888302f10fbe08f83ef2922047c2e38e3b064d0fbe1f78e3b900651ec0bc43ef900605e48df811f1c760fd41f74e3b900605e48df811f07ea171c71d4fdb8dc21c2a7cec09d05e93c0613f8283077538ee605833718e5387e19d8b8e93df31c419d8ca08ba31b8438643ef98ee0cdc607417987de1dec0bc43ef8ba20fba4bcc4a92869174608f87331f2621bc7f943ef823e3f6c40187331fe63e4ca64895c83031cac70f4179823e200c3998ff31f265324a7a8179030238ec2e189c28303047c0bc88030e663fcc7c994c929ea17147ed417998e20cf453b411f81021c9408f817913d627bc9ff81810ba21d9c39283ef1326338a1f7c72519d227ac4f793ff10223c0458794070b76335a17dd4c5161d0606397872502f23314322808113d627bc9ff811f1006204453f80ef0ba23e7458794c907de32a4643845504b2501c66b81810ece33a41e485bb19c609ac32f865d271218746758ba319ba10e44bc81c305f53e7639289eb13de4ffca7f87251f3a338c4f589ef27fe4d9c40188110abe1d042d74f9d8e4a27ac4f793ff0ece3c063928f808ba31c940bc8ccf0ba205e43928f9d010227ac4f78f009f3b1c940bc88031f3a51fc587507986d210aa7cec72502f23e262e28ce89edf2e8c21c8cea8ba31c940bc811f0ba23dbc4ed8b0e9edf05e439294d29ebb170c66745d18e4a13062608ce282f305e408f89930ba13c063b493fe920f0f1c64545d1823e05e42e88e3b0e521cb40408769120d38ee13888ce8ba305e408f89930ba1158e2b18e9499e3442c9d392ce9327027414a45d182f2047c2e8907919e24ea404f83fb1e0206d40b7935b0b6e264a678c5d120f202043968729120e17143b7935a93c7072c570441b87c6106a2e8c17910de047a20dc2a713c505e6394872d01021744a3487690ba2047c0bc8ca719e2027407f841b28c62c3220dc41b032a1c6a4b2c3851edd106e2e88ce5102202043968729023e51a40bc8ca719e2027407f85c5083633322e8c11f010217444b289db0e521cb43b4952a93b7101cac149658ba205e408f896513b603fc71d8b1128c2518a755c16f036905b60b680e49c7703fc2dd8b090132518a4f1c3650775276e83c85bb1327328c1a28a7892cb17440bc811f0e521cb4040881113b603fca428965102202744c98b110836551a4edc7290e5a020440890792752241c2e0940726b5264e04e82671d5652fa4b2d52b0d1e062424384830b65241e4c98345120727644ed868e8ba31744413811e90ab121c24185aa904f0ff4ac145d1832a174438d47159c7658122e8c11f02f2240ca4280ff0e521cb40408811013a10644f1868f0837157ca5a417d845a524a0bcc803023e20447ae81790e5e047c1d588032992106c5868cc3190a33940be9429104e1e3c22c864510065324586871501de094c1fa84710892112c21f8ba119ce32543de81c127d5106e0bc811f10065324a988179023e200ca64955502f2047c40194c90e350eae1f4953d054e25920bcc11f1f1205e4408811f10065324040938f1622339420c855f0b5e08b40ddc3f5274105e6397811f03761e9c0bc41bb8376330c29c95b314f906ee29a85412b6629d20bcc11f10223e7440194c90e5e55440bc8b0d1986321469f94290f1e05ec22c8645104e202c38a80ef04a63844483890d1212230c42a87fd075606ec20d834f192a10fc2154179aaa2020408f938f10223e74397801f0c7e209c40194c90e2a2044aa3855f0b5e05e411a85c7160a2bf451d84590f1e096c0778e111d3a243448485ef10aa1ff49cb85d116155546040811f271e204440194c909365544a1a95a8aaa70fd42258470aaa3047c24d8081271e2044a1a811f10065324aa3d41508322c1a9c7c80329921ca43969469271e530aa95c9a5134e1a3aa61c9f113e61a3aa34c9e713d21a3a9c7d38f27fe171c4d2538f8b8e269a7cec3e91f3948ae1f294baa1970d941de411f900648aca3f8725271e3d8c9158267290a03fc04090cb13de338c9ff809b023e3aac66b85bb19d216d43b38ccea1971c949c78f632456099ca4280ff0102026c08f94c328d20d044ed8ca727fe3aac6518767219551a691594c30102302ca3487670e4a4e3c7b180ff2456099c04d811f010251a47558c07219716ec86554c381021c949c78f6301fe099c04d811f290a530c1a089db194e32849ff8eab0b6a328aa61d38f0e4a) (q (ReplayFast.packedGroup 6 0x14148775633a1e6142c9425631a53e4a3427f90faac471cbc2429623292558be2759282ac5b36d42e38b509bdf142427d90f296d70114a074b6796d637ba56ccad916cd58ae5838ccd0b7a3322b14c5b50b862c22b12c53b0a622872ad4ccaf196e14d465c52d1993a56a45cb5117a22e13b427f92d0a22f44342739116ac47008c9ff4ded98c231642df8af4815302a46f65621858a2f7ab0ec3331a11586e03395f8ac33202c40885b3210f08d42f4492f925e23a2623c4ef22212da6300860d1bd11e2662390870a761e2235cc6b9056902a60548b691a3716d45b940a98b8602a267eccfd06660d0468d56158b16284aaf1d5e31865584e57b8aeb06762b92512ca2515f216ec5794a258b8e2892b08c5bd18b5583e2dc8c58ac1b2ffc60783c917f550a65ff8ae307aa303a843cc3f0a6a30e26edc5311bb541fe83f924324020b0c85b507fa85241fc1629086a8530b74b06412181fe0482845d42919512e2e2f88b8aa0e71a842e842c98592422c839560da3520b4490043cd87a60f3463e560782621604a135605874a534477556018d321a5490055ff8d2e1a6c34e92deabf31ae415b55f3858a3e0aaeec2c32bb957c6024858f1c1910f600a843ca10757c48539077058a420aaf8d5f123b60b448cd55f185860b7490e55e7871e06c267ecd81066e33f2af1cc5f0676306aaeec057270534563b18d14abb71a6c14555d58e2a2c02a21c5f71b35360ea218d82ab7709f41488028ab671e0431954658e2a51945885575a1f613b494b4fe19fc232ea59cd575104f209c59c55a98866323aa14d42917452ca61e483d51651569e00b802301c956561c282f49a8b1a7447b4b3996722cfa504cd45078e2dfa4d4ca090b8e26a259cc5c11671562e0ce915a96d737942de8b6aa85310cc64b4d5795b250fc5b3d42916cd2ee66ab843508722ee26abcd5708662fd2930c7bd038249843ef48d39e12234ca6e5571aaba18daa95c1d12a555436ab895649a6f543469b557b89e64a42abbc09f05e9520612d9480aab316ec545549d904a10d42eb949d2b915206065860d2901555e879810f21395556115874ca92f1854a4b54f58dee57224fcc99b140a0ce44fc549190fa25526ecc5331bb1294612a824b14a14fc627892e89d3b555c32a49299252195268fc183036d34560a285709a030d849f8842a99f72a4451e85c71591046602f8118962f208c74e4a978a7a150468483391ac52a2e67d8a9715152b2658b8ac899f733ec19e83391af52c5e58b83452ab133ee67d83451a292b26a7a8ac8952f2a5c19d8abe962f360419c8d1a95232c5c5488d870672347a548ca911a012c5ea488acc947b555458b8a3f067628f2aacc33d19f955565a08a4906722c72a7aca8d06762a62a48ca91153925e640889790301345e2de8d16926f171c49b4acb832a2b2a983c80b10224c1a707d1690e7e458a6dfc69f0e113616137810102492f2e20f88d8905f20bc23644c7898e2f2a6a6c82b08d92eee5dd8d4d086e36125e5cbcb1c1d131e5e58dbf1796131a706c13b02ed344eaee8d131c1a2dfa689c5c70b7e37ea5a1d4911686344ca7a8e0d8b762dca5a1d4911c1a576c5a15491a922344ca7a85bb16760cec58c4d138b8e16fc68954919c1a2d0c2de94908d6f1adc25a52bfa57e1cec95e552baa5617b2aa8c6f7294d551eaa3873f0e7642c2aa3d0af0e7a42daaa2c4e711ed54f6080852690a31034428552b8bd6159431d538380624e0a4a1c9432c0d54862b085ae831f063cadf5355845a4d525a1cb43170953fe9a882f496872d0c19d8b1ea9eb2dfc59f833b1635538e27888f6a9a72154add535b845a4d6aa48cd17067635f2689d4911a2535ae6b594d31ad214c46b054d38a6a14ec6ad54b58c2e180c6d754a1a66a1d42a49c6e909c138367068d8306763472a48cdfb067635e29b9c819102e3ae605b80b5048d274e75c8a610a5e297a0b6c16d26e6026c4e9546981fe0ac2a21d4431add071e12f816707f6505c10a8093010e071c0e4802904fa0a0c1cc5461a8c608f49c254298b762d8aa05c68b0ae1501e1159520a7e308d41de53978e3e1c42972c4872b15439e0108176a0b708dc21748278b8e209a316c62d2b713a1e31495b893e708b497249c58c3e19624d3c3f508e124de2df8d129217575449b49038e4a1742413c5c51add079e30681e68ac7110c1b48fe6898318942b14179a0b62e8a08fc4c1104e130440188110f6e05e426087210e3e047c040890b0ed2240a485c3f90981240e4e2890290cf0fe4a1146b59216237a0bcc4c1104e05e4260811f1006219c1584179898205e408f8ff314fe560c20186b4898327cc26089a71107027c44149f393e613044d3811f1c4e05b613393730136518c11e80fb1d0e05b40d84fcd9f9a29ca846c7ed0e21130626089a7100651fa4f4c3f7284513064d3811f098227cc4f489db272e439a4f4c9f30982269c08f89e90b82342c846939781324dcc4e9c4bf2a4a1d1a4e2c9c50d1e3b4c4e849c593a60ccc4e2538187ca502a6a3cc69067229b24f4c11f010233344f493f104ce02642dd8cc926e64eacaa28d47009212624f9d381134d13060bc84c0934f27cc0bc8b0f134e047c9cb951f1c7527ce08f89f302f233a44d394072a3e276aa03c9a702f227cc7b48ce8a6674ccc6374ccb889e) (ReplayFast.packedGroup 6 0x3fda3a1c4cd0e865a4a4dec7dd0c22369a3a1c4cd0ff2190411382210fee190ca3f874d03721964a52947b045e08c456287430fbe1dd46fc47438bde51fc26687f9044e1fdc321861f145e1d0c5a58adb1676291421c95372b791d0e26687f9044e08843fb864317d626f45e18a550a7e2fa439193d70ed21d0a517c63d0c8636b45178ac30a7e380c39193d72cae1d0e99c84ab1e3e1d0a5f5d0290872328a562cdf716ea35f45f5861f1c0a148e21c9028899b1334117823d0a462b143a686410c7e381c68cc79927752b1629184cd0216040411e85750c8218fc3d38d81158a346425489f90b8a4eec5bc875b0f0a3bb419c8d7e9d4312e4aef84bc9c271a7c3a14d81aa121332291c4cd045e1d3429149af89fe3a82291c4cd0a4616cc6c085e10a4a176426a87a10f32090c31e96570216040431f89af1c2627e635284b8935f15d431f8a371fae26bc77689f8946f1214b2c96ae935f28dc2e289ae9b03148c26685b31aee178640485a5271d16ce121823d0c7a206c25485b30bc21492291c4cd047a204429185b0941328246c056599e3e1a9470e4fd78cf21a2c3c24e1d9fae59622eec63d1fae387440d85dd2cb33fa427e90529c3b387427e8e24a92f4ce4b5b96bf0e463f6cb5d50298c2a54dca4b4fd789f614047fb44b38e5612cc29544cd899a3c147eb875f204b12a46bb4fd7902215d4254893a9e3f121434f969c899b1334782c4a90a55384e242875f0bb21a3c32c8a1491e33fdc2bc85832096176482944cd91e21a94266851d097123ee27e87391fe123c6709875f10222154393872b2d721a3a266c6a50d4e5afc26688f11fae3fc439c968a91e323c4b3d90251e0a1ce4b2c48f191e2239447d89112d123bac78c44cdad7e1a7c353902920b2133478f56bf8d3e1a94b5ed6b72d7740a42738ff69c2720446bb85af0a3a384ab5cc575002e1264a8856b789d613f47eb56b58c3a5574116865aaca3200c4009650ad6719f434084b32d5d5ac60e88028ab2f0ffc0da44db8aba50d4acb85ad10121e8411a87130d1e136c2f656af8302149429584d5047a599c3474e13846a08f470985ecab0f561c2d74e29833a38a29c7c2370a3e17b26bbc5ad0b5608f4408852a9577190c3208abb1bf1315e6268799271d2aee3ef88411bea06e46bb8c570cb609bc1a28aba98af190c32088411bea19146e486571b4a14fc55d83412ad2315a3efc1b90c8619046bb87f90fee1964a3d94a50bde2aec5f284392d5e22144be87df068a1bcc3a38df4ad5f190432182272b7a369249ec8371279374e55583451ba55ab62928527102254fe11e85b2aa671494293880b2a6517962f285e7101654fab55c86128e14c1e98385248f971f2c3e7868ead531c8c99c56a7820214aab52c8110a3a16cab51c017004e05da873c01321cd5a8641a8748926324c430c569f8c8a190c31f8dcf14ba372ab4ec6e50d1d5a6e01c84cf11f2123ab4cc7112d2f20d4b4ac11f0e955a4e321863f19a95a46a8b870ead1f03641308124ad1b20dc32c568b8c8a18fc275967b0a86244447d44d391e2134a77bc6211d11243e2548ef6899b1914320863f0e7e150c487891511e2254c266866911115a26322863f09fa1ce42a144cf8c8a190426754b9841652e2b43c73d19715a1608e8e38ad0702ec0145681817200a2b3fc6430c7e06742bd85c92cee245c490567d816a02ec99c4c398c8a190c61c84a9187959ee32286410db21332505c6450c86282ab3cc2db1e69133e05584ceacef190432181310aa959d609d8028ace7210432c56598c8a18fcb2c54098eb20d723cec83908e1176e08f832f281115b62ed85710ada1e74a8044d38db2134a821c69d208559c641686548e630974398566f84da55a2b36c4610f36206ab35c72502ad30a60628c28acd309ac32d530ba6160aeab33c7a10b61556e243856128a51096212955aaccb1c949a7965bacb60caab31c01902060ae49a7566199e61c0cb2fc103267d597614782d7112e22bc1a4565b82060c52b2cceeb1226150a287c50f0691244e48988e8acaf1d743ad881aacab37fc21a8d528f2f1e5c3ca868eaca720fc1fc93fcaca312a49dd823d0a55593e420874aac9b12a425e564b907e46fab24c0c9042153e637f94f901a5591e3919645906a1d2ab21c591093130d63cc85b080ff210c9ce407d80fe000403e4c1581fe362252ec83d0cb1296e52d8c1d14ce0ce461a4a5b94ba0d1419d8a5a94bb305419e8a5cac83573c014945300ce0cba534cc3714d20d14632563f857e0b4c90c563d84fe0cc20d7c187035d4d669ac814c8ad71d7c2b5563b94ee32841a28cce9c6319c4718563990161ffc3a2561b936e003262ac26b189b20f43a6415790761d2a0a8c157000a05425ddc2e1059648425c5cb8b18aa17d46264bb997722eeaaf1c3252c352e2e3048b8a99fb33f4af144d18d2a1342b00c69d2c0157c610595f094a3094c52844198f3a1062aa9c8392aa5432e3cf90ca88371e7c20d54358f3a50d232ec26b0cb958de34d8f36ac6b20f4a3d53818f3e4e02260c7cb0981158e3e685628c4f1f1c31344a38f4a128a039c6bf00e535060988d40aacf00f474955318a0a13ac878471baa621c6cab34c1786820cec60b562d8f020c9a9d1d62d1b75445e9d1911709fa14142759104ac6358c4b19d63309fa))) (q (ReplayFast.packedGroup 6 0x14762ee85e1090a20dc420883d0966200c3218e011c0a36ac29f86f7158209bc294865b0bb21874b0f851d1bc9179621c85b28bc709b423745e1890a1904321863f0bc259446f945e18bba121441b8aba8bbb594424244d784de196a260c4c107aa0f2459244c1967a0f3c69744b3890a12cc41b84d709822aea2d9c7dd29ae3532259c63f09ae1904242880110061d7c32184b31be5135e3af84850ffe2004321863f09ae17a474a82350ede16cc2ee85af1bc22f9c309903f0af615e476a88ff1fd117762d984850ffe1d7c26b85e9046a2004321863f0b5e369a2d9c4850ffe1d7c26b85638bd208ac32d44d78ede12143f487ff0ff208843fb86430c7e130426b863b0b6637fc6f0883b108637f46bc85632caa26f44bf88e11a9a0f541e48b712702350a2d9c6430c7e37ec6ff8de10ebe19d43418da716461c2437b851d0bd9135e26084851006190c420884509ae55bc295810115151486321853f0dee147455944d78d0619d424287e910821c2441e86570c422114260875f0d161a2433e880710061ffc31e8643271e4ce42ef84d7048e16cc9c0818302d602540da838d07120fecad684bf0bba178c39c85e10a42379a2f1c6430a3a41fc62545e18c861ce437b85211b3117766bd8be91c06316c21c90828b671a0c33a87090c421d7c3fc8641044e08843fb8643099a2b1428e85b30b8a2dca2d9c6830cea1c243af87390a4217143218b7715b628bc5a545218ebe23fc76d857b20891476478904b11fe15ec77044cd8c86379c6f28de31ada36645ee8b630dee10e41ea8fcf07123eda260c4850ebe200c40084b3895254fc2954485898212143af84b309525ab2242c4c1090a1a94a8844b38a3a12cc3a184c0890b130428e8485117a133431e863f0a42289c2ae9024890b121c2428483260d14860c096b32d5e1f2c34784d52672090c2f0881a8a3b12cc26088bd099a190431f87df1bd112ce26084a9098212cc3af8d768967190445e863f096628cc51884c1099a37a44fc81810a5608f428e8d772cce164478f8e1d1b5d147645e863f0c8212cc5188a330982148428e96ad0a4a1d7c0c045218c8218fcb5f8dae8a3b12a426044b3898212cc25495328967130445e84cd0c7a18fc25982370486148428f96570b6620243d085e90aba289c51b8d9c89671304259880b1e0912ce26084b3090a22f4266863d0c7e1474254852b2c3215742f18a271b3a59643fd451d8ebe17a411a82392d4a595a260c8bd099a1904321863f1be628b45158de10bba13046ff876b0f8e1df40c0954109aa1a3c511863f0c8622f45168a2b099a37842608dff0efa1dac3208df30bba1f1c0c09541046e147c2f485910971130645e86430c7e13046fd87d50bba13346f086411be6369c29f8abd020214742f28591292d147645e84cd0c7e190c6f085dd098229546fd8da70dee188c3ea8a2b145a19046f9863d09aa14746df8e1d1c4a1a94b2b868e94ab18fc3218dfb1b4e14fc55e81010dee1f543208df32a7a14ac26a880b1b7e387482985910c2e3a545f346238c7e190c3958da70a7e2af425596a689831f542ee84cd117a18fc3218de1145628b43208df30e46384c3118be7098207343fd867b0e46384c3889352944712ac29547fb8f961a3c26a85ea8c47177445e863f0c8619046f986230ff62954321863f14463f2252ac1d90faa01fc2284a238c2e369a4bed5c7007604bc9f347fb8c7e190c45e86411be613346f087d50e461dbc70985dd145628b461594990b2213546d3868f1abe3872311c431087210dc6bc8d5303ae1f4c215837708e117769ce88bd0c8618fc2668de10c8237cc3128be71b4e188c6ff85970bde28ac51687f90fee37ec37b853f0fb22af44bd897d020225ac442949709aa288c62c87fb1c461d9c3bb8797030258242ee47fb8ff61fdc321863f0d8a1ec41a083c3237e35e2511c2270442190c31f966f013a35e421c9394917b196445e8a230c3a24f455d4a23917a13343218d991446378c29f947b1565288e3918643099a22f4511863d14aa3694b2b4a558e46384c330822f26a63a8499c84ab1e3d22f63a6822d045e52523efc58d20491d0e2ec9024899b1d0c2668ac30fbe190432185c50e9a1964135861f16dd1f7e32187df099a2b0c3a1947f0b8a2dda3efc5750e861e9c5f687850eb61d7456184cd0c861f7c78788bd1b0237d43918be90a7e51ec52a4df58c7a206c6d2c2310e9922f62ba87430f4e2fb43c2875b0ebe1d743a78e0b0c8218f43218da5103603c47108e170266156c48f88bd06ba0d7c1ce84371c320e2470d4da595861d0c26686430e461d34a3d826b1bee17145b9853f14891f7e56184cd0fbd2fb656184cd0c82190c33986a50d3e4d4c5f68f0f1bf237d46d286f72d7e3fdc9cd89ae97db1a7c9a984cd0c86381c5f68be91b021bdc39f90589c0f2b0ca3f8ac31cda381c34f93530d4a1d0c2668643205236b470196bf11f723ec47850298d3e1a9432181b91bee5afc2ec85c5145f1fe411382210fee190c59d8b7308721bdc51783ee9cdb1d0c56184cd0e9a1904321826b0b8a2dba703c69f0d4a2b0c3a184cd0c86197c70e826b1bef17145a54d818c862f0a6bfd6bf0dee23c26becee10a0a13f47368d751d7d2fae0eb87d308551016202826908e52b0e31f84cd0c863352517d04b0b02) (q (ReplayFast.packedGroup 6 0xcbc2a5956b1ee20c6c63a454b8466201412288172066003439f874b1d3204940898a7e81634154819800d0e7e205c402874b048a08cc74c812502262ea203cc05f1e2a033401780b100ea1794006801b2066205c122880504661924326874b024e1cfc1718115155e26744d08079158e215c42f884712aa132c735862120410d4e5b6807a80bf003434b854b00be1cfc819421d8a76330a02fc05f1fd6006c365894d12aa212444e828b162a000401d8e5f1dae12dc7df900f2082168c252405f8c9a017c324821d2766408210ed0330d3a00fc27395fa80bf152c10e8e5f1d320d4c7f584b7201e017c8108eb120aa58dc44a884b001a3c94819405f80be1a5c006405f9d3202ac10e8e5f06a63fac01b82750516226c25b900f08f601542f2884f00be586a1a9ce99006e1a74145889b11da0d4c798862320410d4e2ba83528c472614310ceb120a9087674c803705aa043c10e90210156188c31080d08c4702c4311421d8c9219347c88d2d1ee2087434d8ead20a9188e432885900f1188627690328163192c326805700b202c22f2c131025e3e2c5a290408b671a84b04456390861d120e6c1cd04ca188410a45238eee1d9c3474521a87a1d2a266c395071206ca260c3f527c1121e1be936484431f6c24384c104420fbe49786a50cb61964115883d117a089e3af85910f0908863ed84c11dee24bc24386a503720fbc3fc8645044e08843fb86430c3a14846b28bd1099a16cc13587de8a43121c35287db0982187424c801307de14843a687df10021ffc341875f09c2561a290c4870d4a1f6c260861d0932011c00b80131aea17bc47f8ef7125e12040dc83ef0ff2191431e822704421fdc115822d046209bc13586572866148429186230ff5148e3e58cf30bda1d7cb0f868f0f321b8440d452195ae290c59b8b61168e10e406584848983121c35287db07de191432085210b2e35d46c7849911fe011c26088370fda1d34311826b16b1130624386a50a42165c3fb8221044e190432287f907de1f6c3218dc90932011c47f8d8f1aea06e46b38dd70c72148c3848c4d0cc22d646778622890f1f6c0dc83ef0ff21914320822704421fdc32184871b92359c29085631bae148c3a68c4d0cc220046ea84c107de19143208d8f19de19f4b5e44c18bde06e46b395810b1a4d745e993f30982179233ec3ef09ba4ecc37287428ac70fbc32286410fda363cb5e93b30e85148e1328bd304de2aac2f78439090a032c6c745218c8a0fbc32087db0372359c32d865904de21046e944878fb606e41f787f90c8a089c11087f7125e121c34f85230a4208ac1358563117a3874266855d11f5158e3ed83ef0ff2191411382210fee18742b188fa8a43148c24387db125e06e41f787f90c8a089c11087f70cb631342f7861d0ac6356c6cb8d950a4223ea2b1c69f0ce60fbcb5f93a70e85148e243869f0fb63bdc49783ef0c8a2f6c291865b0cc218745eb8bcf1afe2efa291c3ef0c8a1f6c77b864317a208ac1358ad70a46315c45e8bd90c3a17145e745238fb63bdc1f78645090e148c2ec96bf177d148e24383ef0c8a1f6c77b869f1c3a2efa243c7db1dee0fbc3228643090e19f43ef822d04d6148ca198bd08a4750cc266c7db125e06e41f787f90c8a089c11087f70c8635946e88b570872148c6e0861d0cb25a7c42083d5099a3732243c7db1dee24bc0dc83ef0ff2191411382210fee190c243875d0ebe23c46b28bd10b6618742b148f18eb61f6cb5a88f08b6737446e086150a4610e45ab8c551b9e4e042d983c91a7523c63ad875f0eba1a0c3ed892f03720fbc3fc8645044e08843fb8c570b5e4fcc11a822d0cc217b42f48621274e33bc3a187fb91f62efa243c7db125e06e41f787f90c8a089c11087f70c861f7c13582650ff6121c50d8a21137626ac500855d0a462862243c6430fee088411386450ff20fbc3ed87fb090e1f7c115892f0f961a3c478861d0aba147470e8d8c925f20dc4e248f18c861fdc11082270c8a1fe41f787db0ff61f7c1358231037218f43c2883d0cb2176447888fb2d7a1b8440d87991b8235946e8852316ad23ee6ad8d97168e148c6c548f18fb620f4132826f04620fbc322863d0c862f445298bbf0f3214fc40d871f17ad1fee3ef826504d608ac0dc87fb117a18743c28c571b8235946e88b570a462f4245ec5e90ffe19623fdc61f26991f7e3a6865b189a1fa430e87848fb7191431f83ef19851d0e3a189af1fed1f1e0ea96b08efb0104b4147438a0a13f474146238c4635f2384c1890d13097c0d846238c4614147144623833a399a30cc7ef0e21178649786188bbb0e04215451d8f963c7c2f544d59092127a242d53b0fb90fbe242965107dd12ce41d88350f090fbeb4985e1090a211441b8841107a12cc3fc82210fee190c2ee851d07de36a46ae8dad09aa17bc30e86210f0a36645e186a51bee148621c85b3097212fc1e9809f187113563fc82210fee190cb348e8916962f0c1ea8439099b1cf43ed8d4c87df1784242883710821ffc1f7861d2a86196c26a822b1b7e17a42c88e1c87df17742f08485108a20dc420883d0966190c3c28cef0d4a5afc70e862107de379c47d8e0287df33bc70e85d90ff2089c11087f70c86133447886f709fa2fa46bd8fe3087215ec1f744cd99de38742ec8643099a378c25f809b0a41) (ReplayFast.packedGroup 6 0x2f0e5c78ba90fda33bc593c58d0b3647e489e803d164e03aa5d4c69f09f6139c8f596090fda47f25c7c2d316fb1a741aa4b6d8aea15e42c3858319de1fb43f78b6d231d2dbe1698d4496db33bc3ce87e70fda196496192ff08ce40d42548d6a96cb1cf439f80d72c02570c6a2803f051613ec273889b26064bcc47684910aea15e42c393010876398a5a5c73d0e7e12dc5a5931d25be0e5c1c09193261e161c0cf812f284e199c694839b073a490c5b0c2e9011d2d2e5b08b4b16ca02745b54b658d460114073809f16c92d2e39f84b7251601142e385c516d602745b68b4b21f12db6351873f0e66044c27f8039091a23bc4358a7d14ee0d5c49e958f249d2d86351804501ce011439f809f013a2d941ea85c7033e2db40898b4b16c12db653e81b914e12d9651d8541068a2c340dc8b0096c30e5c8614b57a1be48741cb84ff16ae452a5acc073011e519c9b2945496af161c01e88e311de21f40a98151025e077c8754b4fa7ca05425a5c7332836027408f870f01c2554c74f8f9296931fb46df4b4587c209a479d9478967b55840d94b378a6e405a592d63518aa0282591c7230d6d2b7641e87990f6d2b6e07f832e958f0404b544ac58f3216ba3e0c6e71bbd17563e085d49587061cad64ac18f4a3d52235c5d91a290e8625496a6814f0e341c09364814b58dc44b88af113621a4449932b0d3600dc089873d043e03441a5834d047e002405280a7063e093c23586690dae0a941d083a327d52af63598e709577015c55d463d8c7a515255dc2cd1c6d2ace2c68a36955f50343664aab8d4e039a52acc2928ce137a529c5cd185128de3af8a338bb215c2518c2a7065d28be2009478945b070421b81ea837b180c0de4405907e10122eac2510bee59c4a8785d4815f0b7405748fd8d360afc18d873d11f928ae18d8eb2944f08546ba82109447176477f4a218c9653da50dc11f29b1269e21f89a694331a7c38649ff8b2e27f635284988b5316a425a49f984c208524a1c943170927160219674937b26f45bf8b4f0a622d6a4decb7d16c926ee3cf8365078126be39294d89357210c23849a18f9a41e24cec53d290124ee13694b691f72084a7a48f1908646fa220c44108e922f61fa846e8d731ae43a5472d81fe3f4499f82470e5a56b2446c3ed10cb1e6c3db47df8d361f7a42bc9ff13fa00a242ac6970511213e95c84ed2579205e40b84ff0a164bf240bd2df0a0a4b5a3fcc6870cf21c423fbc7f721de43cc27390f08fef1fdc94284ed25051fde27f957a8a5314a46168cf7066e358a294cc172c3a3102229cef71d1218ac132874d100202442298855100e06e4a8f8c4d291a191c29489f31fae1fe22a5c54b2ba914a6387852910aa16bc2d880690fee091c71c80fb023603fc26f91170ff73274a398cb88ff3046c06c81f927f64eba3fbc1432816540a3edc69d0d2e4a2a3aec0692a0619f62d382468a53126425b86751275114ea8f948d0e1e099477b874d0eba12dc2948453020230a404e88030cfa4cfc039467d9dee14a4132874d100606e4a8f87db0cf9114e229867b09b91f6e614809d02360cc415845299d1218ac04d8265189a1d0c3ae84b7013a1d3440181b92a3e14a488b945502361d123aec09104ca1d3440388031d1218ac0dc951f0c8e027425c8ea1090219c433c875d0fb51f7e01b96aa8fb751a4092475d810a540c04e811b01b2091c0c2941d0e8b0cbc15847438e861d146d585b916a51d162db8df68e872d246cc85bf1b4119f66c2951909bd195e140963c8c7b4d74047463988c62104392881a8c4720ec1f887b6875311840c583a90bcb1e6c1de44ad86c60ee222fd50304210d4604f81b481ab00d40ef80d4847f1a6c7b29636847303c411f8f97058e08e47fa84630bca117c1a884ad17f1117e22f868d2bea3f5427c8e808bcb08fc7cb80f1058e08e440c8c01095a18f4ae585e4895b08e411f8f970c72188c078824308c2118c634839d078e3ddc57d84ad019252fa31ec239047e3e5c31c8623048611841a8833b2bea321ca5f83c7161d188e40c846308ba3e4c31195cb1f9518e6078845f08c2118c22e8c6d18fa0d441ce8311061e3ddc3418f7c8c47118423193d30792351a2f2c46108ba0dd663f8c9d079232ea11fc45f04723fd411f868d2bea3a047ea84f906ea188c2f28fbb06660cec23183110da60e147a28efa8c4708e47fa86230e763fba311c45d0472206440387451951179619d8339191e10cc21a94f886eb08e47fa823f2bea3a0422f868d1faa13e42318c6e847f08e47b0835106ea3eec1c383751f763fd41c28efb279e08fa1bac46308be31ac20683771eed08e622f82310472118c22e85e50862536c7b08351209e31b46358f97081a10cc7bb8b8f06ea592425646218d661b2a2f2cfbb29b60d44078846108c631a431083851f2e0de42f246219f761884078829707120bc2310c0f11fde0b2ca6d835108c62fe22f2c39d1eed152e2329464816312244c484ff09f6449a03ccbc11b46183c6ce405f80f2397c006903300be3c5440b8245100a191c119864d0e961cfc05882e905da027419793a11a722b22058c54b01624154819800d0e7e205c402874b00f2397c02f8f150c9a4ed43388673264e22348078add2041152e819800d0e7e205c402874b00be3c5403c8e5f008a0914a0782e91e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c9e884e724ea49b43f68c9a832f067c47288ef266a21f40a8815301d6077c095927121d600a455980b924da1d44923412d8b0e13ec0f18b4f11c5045e06e8117025a065c04f8e7d033247cc89e82f1007a04bc2c3819f0d7e054ca1393572c022c1c475876f11c63c7c27391ea83330c1417481d5073a06620cbc12d032e0c140ea839b073a023c0cc4305872645e20eac12f0b0e067ca1386671a5106661c9921c832f44f40978587033e509c3338d2907360e7404791a6825b0e5c1ca91da822f045c02184670862037414f87a700d2120c1cb812d04fe1afc0cb82bd013e07548fc857903320e6c1e78f2d160e1e0c3b781630d1e4ffc014945304730c2c99f41d58b2a3bfc70694051dee209a0ccc5790eb204cca0488bb116a247446485570b7e0f620cbc6bf04fe0e5c021800d00d2120c0398b59011e0c949b290351e9647e40628579005256fc0b1815b10022b64a3d80a0825b119c17891a7058e0e7409684a3077650ecace814d900220443a5412d886216a4610411788ce10c406e829f00d20e6413e80450d4e076c1dc811722960b1c1ce85a91a66308404f811f16421d2c2e388411a61045e097803d0862161c0cf8153284e21d43338699116634a41af839d0816103491b8b5724861f0490340dd853e12dc03480dd2516045c8f3827d008a0e5c1c083930d4e460493592b103b6067c233922707720b1c1ce85a91842027c590411781ba12dc945829f022e4ac41be839524d64604097819f00760b4c3d687a72b8e224c44d8899112e22cc43d88cb115e256c0758153029a4b6c2ba85850ebe4b74b0f92df2bfe07541ac835d07b20704336875708d21bec7a288170909045e25b80dd25160b4c14292d7053e1e9c2188467022e49ac1cc819725b604b473e89c0832f119c16987590266065c1a4834d0632044c8858199112622cc1ae81d5873a2d2c9134199850e0a2433295ff1d1655ac92a419782661d6445588ad116622541af82870512102c20680372bfe49543e0910a825b12dc94582d325ae01a4241875f0b2a271481a8eff03aa12bc9b2812d115a225414486912bfe587c28e412d86920d3418c81131e5a442c91380b92046495208bc46705a612dc96b806909060a0c1c191810076067cae3889b1132225c43d88cb115e03ac1ec834d25b62d2c0898145244e442c81180412d02495206ec29f096e1e9c03484830f5e4a143d587a901ba0a0c1be8381070649dc8e1915d05ae00ecae38bf11136225c334866b12b6045c9438145025a1a7c946896d17564a0c3be90ee825b051416b95c7112e256c4499335096e4a1401d8bf10d561f6c3b0828309061a3c182812d24924fb41ad92830dca4a32096c4b7250a1d8401d8bf10d560b5cae3889712b60a0c241868f060a05143599211113621ec44993350d5a19a43ed834f1f363e547cc82390816582c1db8197248a1054209894706b64a3478f86e30dc24a0c40d82790fce0c747058575025a05440cc822886b712dc942806909064da44b696330efa4a0a182d42d0dce4a0c4b6928c832f078c21b92890df61634b0f928c825b065c0968b2c822f15ec6a040dd81ba153406e8297096e1ebc9319285053e470c3ed82d7060a10c41ca915d007604bc1468bf1112619ac459835d06be0e6c796831905ae00ec1468897115e226c43d812f0f56143c1a5936f022e044c791814d08da161469b43058f5e12dc8e182d70fb6037435f829704fe498c3d487ab250a0a7c241839924ee0a244498897112a4cd44598917115e256c42588890cd219ac35683052492103c877811317560d341a5928d06321a7c37380731e5a1a3c04f809d07361dbc3b68a4d086a0d6a182c40d1a420c12207c043096e3e547cc928500d2120c05c8029138a04ac943835d06be102c20784110f82251c3c9928d11ae57942ad896d0df64c84a4f40dd896e1ebc942829f24222eec35980dd23861f6c79e888881bb12dc9428045072e0e4c353915d24ee1d6c073811f013a2edc877934901ba02dc5b64bb78226077c527475b896e011413e80690906540c02280e7023e027c5b6875b0e8e2c3c2e385c519c656046674b6da4ee4844931832b084e492418d840d18d51d6e373875b06231be418880bd065d1d6e98989e3265116a63ce847108de50143ff884304562edc2158d27086e35221dcc48307720eec11e818510221aec3ad85a90d1e136626c933896cb432c3474b4b87360f24796831906910a7e25b8b4b053e1b0e96b87af25090a7e5a587330f4e0a7c36186c50e761ebc94f8b65238e2f7c2ba858319de1fb494d4b658f4e0e5c1c083931c1e499493c8587007a04bca1384910b7e2394477891710fa57940aa929903c61d7c94d858d2c3d0a7e5a587a7253a0a7c8f983970702462c9378587033e04bca1386671a520e6c1ce8b61246d0a7e5b78b8f0aea15e42c3858325ea462c97c875f2c3e0a7c9f892fc969712dc39f8b4b16ca4c748e6928b16da4a94b0284e709fe4a5487c86e505fa4a845d4c57906452db62c1832296cb1cf439f84b716ca4b7c39987a716da15d42e08cef0fce1fb43f7865908e24ac42338d6b0952360a5b6c73d0e7e12dc5b292df0e661c3c3f387810fde11c4958846719412d965a5873f0e661e9c5b28b6d171e2ea45e191fd0ca21c3c3f387810cb236725e7ce9f2c81) (ReplayFast.packedGroup 6 0x155c37286650a3e4d04255864d09f613fc15e8069090612141ed804101764e6cab585cd0d56469c8d2869505c20bf420591a30d5a00a49bb8283232e465474b919b081a275a356c12b004e1ab4895803d0922239448b85590e9e3c7a356c04103564cdc08e80a08d57405c25b866b09ce155c37284852736199428f93412ad602ec02084fb059646dc8fe831b18e21894072466b8cd6467416591e68cd70b5c15f92268ccb405c27f84e70aae4c5424282d7057e437a2abc55705ae0afc9174557a3d60b2c8cf450f8a6635a2242d01709fe431c16590d6882b120c3b7868e879f120c2579430822f2604287848481cf0d0c6b140d5822e035404f809b012a11a40738a1b0e8e12dc241811f1c4e2dac332840b079e3b7420a40e7823e3d8c7f9947904d210fc9d08801168a023c205832f0656039c081930c8a1f0cd41998a9a890b2a3c19f8cfe88d30a7c06a809f181a0a7c06e811701aa025404d809f096e120c3a38a1b279a047c5b58e270e9620d42ab850f0d3e19941e7848508d2105635f84148ccb573c74f955f0306059c43c450f8cca0d642874557a39a35141ac85568a1f2f7c6a285830a1e1fda332cbdf1a8a1704a208a65095211fe2998c44882b2b0c20a40d5853e066406a8413a84a2c3a208c44928090c1616b8bde81ab1d1c18280d516d50a8e08080fb09c1035623f8747060a09f42098199022e037414f84b700d2120c15e809d023e0ba43a5881d100220d406a80290f4e0a8c0c685af0ac20c9a207c483095e063420742a38f4e1c6a06ac6a301aa1c4437386e50fee0a8c20892912496484c18d8665016a4ce2332cd051511104634a84e7242a493435986cb29422532151d29d09ce4a5206ac381072e0e4ca0a82a322d2035447142a38d2a0a8c245866b0f161acc35688e51e563cbc8a09209241e22cc09788a506be230c20889448b5315d419340d591de21ac47293350146486493f916901aa43e405d80b9252a1d4492742a38916239c42588ef10d6239499580a30b521b2c005921924fe45a415180d5063643e405c924e8b53122c47788e710fa21ac42586cb24fe45a401e815501aa076407190f888ff1d1c18286a308261c942d4810308fe0cba2d4c7250e9620043a383050d4609f42098069090656fc5b0832b0ad31b9c1ec452d8e4a120c9a7832b047a4ee4373840f8b5e15a434743058826286c0cc811701ba103c296809d023e0c141acce9f01c10c163a58835100a1ffc40082f10d7e3ccc73e809d057a01a42418f2d031e02ec05a9339096a4d749b285a71d7209cc10294a3060a15d45be83591d36472a296c40f08261d1c0cc811701ba01a4050852d289e102cab585a9233246ac18d8ae50b8e306a296c48304fe01cc047872528da3a7c29645a9807e1a74145889b11da12442e285c115e9155e94e84ff21f1153634f868e881f1d1c0cc8117096e103c37287f7202514762e38cb68a1f15d494d85790c62176494c4485a19213fc8e344698816351486491cd233200e4229c6950d663dd220ac48304fe1afc5b2808e8827286c3a38117096e010404b8091079e103e76e83d888170d6c8cc82cb23990f66b4c8746879f1b943fb83b99802327419f8a7286b70b5cb1f43498fee4c620ccc19903d32104b4a4199822e037414f8199069217142db85790b0e160c5b984a916ba0d6c0f48b5086bb47244e2912e83d306e4020853314920274a3d845303d10d6e94d92992be2458a1acd1c709ce13f48e28ea9239d0d2614f80dd022e066402081b9199e5604071809d28f607a640182b103ab3a7c0724199896e06640ea87f72c621b946f781e909fe2d2494d41e9969243da0eac1b91b3e560449e8bc916a2358c6de824b0b7e20ac6d481d50bde180c32c8db110025ad20eac93d1b7a06e46b1867711b6257c46f88d7110a10e40ea861d1b62070c5f9939f2ace07a20eac65b21ee4a6c13795f6833312dc3d385750b8a16dc5b984a916a21fdcb188ead125e33ba08bc0dd053e1e9c08b828505a62e3c2ba81990692171455c8af7037202740ea82f08693027c04d83250b82317a192c1b91ec507565a08a3d054e2ca20ccc199022e03745b78b8f03aa027c08f874b108250545c7431d8ebe3c7a182c06909061d2c3ff95fd01c20c143be80b526725152182c0690d7e4f1c79984832bfa038c070877d1d3e3cb41da935d1d72345410294a283ab1e9c50d87470aea0b4c034848303aa0c1413f80730e4a1d2c40087ff108220d4a2084a926ca3d5c9ae81932cc2345418e832500823a7cadf43258f5e213c880431d85a60dec22894a3040e06cca14430589462c8c3a58801108252aca1f41d58f4e260c9e685c118660f246114199822e0b4c06e803f0d3a0a2c44b88af1132232c5c78285053e1e9c21884670b8217141ec839b16960bc40cc89ab13064f346194199984a06e462f41178f5e045a0cbc8e711d204b6425895b1f0a1b2a08bc1170706045c0968381227904b608b80dd053e1e9c1c0819f0b0e0df48f991db025a1d8423391fd032e2c9c583961f28f21d1c6b84197a3e6161c14180690906065c27384ff284e47ac86b812b0ef9065e141838123e6580427384ff0ec247ac86b8f1f0dca12ac9d3411781ba01a42418117237a49bc13e8045072e0e4c353915924ce076c01e8587033e48340969273032e)) (q (ReplayFast.packedGroup 6 0x4512055c04100d2120c3be802901724942015c69301560a3c14590db220e00ac3598889129a2544995895b000e25b418d9105029e438a055c73b0d26225c44a895b10961b2c33486b32c06488428290da814b003c25b849b015657fc15f848511ee4b5c9138fed1fe24b7c88581130e7a029401b9637043e226c44b8861122a22bc4ad854506960d3437f851b0d6a19da15fc4b7015657fc0078069090601041d38029057e0d54140874725ae489c96f92550aae1cf447e948528ce267c2998a1e857f0a043a386ab06560ca4a428803045e1d3415f92d7244e4b7c92a873d11fa267c29e8a34857f1a2c33c9623057d1aae34582812bfe155c15f86ab0cca3ba44e846ab8aea15e42c1930114664c0a332c4fd11ed155e140874725ae489c96f92550e7a0c6c4fd43a7817202ec15f92d7244e4b7c92a835f11f90afeaff83a7057e551497943a7a5fa538c97442bf86be23da055c00f096e02ac15f83a703ee028c33280b90176155c8f391f301ae48048d391b7235e58041af831b06064cbc37e4557817602dc05c87470aae1aac97e92d71dd24ba42788d088d5702ec05c87470d5a489c96f86ab24a91ab605d80b90b0e0e5c8a5915523261aae18d835f1a11155e00685570e7a4b7c82b85790b0e160c98088bf260619ae9b095f083ef01a424181f704fa537a332c66501ae19ac24287470b1e155c08985a1150d155e96b85870aad19ae894873d2239199624287470b1e34246208aa50672027c6b18b510372176e2e18db4874f1d1c25b83a723ce47cc06b901524010e9e15f8747096e01a4241827d008a00a405e80b5017e445c65c83a718dd0afe0558483091a040c0fb827d008a514a0fbc747096e01a424191e701ae15e42c391f9227a27ac4e240ab801e120c055827d008a139415f848300d209f402280290e8e12dc0fb80c5017a02e488b858f18de168619e8a728b1f0274092826d0a5107de15f8747001e0e9c2c7809b013a2b9415881b904da306ca5b81f68b1f1d1c7f9809f05da2bec83e819f0aaf0e5c45f44e5a8a6123608f832e857f0afc241806904fa01140148747096e29fc08f848d01724f0c05d80b518ea4ce419c8ee9198a32a429b8790891b32e4242c817225209de40b827722390d7e27e85da857f027414dc747001e303213bc81709fa442a055c747096e01a424191e723e6035c900960109fa122c474895b0dfa4da405586d9236e02440a791ea815712dc8f391f309fa01a424186fd26d21b648db91eb050203143be802921ae025c0898a66801f12dc034848301561d1c33290170cd6580435584fd0e7a0d7c24282bf091a122c474895b0b1e00f4007827700820244afb90d684ef1aacb008e9326d2155c8db814f85020314014400f896e1994335858f007a405c05586ab09fa58041af8485057e123424588ef10fa1d1c095800f032a026c0a781d90e7a19ac27e8aa502263ea486b400f804204ac00a84b70cca19ac2c7803d202e02ac35584fd2c020d7c24282bf058e102c246848b11ce244447782770e7a11e43a382bd00d2028408685470a8a193c328851123fa16840548ab9031a2b140a28567158237ac69e82990536343c00780ff09960cbc27285568b4304ac33596010916239448b94270b7a16348fc95e506ee46f22c7c4b70cca19ac80b80ab0d5613f4b00835f090a0afc163840b091a122c473891111ca245c78b800d0e7a1d1c15e8069090644f402181ab014204342a3864f0ca247f42c791f90d5a04e48de95e50b42058c05446ada27a166c514817700522fdcb47458f8086120c09d858f1c1a28a4054826117ee1d72242c35f0cca469c25b866b01561aac80b84fd2c090d7e332901701561aac39e84b70cd613f4b0082e105960b5c205848506ee0e2401e858711c6465c8cd88e511de23a409788b310fa256c1af44218842051a355c6ab05960b5c8d446aba4020afc921435f82aa1bf437f84370cda0d7a332c045057a2aaa2efc38d2435176e27592ce81570af425b80ab16d619ac246c587090b121424682e105ae102c1c7912a891b12148d3914b071e0d6a242c2c705960afc205838f227902ae15e8b6b01550f6e41d852086af54ac31b40ab8bbe121416580ab0bb646dc18d83db023e0cac6374169865e4d3c0408fda8157177c1658485202e12dc33583db21ae00e424688e5122e23bc43580ab23b60d5c0b491b68157044c01c8069090603441ab80d3014602ac8db81e503be155c14086e723fa44f47578043185247e401485cd02720bfc8de45df890a0f6c25b866b234e1a5424588e511de239c99a886b1222177c8cd91a7202e1cfc25b866b0cca46542ed90c70072044c06885450156144438185568bb70a040348483008255ac05c85db005203fcafe4665a34e0b84205870101e212dc3359017057a01a424182f906ae431c0208665021a0cd40508279035a069c2ab93150a3e3aa4a33824713ee1f1a332d1a705c2102c39f85450a224c542ab93ed081a0ddc8cb45df890a469c170838908150d5e01c8356890b12dc191866a86231b9c188435782260d5a1edc4b70cd6405c15e8069090613fc27d84e70cca155c326851f0dca0f6c34e803f05ae0afc1ad8491247e03c486f88e505fa010405d939b122e48ec2e685df05fe48341418029027a5a147a9824687b7405c25b866b09ce) (q (ReplayFast.packedGroup 6 0x29606a8c648057580c4b6866d23be294c2ac400791ce212c36586b3032e46a2001c00f014a00ac34a80d10e7e001c27e81970916003c052802b01a2001c15084fd0d2a199439f828f0b06000c86a91a501563d6c18d91b4800700ac2c3857901a2001c00780a50d2a0a3c39f866509fa0a840cb93d100060afc86390d321721acc5598eff0d96433c2e684d312990afe01585870af2034400384fd001e029434a86650e7e0a3c3a380ab057e1b6cb01895712b24cd4995884b00121b448d1912b0f5e57c40d59198857f1cfc34a912d232a46cc7ad95f10632027c04d8ff2800f0294068873f051e00ac34a800f00d2120c15f91a90d661b2c4a68953265623b410f90d9015646e418d8f5b000e139c27d849123da47fc2bc877d017647ec3438eae857f0294068802b0d2a00fc49a8eeb0922139c27d85750af20afc3598bf0857f48c49208a372479034614780a500561a5400780d123ea48e401f86b3057e1b2c738907d2ba21a540588491008215d42c38583231a4bec0d59626857f47d401f86951761034634a800f096e1cec15f91a10d661b2c4a68953266a4cac4768009236202ac8688fb301a10afe39d8695007e23dc14584f10a0e226c44a88ed1096124436585750af21acc919922d146e48d2150c4fd0e761a540cb821e851f0a3c01582a109fa029439d8747001e0afc1818c4087470284b1a9592860713f434a873b001e1b444a988ed091615d4471821f12a2256c48a8069013e027417683031eb60c641d1846b0b8616d45248b730a6e12a45ae446b9b6a193c41e85430f6e14441d3c6bb0f3212d21d1cab903722a42181c27d00d2120c1cb90bb0efa25b48a342bf801e0e3423442a1814a0afc15087af071a4852150c2bf014a0a3c39d848300d209f4022802900561a543a3800f0d661b2c4a682a1266a4cac00485870b8a0c0c17fc4b70156031488b8c41013e2d4215fc0a5051e1cec007802b0d2a1b44150894d26564cd4241806904fa011401484b70af2161c15f80b905fe0024181c39722a50bfe1cb9148857f1cec34a86d112a623b415f90dd2726034215fc73b0d2a1b444a988ed129a4cac35982ff018a0afc247850b13122acc88c42bf80720afc00342ffa22e3d2401c839721810a864a988ed129a4cac147848300d209f40228029014a00ac34a800f130a12446e3848b05424e4c8888007018a0afe18d90e48543120c034827d008a00a43be80b9245a496418d8006851f120c034827d008a00a4052802b0d2a003c14792390d660afc17f86cd129a254c99a88ed054202c217fc7af071a41f215fc0a5051e48e4359802b0d2a003c365895311da0afc058c695223e00e4268848f09224bac05885750af228dc97b42bf814a003c14792390d6600ac34a86cb129a4cd4241806904fa011401482a18efa02e4975875124bd0a3e241806904fa011401480a500561a54007873f051e1c0415f86d112a623b410f90e10efa02dc05a923109ce0a8215fc7af0bbd0a86078848b11c615e42c1914d247a19ac920428f814a1cfc241806904fa0114014802b0d2a1d1c00784b70d661b2c4a988ed043e0a3c3be80b927860a847ad848f063600f41cb915685431cfc34a86b30d96254c476894d2656139c27d925b25e20c6c0038c1d0922027c2bc858725da57c48c3428f8d2a1acc365895311da2534995828f222e02c406280bf21d20ca418d8c1d000e0bb424890fb0aea15e4150912308d643b2147c8e3072e431210fc4ff01a300e4247402b814a1d1c00784b700d2120c015922925b21acc39f80d124ae0a04055910d0226087c8f480450052031488b8c41013a2a9210fc88929de0a3a068c0a5096e00ac91486b325b2003c18d80d123d257fc44480dd929a2554995889d000e0a2a068c4b7005648a418d80a525b21cfc3a3800f090609f402280d1221a044c2728c1d013a2a3a068c48300d209f40228029096e1d1c9e18c1d013e0bb458e928d033e0e5c8c140ab850201a424180412d0100ae01580a50e761a4c00784b701ba1acc365895312a224544ad821f050202ac8f080d112da477a10fc00f014a1cec01580dd0d261acc365894d266a4cac00484b7015646b2004c31b0db638f4004830281a312dc8f0806909061df47da90cd26d2044c8d685450a221c0a055c0a5001e1cec349802b01ba1acc365895112b6253499a8747096e01a424d848304fa011401480a309ca03443be80b9129e087c4b690070155087e965875124a5034639d86930d661b2c4a8895b129a4cd406891071456494c062911726da4b2a068c0a30e761a4c35986cb12a2256c4b680d1018a02f488b91050b1e57da068c73b0d261acc365895112b625b44aa88b112a62454434894d26564cd40688bab200e438a068c2210dae1b5436d90e31ebe141408986ff0a8a03442a3834b069a034c28d80010ca610e44868909054a23843fe83a31255037634984b700d2120c910919d04fa011401480dd0da225444ad896d243e1df406290db2406053e36d8baa81bb1ebc1c692108057029439d8693001e12dc0348483005603741458893112e225448b895b10961b4436587a70cd21accb0186fb244213ac28087d5243e48943be80bb15661a1c1418fd709c6488c90585750b9a0bfa06ec0a50e761a4c00784b700760a2444a884b0da21b2c06e86b3071e) (ReplayFast.packedGroup 6 0x1d1c05080ff19fa105c14746d58bbe000c2a382f1001e560c055874701860cbc67e8a5b0136584c2de828f0ac21bfa2efc27f004e000a061c0c30bbe1d5c35f86d48eaf560c06180ab096e151c37d874700d2003c001832f14b6005467e809b2c260e8c3a7c5c301ae0d5435546ff831a2b1236ad583090601cc99f86ef0dfd177e9fb9583018609dc055874700d2120c99c85df278e12d43cc87b7100e1b5404795bf0e0302447b146d58e8e12dc0078003065e296c0c685af0a52566c08e91168bbf1d1c25786bf001e0cbc52d8cfd051e026c20bc5bd2c2509de24180130042008c00182970d7e01cc047961b131a4cfc183966d018a0304185954910663d2ca6385230c7a07463af85708187560c9fb80ab0a8e120c04f809d1cfa0bc413982971e661afcb0d81d10a4609dc26c94550bbe105c99f86f11e5a030c67044179e6603041858417048d177e05e80bf0de109de2a382f10d7e39f424181d10a4602ac04f809d012e12dc03480290ee60a5cb0d8f3304e6560c9fb8277266e0ea4acd8f2d0b3e4cfc377835684ef08f413b945509bb1e64a9042778e8e12a408585de83a3151c1788e7d013a025c04f82bd015612dc034848303a208f426e802901be09dc085867d9e5a1e6c0c742778df651543cc85af0ace137c13b44dd85e21374082945483a30bc414b961b04e639f4ac193f70e8e1b54380867d0d7e3ccc24180290752566c796933f14aa1bbc0e885e90dae18ea380c6d505e20a5cb0d82731cfa560c24194550e06137499f802907523cb236ac2f1057a560c37d933928aa137406f8277a22e09da26ec27305e20af438084dc8cfb0314a33963b147a170c56444dd890639f417886bf0dae18ec14b961b1e660af49fb86fb0952560c36a8277222e137406180bf0cfa17a2380c2972c3609cc37d874704721edc40188330c761364a2a86d504ee121488b89890e7e031405f933f14fe2a5c67144d9820a136211cc6bf10221e6c3cc8f2d277208e2069c21f0916238c86b8579227a034caf891f88dff1da43bc868e8df757fcb0091e90d26479a36bc7650ee21a3a36acf331d3e3ae420bc1931e5902ae2a38069082e0bc435f93c70156233c41f822f111a1edc79688110f321e547a586b5a67e1ab63bc942c84ef1d1c13b85db81ae23dc35542779b3e176c5a840b18d5602c439d827725f257c497a40b1a5ee4bf497d813b1c1a082c05846ab8d561cfc99640ab882e027c15e80ab0372151c3a384b708d233a406b95ff0e8e558c356932d25ad1ab601f83270aea3992355d2d70e7a4b7a20bc0ab00d2120c20b8003002a008401380a104d2060c336c15b0365105e0478417107e223220bc08f015606e43a38069082e20043d293a104d2028414f8d12882f01a404780ab082e004c5a280a0882f1d1c0dc80ab082e025414f81ef83de338a14fc043012a151c06b907d117e0b4c0cf829f15f1105e03486bf278e023c039827f09060284014818504d24e440d940ab837211742418091013a09b48df88011006201441f866d04fe01cc04780ff27ba523c74f8417015519b604e809b0e8e003c001866d20fa065c0c685af027622fc0cf80d515f119b604e866b8542259c632465398be3144a3d85610c6b20042d745478c6a0e343a380d519d21d1c2a38635013a026c02280690ef61a9c0ed800f074518d61c6907d0a8e027404d86a7072e22fc1c9819f057e178c0ed8467001e2baa2efcac9147a16f4545455994d215641a1834115391566566833f1b0d151e3a385470ab23d8a2c7c22f036515662a3838d01aa1d1c04f82e90aae1dec1cb83932c76156483e88bf057e067c2338b008ab32c3c08f8ca914fe0ce463a832f045e3134a624557995641446744547871a03543a38547013e0e5c3a3839308e220fc67488bf20fa067c5884547808a01a4050947904d20e440d98ff3023e08f40c3808f065d1516aa687028a370cfc6b144e5823e523a269cb0120c632aa268c4a90e06445c65c446b8286073caa4863c869b566c181c0ab02490afe98892be854b03fc246428f98b6306419d8c30832f28946f6412b81420fdc52d40d18b8216d462e402b987e474c576400780061d1c00784b7005603440958007032e087a095c5790b0e47bc09d9136800f0344003848f007a034c095913f0af204ec8fd412b807a00042bc812b027644ac85c86b30d9625444ad828e8543027404d8af6851f580c4b686d305fa44d2095d1a322721acc09c86cb2376253499582a5073a0e3c8e440d38af2160c8fb813b2275034609591e923c2467435986cb129a254c4a893352656245c434891512b600248d680d1219a034c8f28585283e04ec89940d38aea04acb01896d0cda1b4c8ef8c2905fa4e9c62085cd23c6144404f855b277a150a068c5750226151c069960312da1bfc32786510b6a076433691df0faa479431a85cd0bb2156c8f1402b801e12dc24d80d10056044c14791e9233a1acc365895312aa254443489151162256c06985470a8a0d341a5960312da1bfc30786530872146c36b94c112090a3e24581978542239c8d4884b0c4103468f091a109161acc73c402b8006008400a8747001e12dc003848b23d2467486686b30d9625344a993352656245400491ad0056479432893750a8d00ae365895112b6253448b8d9f025612dc2c6802b23c5)))) (q (q (ReplayFast.packedGroup 6 0x1b4c36c8cf0825b23dc147812d0516000401d91450d66227c71e412d912e04b444a40dd804207dc06e829b0cca13ac90f917d0d660e7a14dc28f09ce0d542c39186851f48a41ae918281bb03741af92de83ef5534a49828e81bb19941aa8587232502c606983190156177c25b85470df608e415e809f012e0bac00180b101ba0a6c150835925ae07dc8c5435986b248848bf835d8d6600ec72b4359807e0d54145889510961b2c2c386b322910a8689b91a123c247cc2c3803d0d6639e4248429b804212dc0348483138a0a6a06ec0d3063212dc2a386fb054223dc91092d70d66037436542a1896e151c37d800723e50a6e37d829b23c247d47d98fa90416141c8f8429b853625344aa932b113a0a2c000803f244238f496b429b8536488431092d685370d542bc866d0c4248ca058c6fb01ae1aac095813f06aa00fc2ba85830af20a2ca6880b0847302ac2a384b700d208e400a80a103560a84007813f05350a8605580690472005405087470d7e0a8450742fb86820cfc55240e79526039c616423980d208e417d80a10026000c05586bf141e0ecca858747096e3d8c0dc83ed0e3612a41ac83272aba137a1acd11705ff3f8465b42fb80061afc0558a0f0e8e0a861f58f628473034c05585df00d2120c02080a1035a069cafe802926e63a7a0fbc58706a904ae37d85da8103034c2ef80690006553419788110d6e1ca4040840e81a712dc09586ab0a8e035c05580d3001e1bec1aa81f70b0e06ac45f41f78a8e04ac06b84b70d5600fc05580d30006008400a800f0bbe1bec034848306aa23dc14585750af2161c2c1889b117e23b44e280b10e7e19b2095c0ab01a6000c00a800f0e8e01a40fb809f013604aa0fbc0ab01a6000c00a800f0e8e01a40fb823901420a8462f81b92c6a1022150c7470156034c007823915ee584405580d3001e1d1c11c81f700d2000c00a818d0542102426e83a2854321fc1fc8c64847302ac1fa8238853f0634325959b0c6a1d3211cc09d0e8e1b220fbc0ab01a6000c3a381f7047202741f483f104ef2a2c54885bf147908e605580d3000607dc007874715ee316c1f385bf18c907de560814526b9034e1758072818708bc401933e8157034c04e80c301561d1c06a8556833313c494840d38186151c3a380d304ee035467440d381a606640479365018602ac2a384b703ee035c83e86ab060622fc06a837b186e119c15f41f781861d1c052419981a6030c0558747001e000c25181f7031a1d1c04d898320fa319415085c70b8a194a069c11f018602ac2ef85470e8e01a424180d3001e000c17880150042066404d8239299a1aec25a954d056106660cc80d30a8e0bc400780ab0e8e296caa6828f8e060caa0ccc0d30006008400a854705e2003c06180ab0bbe1d1c0348483033212d435d94cd05f608e63a3898320fa56720ccd54d2672040452d40d3a8aa034c9a1823900e5034ea2a819900e6519c062851f0a22030c2ef84b70a8e1bec3a3806909060a7c069907d051e344c32782ff239e470c8e384fd0a862444473848b11c615e41ae42ffa0fa0b5c945929d255200fc27e854312264f42069c0c30156151c3a384b72b860b8416991e723e613f406982fb813607de06a855881a7151c06b91f3096e479c37d87471a26193c2a1891111ce122c06981f6853f023c03486bf278e3ccc06185df0a8e1d1c25b848305f6035c14f86ab0052061418188bf266e04e40d483bd032e0284400947a85f73194ace8c5b158616ec2db8c5f18a25584a174199a8aa1afc15e809f012e08e415394670dde0bec83e80c30e8e344c2ef8199162238042dc8df10f06105217dc0c3015612dc2a3874708d210ec4a14239813a0af406180ab0e8e11a4548413f81ae1aac18188be818704fc25b854701860af404f8097013a10ecac180ab0e8e0d643644159907a529209fc4b70a8e030c15e809f012e10ec3a3813f2c6232e209fc48300d2030c04b85df027e00a404e815901561d1c11c883d05f61decb1d423989061edc11c87790f2d0bee055958301860af404f809d096e151c04b843b027e120c03485df00520bec0ac87470d920a9c2e18a0885f71d1c51e82ff2cbd04fe25b854701860af404f8097013a10ec0ac80ab0bbe1d1c33e875f028a04fc2f286ad0f3215843db883d2c761d1c17d46ad9e5a0a5cb0d86bf2b0651547a586ad28cd19f601084830cfa1bfc14b961b0d7e560c9dc8f4b0ed2560c35a46d58b8637ea336d30109fa4bd221dc6fb01ae1aac01f8303117e2df42ba85830af258141458417913623b405893d10e7e139c980930308764bca181c58716f9030e05587470e02030a13bc0d705a641f2061c28f02b2023c03982972c36560c03480a101fe523c061826107520c0a061c15900e6560c034828f0142523c07f82972c364fdc047966d107a1e6c35f85df090609dc061802906d606143bb84dd285a3d2a147c0ab0e8e026c7b141598bbe151c034848300060bc400a8021164a105c147818304be05640d9428f8a8e0bc4ac180ab0e8e1d1425b854701560bc40078003002a01a40508b250df61d1c147866c882f000c00a854705e2003c05584b70df61d1c03486d5045e08f41478417014219b607f83a319fa1d3cb0944178cda000a147c23d045e120c2ef8003004200542a382f1001e02ac03484dd167a) (q (ReplayFast.packedGroup 6 0x1c001845d107e03e40a28ff31c6205a49dc8799014a36fa0a2c00f046652da07cc93b001d029637086e31035003e003800f01f20c740a280a5037219aa052c007001e051404d831d01f22bdc63285bf18b6029420483771581029607c831d000e003c052413f827e0ac207cc00301f20576382870707b103e60a2951f000e003c6058145000e026c0078ae30b8e0514a8f8007289e026c007849b18c22be46338c43183e095c411860b01f23124254819681f303e438e9216828b0c74003800f028a02540ae811f0e962104af6415d95ee31947b181b912cd051618e8007001e05140ae832518bd05760348003000e003c18e80a1028a31944e784830b76170462d8c5103123d8c08f8ff30e1e0cbcaa7832b2ab6517411b810302ba108437c414580d202849e68355063a001c0078003096e01d42418b6b023e1d2ca6c881d10021ffc40288351c4e357c3fc83192a9a4d3caa79399277214b4b3080e9046e08bc11e81030df24fcc2b386912722556c0a281b30c6210ac1e1821308620d3460082a103ee30ca150c25b13a62e2c15089290e62597497c434d94ca29841a68a5e86ab0d740208355000e047ca6c946b1c4d0d760208355063a001c0078483139e047c7f995fd2a9d0d56003811b091a026c007835505620d66a8f95ec86ab047ca6c95890e1e000a18ec355063a000c39989ec86ab1ccc7f9831d000e000c1aa8839023e0cbc195822f08820c421aac0070e66000c08f832b0dce36fa1a6cae714c50c760038733027e4de2105c73301ce0d1452f413f854a3d8a06ac7252c89001e18e808f04fe01a42418007012a0f9406a83b72b7d001e09f831d011e01cc00386bf0006120c69a943704160f841a686f906fa2d621a6c3e104fe11bc1cc869f045e0d9411c420b84160d3403987250e96210441d8355067e134a1aac0730e4a1d2c420883b2bd90d3610580730e4a1d2c420883b000e0c868058a808417001c7b1413f811e001c19083e11ec6023c19083e707661afc034836101aa4f1c03980030e661c9479f8639027e082c82d933e84171afc13f86e704163d2c34f83ce8643001c047836101aa50dc69a80730d7e09fc0018f5716b20e64a2a95e3087e4d0c7b1820b0e661d2c41d8841027d035618e808f000e09fc0348483012a0f94147945101aa56fc0a68558863b01a435f808f00e6001c13f80030906004c08180a127020a6e34f8238851f0f945a2826910024e8211cd3ff0d1e1b9c99f420b8dca1a7c78f876b0e2104fe003807300062ae44d7813f09522adc59c8197067e2ad209fc0730e4a1d2c09f863c83ef2e34622887318c502062e08080827f1a7c3af84b28257540c1308247024a03640c240d395c21c3a003c00700060274039808f012201a435f93c71e6609fc06980dd0906047c3f387e110361e7c2a640ed90661eda069c07301ba03fc04786bf04fe120c34f868f0e161e7c3af947506d618f40628ac6800f000c04e807301fe026c03486bf278e3ccc13f93b72a16001c010811f291e1be40e7824704de034c7a580ed063a051a076c08f07ce058c19340d380d21afc9e3809d2a1601cc07f8f33000e000c010811f291e1be40e7824704de026c06940dd8dc21b9ca4740d38042023c9ae81430ac201cc08f948f0df221c4387966b064d02ae57a8c610b8a313a040caf10b8e314a003c09d00e6024403486bf278e09fc2418029023e523c74f80c51e964f7404e808f26ba01cc2418069012209fc01483b30d7e542c00180ff01364f1c799948f05f20c1c1a6824904de09849ae854909520f0c040800728da59ac40e883509a6034c0558b1315a2037457f40d397722e8464a8ce7179611b2055c0ab0163171c5d240ab89521bcc19385c72aba331c66f8c9919da17dca4e8cba810302041a08ae31816300c5fe8b890b8614d42198c050e6255746044081972a329c64f8c8d1602170c29a81c1194255742ea8ca4800f30345878c97174632a467184330382170ca3b8ccf11b2557446694af19b9000e25b806909061d1c2ef80d3000e0244058800301a6001c07f808101a6001c05880ff0136118c055874700d21afc50793c707ce2c3c0768ce92b3616fc1378cd719c615847ae4003800600a435f93c7023e523c74f80c509a23d2a076c0d3000e02c407f809b01561d1c0408b0f0d7e283c9ae83e719ae16fc67440b1800e024404d84b70a8e1bec06b86ab007e02c4b02832126d615d42c18579082d02c625b86ab0a8e082c06b400781a602ac2a384b70162001c39f8239057a025c17580ed025604fc0018485004207da105c8bf0b0e0c8a076c2bd05d604acaa6853b0a7e14c455640078e8e02c405580070356034c034804301420bacaa680ed14fd07de06f812d84163a22003c0b101561d1c003800f0d7e283c096828f03720fac1f681f719c6558c58785370b7e33142548cd6851f1d1c0968aa5000e04b43a3851a83ef1d1c552412d800e0af405887471ec629fc0dc853d19c503765e5849c800f02ac3a3800705d63032003c0b101a60c6425b85470df6000caa6802101ba04b400381f7051e47a427391ec851f13f427591de825b1bec900913d23ce161c01e93d109fa3a4c47788e923d622c44ad834b0dfa044c36993a721ad0376aa6831901ba23dc096918125be00ec1458897115e256c1a586fd0226) (ReplayFast.packedGroup 6 0x26422881d709051a2e7b4868a8907042c4ca898f132e268c4cc9317090521ce439868b132121ce224809890e358acb148b0d0b723352435cd57156e2d9a038c0711ced1bbe21f9504818b0314377831290d304240144861838610e4a2d841d125a067ca25441d8386516c20e8676909f13f46a247cfa74e19cca3793b30f9e02ec0268ecf01c24ec431289f90b263a52413c6a10dca1c44b23870c902f000400581528ff3208437b8bf28fd7187432f822d2ab91b463af8591282101f639f811500fa217c4aa86cf8da2198c3674415805e3c9a1edc41507b508e620a823882571054095429b882a0a6a36bc4150dad1f9e20a954e8fcb10544e24523882a148a3bec4150ef91f2e20a87ca89b7105426d47c7882a1f1a22fc41508bd148620a85208fc31054b2047db882a4eba3e2c4152a051e5e20a87968f73105468f47ad882a56ea3cac41512f1063e20a818e838f10540e34181882a06023c9c41517ed1e4620a95be82cb10540b2478b882a55823b8c41527191dae20a93fe8ecb1054a91475d882a4c8a3adc41528011d5e20a943c8e9f10549824745882a4f223a0c4150f89061620a8184830710540c14713882a1c4a041c415010500a620a80288d1f1054347472f882a02445e781248e5309f413f831d01f11c9e41d9352891b1e6473d44838bfe120a150c8250541003e246800e8e3b13ccb4d4719807e410a21dc03f08751c0634b9678895b062c25644258172109226cc72709b108861108eca8dff08847ee46fb8442394a370c221206d1b3611090308d9308847a146c584423e1a35bc2211f491ad61108f0a8d5b08847474681844240ea33ec221203119e6110902c8c5b08848014613882a0c64085945289c310dc93044178c262da219ac3c726dd0c761c4809993ba026418e8335291a279c29d852f13d6591c4ef4335863a0cd404c810b27b60cec4ec4335866a02641418281063a511408580230d0e275c4f5862d2c8e279c4ef84e113ba189c20b89e48a83589450a8535141904060809338866b264434883350cfa27243408a050a8219e44d44681863a523404c433593220cd408546798eea0c722a0c099050609f40b38540813302644dc448d82160ccc19b8a06813312344c88099063a19e40118687002e569c4ee8d8513be13843408e872b7212643f691168d0327741418281063a51144eb810b0cf21a1c38689eb0d0214c44f2860126491a4619c810a8d17042c19c89d88d0320dca73467da7be026232bc65713490266085831d04fa09fc4f3848d13224f6476980990d1619e43438681134a171ca6183fd1cf9123618e810b021a0ce476c955313b10c7618e848d04fa09fc179810b013a0ce44c8431d863a27622a0c3fb0731123618e83ed93b23b44085431d85060a04348867d063a27d4410848d08521ee41f6448d8cfa27d4410831d0d22275c3de83ed8216270414c871908b609fc2a0848d13e22694362878f2b563d44463431d93aa0a0c13f8ac1063a26944f083ed0b7e27c21f6c28304fe0fb233ec67d2a0a27aa348c67d04da22f233ec67d0a8212349f089f1134a171c4f3467d87ea19aa336c403089919ae76c810a8caf171c4f843ed87da02b218ec28304fe0c722edc26928251506b298540891b0a0c13e8eed091a3f5a2a0c28304fa0fe420283990ef65a8a177c8032a0d06ee0c48c348217274408594851321042e08589c113a206ec17785411cfa0fec1fe89a88a83573c140827f065208bcac642ef93a20d142a089ea83770bbc4e8810b139a150451a827f05025214ae783291336200c1178345037628122a0c27f05024e62085c9d104fe0a049cc89d1021652142ed86570a82267c29b8a1e8caf09fc13e90168bb72744a4282ef146a0d0c4cd454185de274408585410bb6266a2a0c2ef13a2042c2a085391439176e29a89968217042c397865685df2744ae7827f05020ca411795a0813302641fd82ee83af075c2ed466584de261a32ec65d0af215ec8ae465da2ca161c94346539b6e365429a95648c7b0fd420846398b2e516231ad4411721188e3598697058a1b322f2c5410a7629ca2efd0fd257607848b945db85060a043e9842e85f70944306853d019624a208bc11714b5082eb28935281cf039c17d820a8bab14fc2988a428acf1dd4318455b88060bc22acc8c91129153698d90f6862f191418b4547922e5792296c8370cb9147e07f8a308a37210c9fe45118886552a18bc71d062d137612f8211046a06ca268c5ad10021d02259c40706a112761359514891b05bc1fb8398890b15ec2c392ae8907130c9cf40ad8f360eea02dc0ad00b5120632186410ab511a6018869b1eca0a2a226c83f08e111063cd862288771a741454421a6e2124220bc5f32649105624084830971103e392964e87670ecc15c440b84c6233a1f5c44b0f390fa6131844d28250f3e17c88d2876f08d41168214874706242d6439f8e4614921bdc10b26790dae047954c86bb10d43de8d4a867f2e5419f8a4e8417082c620435b8fd61f9440d4355aae218ea1a6c8431cc10c961b083c0863b0faca1d42a1886a57220fbcc6f18020cdc65c41698c1e0944a534145907a1eda07cc35b2ba6102a007c9cf138e0cec4e44003801e000c003c83b2d29000e0018775001d000e00380f9028a3d8c00180ff02d1051615880f9801e))) (q (ReplayFast.packedGroup 6 0x3a9c77e88870f020e241bb819d177a11e42628573170e3be42158eef16be2dec5c089b5284e015c43a88771046355459a840d0d32211c0798859038a1f642658077016625fa088c111059d17ee10b859700bd151e10b805f0b2e033c2a385bf071e191c29a85bb135a19245bc864d16b626c43c6807b042e017c406823b0b9e0b3c7538efd110e1e041c48377177a13142b98b831df210ac777942700ae21d443b881f1666103434a884701e621640e287b1099601dc059896e8a8f14d403d86470c96151c5b8819d071e085c02f85f99d4e165c1918ec08a8f085c02f85c70b2e14d403d821700be0e3c2e785f9110e0ddc78885731dde151c43a45f9842e017c40688050c9608cc11d88870f020e241bb8b7708562cbc2fc843508ea2cea2fccfbd1f8e3aec34e96068a6b09041198f4e822306740888ec086a7252c1a983fd07fe067403d800d136e1dec13c8af086a701ec10b805f06a6221c1c78f110af608321a9c38f041a0674167411185aa2df2067c0cf1c8a01ec77a85350062044442d935705a23eac098857b02a50b4610b888700bd04460188111150a412416e800c819f033c75b42cf801a586c2fd8b14819f085c02f86df1f5601ec77a80cf17523e6a067c21700be033c8008d751f3e3ee473f87df1f4d0b360b3863285870b34324864d03422aec6ac885b10be4d5c47780eb09221a647718ecd1d5a139c764407b80f6003207bc3811ef501ee10b805f110e0e344db80cd11a20b0c03d85971f36173c7248fe5033e03ac16787f306a501ee1c680cd11a20b0c10b805f00f603dc7cd407b871a234406682c30bf2085c02f888700f6284c7f2407b936e0b44066819b0fe600bc03d869190b64d5c07545f9871a033446882c30bef085c2fc805e858726dc10b805f110e17dc348869505a20b0a2fbc9b7042e017c44385750d221fcc4b882d10bed1a4601e8e451cb639d4a4880ea8d17268434746358a1635122fdd37f02210b0e00687f300360904323864b046608340d884151aae2aba088c03100ae0b0c03d407780ae01dc0888f0c8bf303dc72445f7a77e10522f8c21701ee017a21eca47148a16ec52540d18c8e192c21e863501a23182262cf110b4613122e7c5cf007a00cc71745cf9d8200bc72445739e22391c7534551833e509a234c2d508d114d60ce819f1c8910f6323864b0c6a314a13cc29714060b4471a4245807657ca10bcf5904f210f40ec821702de09143238cb7087a076412286490d1617dc3a9443d84f210f42a88173048a191c32485351b5e36e42fd8d9c8aa310f413c8167048a191c3258775263114d629a86070be236ca29acda30bea366a21ec279048a085c21e816f15a910f61228647178e16f467a4279848a17bc119823b04f2084c5cb8649048a10f42fb8cb4887b09143238cb684f309143238cb704f215cc2e7843d048a19242a885351d99173e40688050bde332a2b9c279087a173c771443d8ae609142f7843c8ad717dc3078db2887b192c324856b16aa1dec0108027087a57f4323864b04761d7498c457384f2192432693b30ae61a442fc902a8d2309e42b98691048a19244b447538b7a2d32348d04d0bf31e042e7c2450c8e19240948cb50bea32f22b9c5cf0c9209142b985f90b121b747f245f98c92193465f45cf8c9219349d98245203e15fc65845738b9e15fc6cd45358a6a2f242fb8db0842f091432482170ae61824a214573978a17c45e044178d0619d438642798e1e19242f7864b046608ec34f87ef0e1a085433d8683087a56142b993c70bde08cc11d82150c9219349d9824504f2105c7628fc32012078ca7844178bde08cc11d82150aa2144c20b4551848a191c324864d1b1e36442fb8bbe882f3b342f78233047608542a884170d15154612286470c9236bc5e385cf03c63f1a20bc5a3205d09e611d85ef046608541228ec91f8a078c5cb4245882e17e427484ef1fbe105c2fc84f709d200342a880611d22401402684b7001a39541228233024e3ebc7b6831b0f7e228c45382788aa31a4420b85f909ee13a474895250aea586c2a89011205e173c09885a30ea64e1a20bceb1082d17e63c58f5910e61a0c2fc901b0a063a343c484b71ffe5494323864b0e1e1de43b9809b0e351e267ac8e5120360034323864b0c9a12f424d945500c20b443c48879019a0bca43cc2410c8e08cc3268149033a06c44de48739eb217e442bc6a10e191fce02b805900c11e2e7ec84fb20351de632586491d7a57f42b985a3203d00460088f468d23105c2fcc5f90a0213d480d45f9a05613a481e44178c9219349d984171d46140c81e44178a02143474842178c8e192410b8be1178e17e45f742178c8e192410b84171b391a2e6958cf4890f0e24243441b92020a9c20d8291052612b43b587e68cd7193ca864657a03a497415b45dd87261772055c7790155156e305873089071de43b4868e8157055c3b48756810302ac0408c530b862be213ec10502121e2a0ebc36f06fa3a5a00ec10b13220cf419c89eb13b201fc13e899103ae009c00e8023002e120c299869110ad120e4c8810b0672280213ec66b1322075c1fa89df284614dc4f341d79322042c19e89eb03ae19ac4c8810b04fa09fc19c89e713b2156cae6865683af27ac0eb88410132042c4c8811f06721d243f989d883af19ac439821b0d16) (q (ReplayFast.packedGroup 6 0x14dc6ad405580aa170c2dc8d788ee31a8c69247658bfa12fa3aec04b1f5d1d4eab78f8c8e8b1a8c691472d8f461e7c347443d959610f2385ca9f0e151bae375807a8e1714f49af46df86220caa35ec6e70d1d1a4635187108afb0b8c2be464983421922345c2310486049a33fc25f042119be01c857c8cd71c443e1868e8cb711bc238822f29d9188e21687d10c451936351958e87671af41d944b3872e12ca325c77b142502ce059870a8c93067c8344647ab16425a319c3090c4518c602595b08c470264149868a842b08dc11782148bfb01343928e9f01c23e8c07245fb8be2037442b45f98e1a035438845f78d3e4232059c797016517c602680e08bd326ec20445cf85d652a22cdc573097915f634a8f74843f1a5473c821e8aef09b4092457387c63cb22b3c0411f5d153e79f842c8a8f20ecac1874a888320ec9fb8441019e0aea29ac23301c1132e73d869f0f2d13163e28060827304e4014448b846e08f40a3447994e229b41e48a80881b1f1c2f441a98f26031c01441a583a605960e7802881e701240d281a90466059406f81f101e50fa632d8659045a56d21d4d285033e45fa0dbc1b72b090e76149871086b708bca67435382b605ac30942ed860e074ca70933e85a31a8411c4165803a08cc024816501bd06ce0c481b280df01bc0358060859f0b745be42cd8d4a590a161c04515550876298821c85834774144c587060909e63b7829a831f0f8c0c74247848e06840ce912e848f41d40cf906480e31a6c144400d801a01c2052c00d01490916006835a825700340954241801a1cb211dc00d075108ce0068eb8842f0034985420d801a59b20e2c00d26c106de0068e4c82a70034abe4111801a1dc207bc00d0ec903ce00693fa819f0034a0c40cd801a309a059c00d0e8901ee006881a80c30034123405f88020fa202bc0bb104e33ca02acb3f0b6a2cea00dc01b00aa313c2de8c4a80ab170cb07401b95e22bcc2da8af4801b02cc02a80b300f6003400d8f031cdd006e2ba80b3042e017c32386490aee0832006c0f7001a006c03d811101e6018200dc07b00361a54006401b8cde02cc02b807b042e017c006820d019a006c36f80cf1e0e122c472884902a6018428984c5093d054e03d800d01660334067848b11ce212c00d820d1ce20e3c77a40f7816639bc77880b3042e03dc33f8ea281ef01ec02b84fd1dc902ce00680b30596586a059c07b007a015c10b805f0c8e192405993d1001a1a54a9c821f0922139c76f85750c6219bc3f6902a819f015c03d84e709fa19243268f211d5a3c1a059c8e71096015c03d800d00361a5475a405781ee4014006806100f61a5402b80b302223c3406680cf033e000c1768fa68223588403d40f780f603ce244854e81db10e439840b380f6085c02f8579016503aeabf8d95154e14dc6db40d18cd6376a03dc21700be090432382330c9217c403d8e8501d603440d9859b0aed03460758195042e017c44385f11fca015c1c681ab1dfa3b04098857d00762cb49ab80d081d717c4075838d1dfa085c02f838f1d8200ec2be88871fca04c4006961b00361a5c1628245051657ac44985bf06ee245caf28f7a81d717c47cd807b1d0a19bc7ec821700be191c32586490c9a03ac435859b1d82067c00687af16be2dec261931881d7085c02f86470c921dec2b3407b80f61dec03d80eb0be2085c02f859b1d820904409800d2c36006c14b80ed1f360efc3d7819f048a2cac77e839d01ed03b6006821700be221c2f88fe500f6166c76081310aea0e3477e86971a060e247de40eb842e017c44385f11fca01ec2cd8ec1026200d42ba8241046606540d98153071a4d5c77e80d1913200342fe961a80f701540a485f100ae0904323864b04660034b0d807b10d606cc04f838d01a20b1477e407b8be2003400d961b100a204c3d387b7048a0e3477e405781da17dc03d803f01da015c07982c115d2085c02f88871cb615e4ae088e511de245c43e8c2f01d639041c18e2e81e703b403d821700be044471585f11c920c0c31a80f31c5d0446076821700be19bc72881111aea3922088c0ed00f6085c02f83031a8a38bc27880f39e3a39a2076c21700be221c02b807b05b200c408880ed0aea165c5be80f281db015c1e18241046606dc10b805f0c8e192c409864901d903ce7f280f30d223b02088c0570786090411981b7042e017c323864b1026192408840f3957623cc431407b80ae0f0c03d821700be0904323864b0466204c32481b701e63a9c088c59b01db21ac076863081e7085c02f888700f638d402b81a101e615f477e802f02923c442b981312c0e0b0c43a8667098a3302079c07b1c6a00bc02b81a10786090411981b7042e017c32582d11e2215ec075887710b22aec262859716c5033e10b805f2c0e02ce443902e80ef22544258e5c80af033c02b80b3022201ec71a87a7001a586c03b801b0c463e0c1228955007e38bc44e80f31c91044612086470c9608ccaf3886a81e701ec71a821700be35d48008e2b28e239a2059c575042e017c2cb8e4900f60c8c71a407780f6003413c961a80af033c1a980770aea015a03bc21700be0904323864b0466192443582cd0361015e0678547071e0d4c29a807b042e017c325805716ea06742fc405786a614d403d821700be2034323823b0c9219342fd85cf0222) (ReplayFast.packedGroup 6 0x4b3442340258f4a5402003c16d2d2e001c03f944f01fe103ca4280250e8e25cc6af82d1037a0a9caf641bd80fe103c3028327097e02741e841b7961a33941ea8ca680ff06dc3a386f3029a0ccc14b80f104fe001c03f88f1056a027415782ad26b60bdc091887d0d46012c1b1836506c21cb40c780db0eae08ccb2782490782048c064935b000e01fc4788605064e0d54aae81bd173e240485681a104b90ad63a38333056a048c6af8656856b1d1c1998d5f295106de1998747052e03c415a809d26b6048ca038d5f036e0aea15acd5f05690cce03f8f9d06650fb64b985208667001c199407b8f1a01ea1c5c8e3066901fe0b6951f00fe0e2c17581230eca01fc175859a871701fc1c5883b07ce0ff4b3586b880ff0fb403f802507f6303c133802501364f349ad8c0b0b823d3c60243ed87fe01fa1c5c0252bd90d666768435193106a64778b0080ff0d64b4b81a9289e0f0c0128123280e4d6c3a38f3f019255ac379807f049209b413782610f3e10b41c582f300960ff4a418ac7078106f66538ce7174201bc66d882b03790f060a683170c0a0c9caae85af0a9210742e38ca7196e339c5d08cdb0c2e21821c5cc1117fe302c5c48bfd104a571203fd44f0352048c345935b280e049c11980fd00fe0bcc3ef83730f5a0e2c0a38123280e012c07289f92c2a12fa03fc747024600945fc89c100fe20ec3a58721101a4e220d4c1a906b30f8c1ac437f88c20494095881286b30f9c199c02506b10c5e5808b0d11de23ca12ec25d160106a6a27809d004a2fe403f802503522b8a03fc02508120c5c03f8c02862f00945718bfb02f6116c60784090f1e1bbcac48ec317fa30445c487bd103e092c0e08316835300944e0883b2c6a1d2c6058721101a170c6024153906a1fd2037c8e9194d0096199802504ce0af40d4806f1c9e0f040a9951b030e06bc1bf83bc82a70af4199802504ce0fb4a43872501fe52f49da8e9f0096054a1f6c2b5113e0aca037c02507ca0094199806f01fe518a0a9c15301c901be0d482bd052e03c401282670666501c03741a986660af40d482c88783506c9aa940f009e511a199c09b004b5a5c012432593e604941e080fb05060d8c0144025823e009206dc0d901b600a214cc517199906a63a3941b0245009615e80250e8e048ca0d82c9097a12fc2fe8072804b1d1c6af94d90352009415e94a90e8e037414c85f8863b238458042998e8e1a843df41a9857a0fb2012c747063a0244042814d2c9e0a64230833309a627cc77389bb064a0f04347802506c61b940d444d3823a046c45d881303261c6a199c7470d4212e415e8002863b1d1c14c883b0e961c843cd8461014a151c18e848285330ccc08f82992c9e5364269433390761d1c3a5871f0e421a7c39486d70e210a66b4b951f0532001c15e871b064e0f4419985f390e631da1e8d44f011e50d407f94850e8e12e46af82d08533001c1e888e905310f46a8f83d082a719c433996632b5a054c18a43d1857a0f442f9944f0666539463b48738b8e2bea2f9c26110e60acc3a38d5f04c2521c07f944f2cc656b40a986f887a30f44218809901550f462f983c587a20f1457e45f3aa3e23f414c871b121e17ca14ccb0d19ca321419a82970532513c63945f391e6171c67685f30ab632ea479c8f311ee1cc2480c5f30b8e23da47ec465057a0fb40554831974a10e4676443388662eca2f9ccc70a5e32ea12ecafb161a2c0c5828b0b1062097478985f31d39202e40587f491ef2c0c2978b0491e72c4c3058b0291df2c4c21a8afe91d3409c67348e3886a32520afc15f02e200a2415c82b104a33b2470cb1308722b4246dc8db11c2476c16c90a691c30b6c172907691b749fc8e082dd212d234620488c99d4a1c6a2dbc8c911a233942db8cd491a323442da8cd8919333444648ccc82d705ac0ad8028914f16ec60343cd879a32ac1e28c8887af0f5c65583d116210f5e1e983d71601131e3e288a6883b32ac6768ba519be131c20e48d797fe2b8c1e38bfa819f03c406748d18b8223262dd8cc88c0b547c38d45178c0a145a463cb03196616f465b48bda5aa4b3488445e78f8e179a45dc0d901b622ea3c2c69f0f0922ee2308185005201840a083c0916b13b495c47d98f361f62459c50309d213ec88243db8d3e0f6a43bc4510f430d849154019803212d20c6c18d10ed1b063d086c0916332446d0442f88a20d8421748ad89d64452455cea52631229e0d284508fa712c4014437188a20dc43e948a58dda01ea451d5312ae9227e3388bac911b0de41c283bc910f030418a8313039e1c943f0472daad22b1c13094828e0f1c1438387410e5921fea8d8e7a90fb53fc17b425384a6295a40dc81b2741163e11e858e88470304211479f8f3e114243cc0c1062921de2b085ac90eb4d6c0d84873810a249a431cb1b126e347242fc79328c5216e3d2818e90b3058c014444185e2019c1788e7b102a1102423c4e722251f6e06c87da8fa71f4cab9482787ea1bd240dc8390e1d204e11980e4901b1c7c2914805a8ae0aea037c06f05651fce179859b05ed1f7eaca82f28fb3029424147d1845e0d4c99d472d8e5a01ea035c06b05711f0e9f184be8f7f000c25c47a3819e0ae23cfc371085d1e5e37187cd0d1d1e3651087a10d1d1e2e155868e8f132c1c6b685bd1add1b0625786c08ef3))))) (q (q (q (ReplayFast.packedGroup 6 0x334151418b898e1e7a09fc8b5220104ae85f84ed22e104766ca8d8d0b7e2d1a08dc1a90b86339c4718ca6822344c42c391d0819b14246234091846a116a031c20703f6018200dc09904125a8a007c01b001e024408e94b70122018c042c007054a0ac2031c00f0036010403380a1023a018c41f93a508ea0334212832480c7003c00d804100ce028408d811d2bb20444ac193f700c6575c192941d0e5e3a7c33d813d062a073c215801b0082110c0ea4063801e019c08895832bb24fdc031883300360104050811b010a12e49f1811d04fe04ac11d8029016e02e4119842f076a23fc1cc41118036010403380a1001e021425c811b023a09fc1f395d7064a507408880b90cf600a418a81cf01ca110c51340858236047403395d90082023c03980850762062cac1872e810b01cc13f823300c211ac014400f810a1efc0078091003e06e400393e32bda405c17f81ef066e14ec63940858f7e003c0dc8091010a12dc4644085803e575a007c091000e04fcaec801b0122046c08e8085000e1efc02082b1023e0ad474f872f0bf6003c83e8b0f19d2104c2df829f19ad003e003800f06fe10221b5c36b2631044608d811d08c604441d34529aa4e2c3a0a0c52f198904f609e814089a7001c38743e784fe0dfe1d8837e879720f443240e7a636153407384ef21e10f16757868314650e9e1928fd087432d446d485bf1b750dee3f7879c86ab1ba43754249849219c2196c04713fd0a8e88384f72595092654f8aa50a6e364a106c2e105a647ca031c20d0f45008e12491c680371efc9f18023054602443df84b700c6047c1bd948f056209b4a5b801a804702444f987bf096e008c61a96350ef621c2011c7bf27c60244042832d0f7e011c25b806306aa008401180fb07ce36240f788d1056a41f21aac7bf096e0244a9e806306aa36240dc946886ab1efc02384b700c6047c38d81ef07661f8475280292bae15042f442a381221efc25b8d851b12135c07d83550545006e04887bf096e006c03183a713e61c6c0f785b10bd22044298853b0742330a1d3c0910f7e12dc1bd88c906490dee1e280c486ab137c339861d1d4102463df804706aa018c048436b887a14fc689432d8f7e12dc3508ea100c61e0438740e7a63643ba054d2bb2236077c8c440a586d655ba02ad4670d1a0dea015c05511ad006e1d380630f7e011c015801b2c960d54048c56b0151006e3df83a7096e00ac3bd9583008e018c00780a50aee58d400d402b8056018c1d3809101ce0cb44c1907d0a5230549d1402b8f7e0e9ca11802b0a920f2c9f180f88797011c033860501410cb604287bf008e0e9c19685488153047c3f08ff28037006c05443c5aade1c0a02ac3c518fa0f2c580401b8aea015400d834109a6346c5bf44d38b721b52054c0a90f120d0400d43a780c60e9c1fc84d28ce32a8c6c885391b6917e65878cd70b72333a2bbc799186a534c4f9835488f732e42f28cb687cf1e4c2bb43a7874e018c15881b905fd0ece38d818d064d0e9e1d3801f08f50e9e03182b794e630041a18cb8801f0ef400740a586aa15ac3f081168123029404840dda6720e9a052c063023e029406e82b72c962b6c15842b780c619d47b140dd8eea019caec827f00c638c4a0e87d9107e03747b140a5823e018c1f383f91ec60ac456d941d1c6220ccaec806707665074aeb80a50ce217e206ec2b701ba120a33ac0630cb30fac38746578ed60cba2fecce329f62c3a2f4d0172bd9024604880630e1e112c9ef82fe88f7018c26940918bfa11ec04885e927c6011c25b860501f2272c6218aed005616fca3d8d89187a200407d94d28c0b27ccaeb898b01fe362498c45fd88f602442f484b71d4a011c0429319065b51ec6c4880101f60192048cb6b01210c96aec80672bae03fc196409188f617a40318091064a03e46218aed005617141378c3b130e1c3a192d5d900ce575ca0e80ff0ce2348c196409188f60bfc137808528f620046c480ff012212e403983248bd30bfc204806308f61c3c1378461106e261c08f947d0e861e94122459b8e1e15c641b87ed0cb115b65208aa70b7e2a822b5c0152841152625b88aa89a73fe465c447b80c6039a22fc007023e5364713445b845a084220dc3e3083501f6171807c80b711ec02d4239877a08e214dc3bd053510b604c845e883b18342b543d78bfe1fe20ebc76103ad0f46ae787e687830ef43a741bd8f9a06f2176c10305d90ef6a42801c86cb17642c5867309c6008433a85708483025c045809d003a00a2067c297019d065e23182408287050c2b640659e021e42031c14d0e8e2dac0038355003a018c3df84b7008e1a8424c80a129a60194a898067077a065c42081b90bd214820cbc007032e0d921dec007003a1d9c1ed4365980232dc5398b37195d020654987791ac1018e0a6874716d6001c1aa801d0f7e011c2a380a100ca018c033934f01f2389ca11808086c7274c61f4197832e10f480b82af8a6614f4abf82af16b50d5600993c0866720c465542d1914e303a15ac3d72851066615a84fd03310ad694b84e7253d06161de8f0103090abe2df8dca855b01fc973911b09e64b5203fc8b300fd09768e38b7d2509092616b929c8103065c04094d30b5e12c49724141828201820dec369085105b638985ae80f3193c5f180790c0e18245e6407f917a) (ReplayFast.packedGroup 6 0xcfc5c4472baa4a034a394c04d03a91c86414872086270c4c18786ed1fcd1c864168ce88603329c1808ce28677276419d86ea8e2709bca594703a47242c4aee91f48df32e9456886c18b8e2e82342c58b093119ce01083670df1195e7b78ca88a2f145c5ca4267800e099a304cd4f1959157e003811f15b61fea1d1c09b000e1a12133c11f1942333c56d833b18e1026e04d946104ce026409183a30092056c42f426784ce0e1c43a43a384ce21d20a1d5b702860e8a068c0d12ac9145e70f8ba2843b08743048607174d0a664f78cce843b339c30a8ba0815f4b8c85891f5015e4bf210bc29701e206bca15821680f30a6403c8517196d039602580e4828356a410e814119c510be125842e8a931d1c069c4bf023e152432b809705d60fd437a8673065e0f4411b836701a505b6010856102d9152632b84bf023e593c0ab809f064e195c25f811f0e961524b28883505d61b04b2794d902ae3cfc04b808b013e0f0c00e869f06ee0e243b7868f05021c0c9a389db0abe0c5a2a4c65707fa1c842a487130ae233ba2a4c4bf09721c8432b808b013e152443547218cae0ff4390893d0e251c8632b84bf01161c8425c870f0c6720ec31947218cae12fc04587130972152438747138cae12fc385c09f0e35081607182050a691c1e08f8a310de91c165408fd319d10a7e254829e8c23156422d855b1505145e28b861119cd01aea3a806b06551c0e0b286de8d7b1c141ec46578f7e12fa319cb230e9506ae0d5800e8bff1704540457faa52333a270d3331801122e7168ad284f31a7c13c848b0bf510763588f40841b18fc32186451b95008e106802285f7204499f42e58c2e138215dc0cf05750b7620e8b9f178e2fd42ff8bee844b0bec11281e685b341a48bc82dd22610a8e15182d9215e0b6c83d42d985ca0b648f94565826215fc5084461855a16b20a3c5b1028d0f06230863280130b2c00440f581ea0f0220ec41d0ac9106e1de865687cb0ef420d428387c60f9209cc28302710a0614086bc8dfb007400389b28ddf00740038a168dd7007400389ea8c6720d438343db87b61d1a311c6330c4509e61de82788aa3161c2a8457d806615f21b4c36902c91ba62e38ad08daf32b446a8cea8dab1e5cabc40c388e2030c23745df98f22a0c19e8cea855b08d411e82ac8153177c05446b9a91a0c9a345cc9d118a32e233ac0cb14ed19ce08f86df0de919c600784be888f57f4071844706dd179608f832b0de911ee2f2847a8bb729f46718345194d10060cf81a120d90d8e20085da84af095c1b145458a8a03122f2c6710bca14f453f467194fa14fc6714605854e128a2fdc6130ed64cfa2eac095011200a203dc80100f51596a5a85fa832f17540cb44e389561cac29241478392031a084c021028e15942714073a68601cc084460183ea060499c44d189a216fc2f6c5ed0a7e14cc6ee45ed959a14c455844d189a214fc2998dcc89a32afc2988aa887d313442c583e889a313442d540358bda00d401d90d08bdb44dc01b90c08bbf17b42ef457787fa15da2b9c1f50a55149e3e3856a887b149c21e833d1a250f0600e8fa90ef9027604e809b001d0db61e0836d0ae50ca62c6961685df0ca4177832a8bf736e43008e088a4f218c2fd8527163d17ee43189371a2d17b60f181e5218117a65649559152115ce30983288a4f16ec2e38b1882fb05f43a642498ae601ca084c5270a4a0424afc420184921c2c10045b1846e08bc10844278c264cfa05fc0bf19e5081e8ed8323256108061038aad0a624d7a0fac10510d106c60d8820103ea0182156c0c70e2506f604c81bd084e1dac156457787fe003a03dc8091022205403d43e587ca003a0b8c0e302e207f429a447588ea1bf22b5c7cb0bd9156653e80cb1741153663683c918d113665818cb10b8a32ea00cc4d900311526591964e8a832c4c4838cac8a0f141c51d4537993a0f1c63f450f961a329c1e38c848a0f390c538448fabea22946ef447f8e4659f223ad363091d11ce5388a8107aa28ea235c46b0a12142c953446ba1f6141c87b445b972a032c5384443996e32bc29b8a72885f0934523436384b6094451c41e983d20d8a214d2891a8a472a212c2f5005507ee45895910b8617045a9408183f602021dac72507a107a64e9847f14c906660cc928d2c5e4a120c1c04f281d00ae01583b503d2060c0158409a8463d8a1e6c3cd2c190fce27c929087cf42740ce9162876b00ac1da802b28463d8c14a82b0876b210408f874887630f7c2ac828a864b2d440cbca410a722d1a0c1c0072d2100ae0cb8183005606d426484be832f3aac015418380560c946e187470762099c1f993e90306065c15843b180560c946e187471ec50c96192802b036a302c607816f0b8230121d3c269108611ca15cc1891d4a599c15c4331a8ea389a0c1c281014e06d4a5e9385009202e40c142d185a2302a053c22f287100ae1d383310ef621c4a458e4f27c6029c25d802b011e42021d3c33106ff20fc3bd8315862a1eda198d5ed064b1f0c72743158f3221c215ad3f92aad0abe00380e2819b033498c42ad846e0cc209ec13d06dd05d60ba885885474a7484e82dd238d04060c08100853f06042924165885210ac183816484772d1c0658ad6840f14fc6ec41fb83f614f42978a9483f7143c54c40cd855e10f203fc07f055a)) (q (ReplayFast.packedGroup 6 0xf1213dc1130e8e45ec39d812b0c3641a203ec11322f61cec095827b20d20b8c08a866505ce01f213dc00104f645b2000d179022645ec8b9800122620b5c427400186b641a400082e909121efa000d14322f21acc00091310e322254425888922e50006089917b22f21cec8a182cb0d3200048a88621129a4cd499580088003450c8bc80010256044c8bd850b0eba42fa000c6b3022645ec39d82cb0d3218843378453129a254485f80012656256c71e960306321b4c45c435b822604ac20b913122f645e41ad90bf084613c48b880bb0096038220bc2d5022645ec6a284fd22e501f603e915a82570274118812b022645ec8b9812326b6501c27584fd22e245b476789410f9d04ae8b9800702265a1c8bd4113825611748b9811f025629cc0898115217e41a402095fd01c63ebc20b842729e63f3220bccb90e1e0d149ed8c9c848b29cc37c833e825704ac08f809922e609148b884e722da549420b80e30be25604b3e8140848b04ac372805722da13ec2fb9176825708c408f90bf22e604ac27f850322da45dc30b86df029a091222ec0070df21c3c9ec833e854b0a9405842438e4a29442454231848608c422e8463813a049a22ec819100e118c22e874b0de9077e0ef80b083cb1b6c23a41df83be45ec86281e5232119963a38a668c37045453f41df8c36078c0ef91268c37440c0f092c48a871a4c2a144f5800e1c32095c12b22e50f1634680c517d61d4a016c35f0a0a23fc8c5850d25f227fc0238053215e47cc0ce869b00590d7e1af90d700a627fc892850122390d7e0b8911d0a0244941af912106cb0d942c58499002600541e2435f91fe430c88e8501224a27fc023857b20c200ec1af82850cca576a1afc131113621ec27a41418282001c221417186be05c227ac19d16590d7e1af84f109ea13ac96b44f59aea0d7c27a84eb25f10d7e974835f0c3605c23c8c09b000e566230dc5011aea4bba0b8c1710a0a22b20b8c61b22390216042817082db00540b64179871a05e2217c251085d1be600386f88e5b09843ed45fb877a17ea0b2c09902c91ba6571809b14b1199683082d521ad105e00384170e1e5494374866502811c96125824d049e28fa37cc09d0d5e348a374c6a10c2e0402371c2bd001d1b7e3508c9a8d8f1b1c8f9869523c11b1e34b869d25ad117e22f8ff28a871ce428984eb12da150c4ac435b8a16108a11cc35b0471150e35888a91096244424f86c70b76150a360c6e507b108fe34b87390a0a4d1411f464d85d219340de95530de9058635481608ceb0104ad2461b89f24ba22f4c0a90161084e11b822f0425173687981e122c50eeea2a83ba884700cc21140f3810a03ca21ecb43013617a2078c09d087902161cb8085071e481407844938b0a186a0aac03d02aa4f94249452f8b9a345226ec1b50a5e1372339cddf10f208422eac25f0136007433f959f0baa4fba2b3c04d2b4914be04d85668887110c3398a7d0a5e29d2339c5330a7a330a07bc09b003a03dc3dc40e78a96039a335c09d097919a604e84be8c2f1b9442b44558496093c58043f388b2115463e43d391464a7c1f990f283d3157430e8c2a81d708f40b88535008252b2040c0eb01020f4c0f4460d8dc619aa042c46301e20a5c22e808480fb06843d7807c8b6b0bac00745a185aa4e0a2bec2db060515362c281e302a1152645b95ef0b7e41221a5c11506950a0e1418a0e80ef1a5c03b8f3488eb1a6423a45178cb21bd2272c54d13b5108e39d86930afa19a423a4085810a389a1cec839106a3d8a0b4c7bd086e05a21c2d4d306e705b43e9436d98de168465c43699bbe108c109433f800e13943fd4037806e354479b42a58cea32c210ec6170c1a339a047d38b011d073e17b802a82fb05f428b41bf800e15220dec6a3037a240c36f41bd837e01140de8385084906f60df8045084a1a8c1b9872d037906fe351836d0dce06fc392870c837f1a8c1b686e7281e0f440e7867315c20e720ddc6a3077a506c02581bf03761f0437380b90f92111410e82a501c1087615482ab06d21a3a0dfc04b0d4606fc74f870f000e03820dfc7251fb506ee02586a309ca57f4481842682f30b0c01540b182f22b440df8b9b03762e8410e80b1172a05e4568809b068a293a0dfc17915a2026c0588883067d02c60bc8ad1037e2e5c0bc8ad1016227a45d0421da79a2e8a0ddc64f0dd205e4568809b149e096c32785c10b6a2e945ce87990376062468c849b173203bc3ba8ba7043a2c5c38b8ba307fe39ea0bcc6c1174a05e45d085c30df11e3614b8ada8f131e6ca9746c182f21b0237cc77b1735145e25496512a1214aa0bcc11f2c9e145c1388845274251ec1fa81788a2f2e8c5ca8517068a0d045278993171105f6254880302f91ba65d08789172d02c6374809b01623bb45d346e997460d343744403801e00aa058c60b10461e24527825b0caa24e44af878d0e66193c0bc8a2f15a2100c41f80b0880728bc23884030df11e3621888fb087e2e4a3c4c53b0a7a2e8c0038a4e8efb20a44118cec8ef31b9450c47658136532c00781228ec3026c007812682ff00e40bf94ea8e9f34fc58647499006202a3a2c09d29650bee9ae85af05f63cb23a1c2eb03551cbe30e855d0fd6197c40489608e5b1cb43a293e3000e034a396c6a31a460b9c373934f2cca08dc79f8964867f) (q (ReplayFast.packedGroup 6 0x5c24482e3015500e635680170072190431f81e10d02142c0e886cd0b120cfc40741d1802e161c0e886790b1a1ab400b81e10d02142c34c8641067219f42ec8d9a83c31b840e88679002e122435686410c7e1a5411d82e30d9a16240f085e1166108ee00b86950d5a08ec38e867c84771b94757802115650746356801700721604b3b891b11d60db4370407b8ffe09ea00bc3c50d5a1bfc11083cf002e1ab436681e10c8a190403d81d107de2f4a0e8c6ad0d9a0784320864302fa0fbc5f2407b83c21a9432286410c8618fc5e38bd5137e2fbc5f384f70a1a12a433e86810dca01eca9a8adf03a2011c0ce86fa83a3136c24c40178b2e1a94110864513fe005400b80470df60674b3f86790ebe0d940e886d10cfa0a7c1ec892f2c2e58d4acb823b14850f66322863f0c7636443f684f90d010f3e35282210c8a18fc1e7859713fe005400b80470df60674b3f86790ebe0d940e886d11dee0a7c3848b5a879f1ab43668219089e02ac27b850d0cfa1b7c34043c591fe1bfa1dcc66309aa24821bac759026612021b6c69509210b6616c8f2886ab1914321863f0b922484492884911d60d52106c6450c7e08342ae8dc482331914321811886b71b9435083d90c2d0d5645084a0867f23ac0f08930867313cc26788f91e610c4e178800285c71ab436685090dfd0b669b88a0a8593003c1e1802a8577428c84e850520b9099e8e1850b239d085e10b842483ef00ec9ac936a834f059c12f81a7099a03120d3d3cd0136069c1a88408834f08d412f8389034e289c25f40c584be026c3448089012a04ac06241c98cfe07242ea408781360074049808703ed094615d8251000e333c1a08c0484a30aec164825101362c1c4c98ccd0b8e1dd4668425199a6047ca4786f908ca099c153809b05962c1c0038ccf01fe02744c98ccd0b8e33441fe8251263a3dac07680b085af0b147b542cb99020f1c58342c9857611940038298820f208408342bb85920aec49d8ca08593026c58382c9003e171c9bd8d0c859333e404d87a716720a5604e8294857735cc00f8d1085171a6ca4d828a819f033c15d868f0ed61bc2163c11f267e1bd211fc2ab047d08c6179824905ed04f6118813c81ef08c407b40eb846203aa0d8c23103610816118820480c708c403142c584621cb2161c23106a902ce11880b2846708c411942b9846238e215bc2312661071611881c4856b08c49a8406184620182151c09d286d09eeaae855d210d003611881f102be07f4006425185ee0e0405c83930c620c4c7d1875c848b183c1288f09275a28b211fd65b0835086e17481bc82d302c4090c4330c11044e151825c81570ad41228cbb047e086c63f8169023e044c0558b0302420fd464e868b0f1a0cd2122c2c302d108fe0b4811307fa02ac207811302d20fec17f421b857205a608f8113015609ec3c4821b056e09ec10d8e7b0f3205a4463421b82d22c0c63f827b023e044c055823f043632e409080b1021a252456d824b193a091414b83c7105e23744618acf19662b7465b85c319621dcc98e80ed197909ee0b4811301560b1413d821a858b32ec0b48b03056e1472161c3fd02250ae61f18112856f103c05542b582260fec0b44121856a044c1fa811301561a2c2af833f05560adc4c98120856f327405583bd01624b4421c8309197a1db43bf868e856b10c408980ab043608fc2f180b1193a10e465e877504f7264c17f423f843605a4089823f081609ec090c23104c202ac07f8113077a157c154809d02421cb4463427b8436044c4c980aa847f02ac10d8113132605a417f421b8d16508c08980ab02d2554c31e811f160611ec65b8cbd0162171c65d88cf107e08bc4d3933f079e323a0b4c11302d20bdc04f811283ef08c412f84c482d3044c04f8113015605a417a82a70e8e06ec0b480ab022659acae6809b14e60dd415a41ad84d61d6a0b4c09b0d16026c08980ab075653246e194d5145e207441c863d087e32ec65c847b196e31fc65e8c8f01621e3c31f81691e121cdc485414f869a100a076c60f01d9044e0898c01000e02ac65c8341003e3272089c11f0772536415b40ab8226053c05581ad043632da0d6c14f000e1382055c64f035a053c39986ef015506b6089814f069a0bfa0a7c36d03ee044c4a4809b0a32211417f4113993a31bc19c8a73000e1fea07cc7470401028607c80a1057a003c04d83f71ec603e415e80a1001e0e340d6809b0cc2405c089954d028104ae118853482270af422f40f9857a028416180f8818b097c21640a18592031417080a0818b03141649085058e0282062c2c905be02861c6908080fb15e45be40099e5a4d74a2a4001a2f2002403e82d92262044c8bd9173000242fc11f94ef2c6d00068b980a122e200048b6812b0acd0286089917b0e72002403e906922621b64275846880fb00048b684b722e6044c8bd800122da011c0049131025645bc03e8f25057a0b148a180670d4a27fc05082b9093245dcb3485910a0219448ba85a31b4d01f6089917b0e720024898869b000245b44a8895b00fa45449b4814f0a0242fc6ba917680fb00048b68047001244c416b8009226204ac089917b18263ebc85f4009a2f245cc13d807d22860b2c089917b0e761a4c000916d00a618844a68951266a4cac4ad800912da45448b8811f0d1a03141e884b706ce) (ReplayFast.packedGroup 6 0x8c0e2811f1fe63b1c64b8a7f038201ac5878269010a338c4148055040217042dd8ccf19ae02ac01280cb000652240f340038312000c4c58095031a0f42012d38b0006009202ac0232a9a0154001808e810b27a4011406b804607140dc8962800b026c0078123000e01ac67180c900464f7c2189423108a001c04d8b0f0496325c0e0845704da1d84a3e80e90bde00140bd83e1190d01ae003809b161e008c0e28f808047008c04d800f0246008c04d800f000e0ac408f8fa30e52008c04d867080473d8c3a38f631c4e03546af80231ec6389c042811f014a0f0403586df081e4d0c221406b81a601aa052cf630046389c20780a5088501ae7b1806b10821ffc40080231c4e05040529549268600cc680406bad2a3d8a011cf631c4e047c20781570046003c015800f071a21b4af640239ec61d1c7b18e2701aa3d8c03593cd004501ae4b98d5f0156389c035838d03061a8c11c406b9ec6389c207811f0e9620740ab814d0de621b45ff8a591816304460782590c16195449c895f05422ff43d0806b079a0a042e086a1037e044a011cf63023e055c0a6800316d6357ca8082d1202e0a0c01141c785aa0b7c89741c5857a06de6e1800f07f200aa0c3c16903a62684347830d29d106160c282c90786146c003818707ca11cc4ed8fad2d2a21042e381b683634d9425a86bb077506464208007003a0fb43a341878786146c2a58185800e00740c281870d060f0c2654187800e00741ed4185878621fa002d51d0009050e203813d813e12cc0e7413b8df2523a09cc0a50565042e0ae897281fb03f446c40eb833a25f206cc21903bd02de2e6929a810f001c00e875680fb0c64085876a80831dd40a181390eda113c09d807d04be059c043839901b2010405b84dd088d01060b3825f089e53f41db82150a22505c119813d0082019403383be81b3113c0b3808704be04e403e87ed076e505c020812a810f04e43c0807d0e56021c03e839d06ee278c0b38139089e021c03e93db01d61d24a7e8215091e03620c0c13103ed03ae09c807d04be52343ba878103f203ac15b85b68273113c09c815f82ce07220a1d48d2c5904ee0bc8087810e04e6a4687752c59021e04387ef0fda071a043c781010d0016002888a8233001411440fd800a214a070c0050ff9033e0028946817700144484087810e1dd435c40918eda1dfc0c04087889e071c0b380bb0fe2097c04885b1010d02ee1fd80bb008256ba05dc07d1e72097c05b80110fc61fa400e8faf01c202ec9e586a70eda033cabb40f7813e097c10b40f38272061206fc1c505ed036e2a583d2810f021c0d840d986623d8a05bc1af030e010410240858676042a03ec765016e03f403e808501b2057c22793db016e03fca46800706020e8c11b89f90c5e170c14c40b985e60e3417a40b784c2118a042d48d0d0e02649d3820f0c4e27944ee89e715ce277a03ec2610e8901b610d8b6a80671b9434f8618803700cc00d806d009201f451d83ff0bfd01f6003809b161e14a41a0801f160101b6019801b0b8629f40038ce306820cdc653801f18e5012653e809b161900ce1fd857507fa0c9a00dc6e90b86302a00bd11d0e76447a006c69f1076001c00e87690a41002e37284f52b490016005800d0d6a1b841c68005033e1ada002c00b000a161c01e86430c7e248c1b6400d801600142c383050dc10016002862d0dfe002c00b86a5009a12dc37d967f2c8619e2005c221078a001400b80330ebe088402485950ade002c036800d046601f40c485a71f820824706400d802e01242ca806d0ebe15bc00d801d027600a41c7800d275603dc0348142801b006c00e804900da57c4706865f001a2004a69407d802e16543af856f000a191405a80bb016e02e41c18233056e169caf88f7f201a3d9c7fe84ef10a101b613582651c19002e00b85950ebe15bc00d800b00fa08b4042400b802e16543af856f0036007409d8eff0092001405a81f50052083403685830016403203ec0170b2a1d7c2b7801b009201f405b81f101bd01f600b85950ebe15bc002863f00c20adc2d395f1201a160c666401b8276012404d8e0d003607c40fe80db0f260644030403384421b8401983970d6900ce01980f30cf21b8c03e40f38066005c04d80f2806700cc72c8579072e38cc14e88e5122e0dd41c18e3e80671a54321863f0066046424888eb124a17240d082cf072e0e3c77941198af219e2002c005093612ec37081d10232190c31f86950d62282c47a8849124a2534110838f0d6e1ebc55e94030b961b2415e8195054504660e886450c8618fc2c382d902323c641c68fb1033e17241dc8354823307442c382d90d3a0a741aa88e5032a067c4248fb1023216d47a841d1800a1bfa099c09d0ce9002eaf8809b2971001600b804d000a0b3433c4005800a04cc2ba857b03a2002a099c133123222a450586e083a300141e24133800a59dc1ba8133044216741c18f788267002c1c188ff1ef1002e00b86dd1d7d001632286410c8615e409985550aa6001400541338c8a190c48c891b115223ac24f84a10cc62282005c00b0cce1084250407b8ab232da01cc72f100201ea00bc6ad002e00e4340850b015500e601c8221002e190432183830d8a074433c8133053e155448f889d03c107460e8823b0dc10a7e2bc801683c30e5c1d286b483a3)))) (q (q (ReplayFast.packedGroup 6 0xc1fd85c700f101ce0398a6c80f34ea4587401b852a022400f810d0632006a024c7811425006e3c0801b04a1007e00f804900f20204001811f15b60a5c28f813b000e1c5404e808907120a547d180a10b8e329c0378334814302c46748ced19563394199931101d9022604e81231f46047c001948f0c620bda024c09d003e01e404d812301920204588878f023e523c17c800315b60aa414b80ff0a3e04341de854b00920b144c9871a80932c0458980b1063a115433b88dd11be23644618885119a2b3c1d694dd1612088c57f81eb08ee18543018049160e07a458540798ef6000c03c8295023e2b6c15480ff02760ef418c82510112027404d8b1301561e445868607000e2c3c29d82d70c764bea044c09b10e101e63bd809d000601e41fe839705ed01e618c82510006047c09d809d1f46264c03c80b10296001c31d91910b8604a2040c003023e147c04480811912252404d80a11326143a050c11f0006147c0408c890eea047c001851f1916028405880811912252463e808908ce001c643948f05f22b6c155813b077a02a463d84512622234a054c3090905028604e811f0006147c04d8afd15b60aa407f83bd05ae16f46414089813a047c001851f010232243ba83bd023e000c28f8adb291e0aac0408c89010a252463e809b15fa322c24182f706120e5c1c98c7b086a191a042c3fd0005020608f80030a3e026c57e85c713263212039cc7d068a321a008c8210dee0b92006d5e10b2e1674008821901020e340068003057a02c406c80ab015212dc2808084802302742b395e10b2e1644039800d008e026400880e30e8e0afc2f39581198a338c65c8ae719b90206af0877b2bc216740404085a58a4b0c8ec92bb256e304c87f4081896e03a4078800100e6578404e80a103a616442cb821901020fa4b3996690109020604e8073001a011c04c8201019a58e404483a702a6103404040f1800201cc00695e1008e027405080e903a6165c07880f881030b74040927c81e30274ac09669278903a60008073001a578404e80a1013e03c40e940cd84020334a8d85aa814301cc00695e1013a02840e680e9013e03c63a380f907d20212074c07301420734af08597013a079c1009669001d02860008161013a01cc006809f0e8e0afc5c281e1033e49e2039c4b700e6047c29540738132578407481d1008e07d411e82370112027c0f884b72ade03c405085cf00e604e433d83af021103c600682bf0e8e578404e84b701d2027c0788099008e12540f9956f18ca316c0fc81b9022d07e62dd8c5e81e355bc3938405022d03a602380992bc212dc07480f1001a1c9c24a81f3057e17f2078c0e92bc2165c52e40e98132011caf084b7092a07ccab7809d001a03c40dc80e904ed03c600687470132011caf084b7092a07ccab780f083e735dc3ca85610ae507c62ce95e083cf00343a341e5843217a2006c1e5001a57842c884b703ca02540a685ab0e16000a0f2c09d012a12dc0a78201014a038c05880a9865a02a20f0c5ed1b75074e0e692bd23aa4ad40e9803b094d077e7c48b0e83a74af48ea82db24f1074613e858e839b49e43d792bc8393067caf541c788020f9a054c8ff0151071626988ff01a5002630085fb001106de06580b08097110c23f847a8017012c00541a383e607fc0304197a76209940e693b3042100e630e8038831b068c63b41838a0a0d7a0a7c61720e61492095c2030255047683881e3216904563738d2502ba1c32089c03b1c2903a64209352814b010438740958d3e15c40c8859a811f220c0014085810a13441d0811d0a7215b2042c325032e2d742998a4880db1cf430d406b9b86003a01bc6950aa1009634d80368047458c01180250e7e45a2012c02522d6015e27e80aa804b015c8a78055217a0094ab590670376071c8978d4509ce13ec8b091670dca17da02bc057225e015485e848900d645ac0129067038e35145be84e709f645848b386e505fa1972035c057225e00fc27e81e480af015485e80ab009613f4273916b22c21a8c005405589fe02aa012c0250047008c8ae402580060af404e8025225e35148b184ff09ce0152012c097057a45a434a86a300da0ba48a086b322c61cfc10f86cb217a2534005956b266a45843a8914e8047458c8b480230156419c25b809d22be00948b585430a0a01568b08675217900960119067013a12dc8b191690e7e047c1ad915f22c6458429285130886593c66240238156008c8b591630a0214148b38d752179008e8b480ab0d42458c08a80750e7e008c85e812309da29fc36091608047458c055805722c213a46ba91668007008c0db8055010a302c012873300d63b1c7f98023023e16ec2e385c1180e2b8c0018c04810b0094399806b1fe63b1c02a8023023e0d0c53e85bb0b8e170453c8a3b0afe000e0c4828f02de000c78d406b81360094011801f2a4e0154035893f181d01ae04d80252a4e015419b8c730b8e31da02ac1b900450096011802504e200143308c0c804b008c02a83f9004901560028c0b004630341a695e8804b0014011814f181900160118005087e008c0e2802519d24f7c02a94790825015601183f7004a008c0e293df03dd0016011800501623b0c0118005016201540e28ce907ee2c3ca2f88452849015600280b10822008a002c005004b286c0114005800a) (q (ReplayFast.packedGroup 6 0x23639e80048053219c6e1883f07f20c52004c0ef0006001c1fa83fd07f603a404680dd000603bc004804101f60fec2078141005103ee3508d2528cd0376b3580ee8013000c1fa808d01f60e3407786a100063cfc00482f30116025c6928007003a062c0588007003a003409081a50a9d002600183e301de000c07e964f05d6023407d81c51e7e1b7c00380e30d4200740558d2512e603fc00480dd097a3cb49a1814081bb0f0c0f280dd06e20b72004c49706ae162c00484bc81bb079488d843101b903fe07d808d0d421c4407780fd02ae2ed207ec08d01f603bc350939681f70574077c095002a034a076c2010952053a073c42f04ae094a072c09f02ce1c2206ec1b70c2101ae41f806b2742022c11784b90f6e560c06e40d38396000a05ac73f0d9d024e002895d0e09023e42a83a52b8e4602046c01501a5020e39d8004809f05c405540218c92191a00ac09d000e03fc25f4005811e338c010800307c6508c049803919d22c3c00293672846000c30281930dea09bc07d82330249001601c8ce9011e338c010800307c6508c6548093161e0f5404680050dd602d400a804f0522039437a80830e2633140768cd72a5a337426f8cb9048e130c24b80e7250503b6001802107c6023c6719423007233a404985bf161d039601c8ce9011e338c010800307c6508c0498b0f0c0a4d9a05ac03919d2023c671802100060f8ca118093161e1bac42d93668127000c1f1811f01361c1c37a81030fa20a9c04984ad0fc1023666781df007300840478ce300060fc41e54021807200840478ce300060ff41fd8ce9161e171449e8cce8073023c6718039011a3a2201ccc87000600841fd8b0f02f60ff467480b5195202341e18459011e338c05885c5199e16fc66b84d7007229fa05ac08d011e2bbc671408d80420744587808f19c602343158ccf00060ff47c4408d804207445878ceb0786321c22c808f19c6000c05880b51952195c04688250cee29fc46c801b18ea0ff4674878f0b8a0cd4667831f0c3a02ec3dd8cdc816b0334010408d8162321c01081d1161e05ec1e18459011e338c0018ca907fa33a42e285bf199e00e466b4021990e023c6719423195202d45878021079204f46744021811e338ca1180b502d61bd453f8b0f011a02c40108ccf01ca12740a480b1011e338ca118ca919d6195c30a867711be22140f381ec81cb02d45878351000500860478ce3284632a4001811f0dd606b42968013004233ac213867705f20c1c46c841f192d02d6643817b011e338ca118ca9078e02340588459016a29fc072803919ae16fc0a14039849e24f401c817d19d633746628677038603bc07e40e5811e338ca118ca9190e0f1c0ca808d0162333c0a58023009e38340bb8135199e06542e285f9158a33a205ac08f19c60234001826f013a048c09380b501ca0bda046c08f19c6508c6548c870006069c1328b0f078e023404e95692b0202ac07682f70726284c1cb8197033102360478ce328461bd46548c87034e2c3c1e38255008233ac4128265023e023467481eb199e18ac0b98511192e07a4236833511b20a5c46685e506ba0be40ad868d29621bb42f58cdc83d7023c67181a70b8a2c3a046c08f19c6069c0468add0bf1050e3bd8ce8827b04f4001408f828633a42e08ccf0c9e023c0f741438006050c58785c3199e193c3bd81ee83d311948458c97008210d467541e7836e32e2078c0e300fd032e12680cb01e1006633d801883c31c6c1c28326825b05cc00183fd02ce04b419341d383a6027c00141d3836a07461fd800281ef030400140d5800e038c3a381bb071a506c0e883970e9620d4003874702ae53646af89db01ee03520e8c71f055e0104348874683970224413413b8a7a04ea09cc13905ed01e60b58078837f027c25f402589f200920b6ce3b02d7006c1d14027804e05b2002c2bd0009058e00e809b0df905863b7827882b70da4339415385f616b209dc0cb044904e6b358440822f026436a4115836e2a02084c60b2aa1041e25b802a81ff1a84387809d02461e0498440f98082061438740f18dee041a073cb7d01bf161c01140c193b60d4406a40bf8e1e0e5c02086f5009e047c06f84271f52058c00185e5054e519c16380c1015602fc26480d30eea1fb407340df8dce1dfc38640c18dea000c08f804f0132056c1fd8353084e0f44154816b0182037a076c007014903a64ed80d59c761bd408f85c72c9e342a040c0810de9013e1c78003009e010c17b40cd87ea000a054c6e50c31002e351800a814332a40038a70803f33a42ab8cab003e5122014c08901aa033405480290036000c04483bd023e02841fa8cab06660d6417681cb071a1d2c4d087ff262655e41b386e701a60904350878b05e5033605480291622339404483c3023e158cb508cab19da03342ad80aa819b0f0c001811f2d4233b42b18cab01da02c43be937d00362a0412d835905da4c4c1a7836707c60e34644817b048202ac179860b052e568c32a40a98052022421880a199ca000c1e1811f07ea1d2c65588010ffe20d43988ced064e1c6c2f785f504f6337a014c00301120f0c1de811f07ea0f8c3a58801106a0c9c38d816d037e125c24a83b5084e045414b82a9041600a418383172072171c642838b194d022600183f50103006c001808107fa155a040c01b0bb6) (ReplayFast.packedGroup 6 0x220c32580d501560084a6c8321263e087405881730182084ca3a4021800e1a8400482f71426042c04388830c960bd4a6c854b054e03a200cc019008200640258021012a00cc00380272a260184031815f0c661c6a031d67d1f1d018603180279abe002401080268033008400480611abe0064013d455004e12d200cc69f0042018403184b7029a544c3198033001226ac00380e30e221b9400c8003012a002404f809700ca0372031c14d0042001c00e800900561abc17b84bf05ea1c4402980fb1e5a00640c74061ac8a012e01080090e462c8ca2a802780d21092010c15d001212344b98785004205cc34f84a9004200cc04a84af02de001c07184b100121234003801d02ea26ac00e8187028243f40e6811505fd00862548009012a00cc00380611d5a00840da8189096e03140254021895201847568095000e008425b8027009718dc07880aa804f1a7c010800f000e349401084b70aea025400482bd012e009c06a8f8f01f2012c12e4027800e007401984a900c23ab40a3814d06e500864b986af0ad2018c25f8021004e125c2fd40218066002404a84a9135612bc357811700d600840b6406b835205040e34063806612a403080950c6e001c07180ee80c312c425780090066001c00e952d0aba018435785690e221b942b58235046e054c212406192e6025400e8009096e167c34f8f1f0c4a349430683570a4e075c02283988067000cb4b80a9012e001c00e8009006602fc076806100c601ac15640638012035417840618152025c00380610256038a030c973017e018c00480ed09461234054809f0a960182031c007003a002442185210d460bc2030c00901da123401980a9012e027c25b8095000e00743fb81fb00c208ac11780c9018e0dcc40885a529b209cc0d180630b3d032600480bf00d73494351806a80c30254054809f001203b42468033096e1fdc0fd809700d2001c00e8e73098e018401386130191009e0a6802681db357c01980a9013e01a425a8b232686536406440dd8a960d22064c973000e00741ed80e8817f357c01980a9012e12dc0348009029a02fc25a93432d5220140828064817f02a40a68d5f12e6025c05f80270192184c14d40c98952357c25b8069001220141be81b0817f002405482e9027225cc3c240a9800e007400484bf0d5e02a405f84af096203240a682f701aa284c029810b0ad2009c1bc82ad0bf60ad2064c009084902fe3578009084a02a400494552d524d0c11e8f2d029a223417b40a78e1e025435080090c2e02fc07682010ba2053c99c84b7014e1dcc1b540bf812a1a8400482010932284c0a7804705ee041a059c015003a1a8400481cf008e12dc0a68e7b1d42042c2c8815d010e34946af94d902c203da050d0e701e5023e3e5840c80d70bc40014039826a4b6400a811f011e055c01c8003028601ac17490ab026a4b6400480bf023e023c0ab8003028604d496c8009250a028437a82a7037e141a050c08f0006050c03582e9026a4b6400492851b8611340598a3a811f000c0a1806b05d204d496c8009250a0054050808f072e0e4c06e8a2f1475023e09a92d9011e00540028003028601ac17490ab001202fe087833d220e06ec06440a1826a4b6404780150006050c03582e92156002494286f5054e06ec0a8408f8006050c03582e92156023c09a92d900124a1408f8733000e53643a5814d01aa20d4883810f014211cc23c846710ee4ab2059c39101b901ae035815b0292000c09a92d900120bdc03a808f01624a1496b8143023e027404f80950f5e339405994d90a960a9c4ed40b395021c8409d80aa80d7056c001813525b2002417b814304fe0af408f815702ce1afc04e869f01661b940358395017d059e3d391e125ae1074964415b826a4b640048143023e056c0b8816702ae0ea403c4167a5b2002494280030a960a9c0b3417182e204d496c80091ce6206a0b8c15b25ae04d496c8009250a47848bf87011132232c00182f7057a05c4232817b026a4b6400486c282f70ea41ef4171811e04d496c809d012a09ca0b3c3a902d9056e09a92d900124f2c001408f826a4b6400492850286047c0ec815b02e2055c0c2819502ce097c8bf817b23c21b1c047818103ee4b4c097876324d105ee003928500060ba406a90ab035e0546883810f08f1023e001813525b200249428171030a059c8bf8195023e055c02081d9057a4784047889b10f605442ba878482e3010409a870f25b1056e31e80028287000c09a92d900120bd404e92210286494c18d811f065604d496c8009250a145c08f94d9029a055c0c694ab09c9050e001813525b20024178829105ea047c37c83110dce193479f88870bb903260649285000a0e5c37a80dd28460fac2088afb1386177c0589479048a10fc63541358de64b5c093c7470105049604e8127023e1aa40ed838d00a612dc09281350dea055c074413580a61aa41c693e303b6049c25b8125023e06f41f2832f0e8e08bc11e800520fa152c3bd8c4d186a21c2092c11f284604f40928134827b0e4c2264135823e5364a118092824f027c9f1412587660f42091c1230a0a140c9534123a1f6140487b401f8aea002400183f507fa0fec193874700f2171400f95170aad048615e80028207442c39d910c81ff099c86440fd833a008a077c14103c90376855819b22fd))) (q (ReplayFast.packedGroup 6 0x2ec0ee8118804b471c011929d0d2602dc79a400da38e009400b8023253a1a4c6ba929b02261614006837d1c964992019d29d0d26471c090804713fe4a6c47f8023011e035405b87a700661f54062856525310356b1b80b3002d02de94e8895109622dc25b928e8067008c8e3858500764a741468e4b11364994019837d0019023e0ec8ecf016d00ce499887b0b0a078c2a685651c96171c94c926509261644297402780324a7c0178026802b427405580332132005485184eb057602cc84d4033839e00cc1cb80de8067428434a80d521461a7c071909f0fda326c84d808f20ba3cc4472933501ba1dc48448393070200cc426908e811f035404790a281c7428434a80dd072e0e4c011909d070200cc0f184fb02aa04bc84740dda0ea0c1485040d5815613f484e40d383b205fa05dc81f0f76180c3ee897b12ea25ac05d87350f61034630793d51272257c41187bd0fb900160178004819306dc032853f002d0316352822680f3015403c40bf832a0312047c08f00c902e611f804c815310c405440958a76042202ac00307f6015400140298052328200cc095003100ae05c80aa803300643c0802a8033006400480bf0cb201b205fc02b0012000c02a801906f602fc2e1807880ab0d4404f8054811f0104015406b8f3201aa003c0070641006e00d808e8127001c04940c7800e034a062c00701cd020600380808183006c0f040bf800e176a039c00700e502e60038114816b001c36b40b3800e159a057c0070bc902a600d8186814f001c163407b800e01ea048c01b0121029600382a4813b001c121409b800e3ce204cc00719f5025e00d8174811b001c22d4087800e141a042c0070de901fe00d87e480fb006c3e2406f800e155a036c0072c7501ae00d94d280d3006c3a04065800e038a031c00714ed01860038a7c80b3001c51d4057800e2a02029c00714dd013600d868e8097001c535403d800e2a3201bc00714e900d60038a7a803b001c53c401b803a001e029800704c200da003c057006a000cb3780350aea006c0258003057a1d940298009000e0e341c487830f021dbc04c810100de04a476791dd16fa4aca01ac04b00060f8c04e935b0eca19ac01a94551e5a12fc02686a5083201f40ea4035813a02e4001401b813a012c00d809b000e015c01a8061015614ec0b184bd095601645b985bb007a2e12030c0350096000c00d85c70b7a0164030853b1ff5018600180530096026c00383fd1a2500f629187b30f6a1ddc3b3803c80b30274b26403580a6026c003801b137a01642e3803480b3021402540578eca1b7433440378036027401b405380060274025838d13261fca01ec2c3020100de9ad94070572050201ac0d10ca500060058033001a000401a803700a6470408891d10f5e1a5401e849111ce212c17080b523a9014e00080370ebe002c00686970076014c02b92770f5e067c16d87010762226444a84651196212c1ee88b707364aac18980191e5a1afc14d858f00f1015e00082890015014e959857d250100de005800d00120b0495940358002002c019800d090a00d400492b3060a477201ac00100660034005803500a6002c000800d090a04c402b803723a1015e34b82db0391014e019800d0016000424291c1060a49da01ad2c1255e475c004857d24f500ce01a90a90032002c852873f0009005600a8032807f02349464027a63a001200dc01b0096002401f80d7071a012a00dc0270d360a140258009007e0274003810d00a6006caa380830492168402c92e080a702741798002804f012c004809d021a0a1405792fd0d2e009c025801b0491012e02b80530342012a02bc09d000605ac2f1839305ed01561cb81ce80a700fc00a907c8097027401f80152a8d00fe0038004804f0434381400ba57a012c00692b100160154880400b807e009c15e804b0016476c0d582d324fd00fe025800d00164ac40008587040d009e00591db00960034958843b113623b401f92bd004e4f446a292c709ce006495c80a501e9012e00591db257a009c0178035258e002405388db2562351427d84e725864ae43728b48806b1bcc01782bf0009002e0178027257a002c01992c7001a01b485340338032029a005d2bd256200cc96380ab09fe139c880800b257100ce95e80572561009e95e8027015600cc0268015258e14044ff92c2806702ac01392bd000e44040c1813f0a064b1c2d987ed2585009e00a92b1257a015c9634017805e009c244801701561c3c3bc87ed00fd005e00b8004805f00643a34027805e441c013911d006a00ccac181570096020c88f404b80a60e4c31c81e4806700d401990f2806b0e340134033a20e009c092905f223a00bc860819d07861ebc0da8b10804f434488e9107005e430401381210066002487987af094e443cab680028067447c093911c805f23fc883402b80321c3a013c149006a00bc092905e80430d8422283988033006401080950281006600c8723073e1d2c41a86df0971008600485470d3e1af434f802700420064003801d0972025475089731abe349402388ff0b2e02cc306837d03ca3dccafe836f03a62322013c0210032049425c4021801200ac25f86a100120bdc509815d032234941ad88830c96014c06a8019000e0074010868508c21c6a010c0070d42002417b8a1302ba042c04381911a4a) (q (ReplayFast.packedGroup 6 0xe3420880b1087e0e44001800500360032002c33d0009000e00184371931003e0008009071a04f2004c001019a00040048471100211bc116844d08220fac38d83270b5e55749dd878306520b740a0801080130004225800f00120fe482340098002112c0078009208d003e01d8001086210fc22480b10016000c1ca871b090e0036006800f0b8e1d3a006c001000a1124058843f161a2bfc3078016801700041fc800986fe0002001c00519320344672400180060154005838d00120004002400b803e003400a83970015007e04280050ef6007c1e58add010e00a403c83450125007e3bd801f0042021c014850f0b8600141a28b00801b00340e740278066009a015c0b9004d009632d80268047188c013402187ca009a00fc31900b9006e1d580268003000406b40198616009a009c2ab004d004600091f0801f00fc01140018002000a005c037005d0006142800100320bda000c019097e006414282f3000201441c38149052e0f8c1fd83fd07ea0174002807900b601cc04082ab055256ac00988c100de257c2e2804d0b2605cc2cc80970f06006c04e80b101560bb4054801107ae324a000c009057a008400c8285005a002c85b909520e21a5c0078d750712000485a811d0049003e007800b805a006434d808320de007c1c48d75001602cc01590b2803f008400c9093025e1a6c83083890016007c681402d80120af4010802d006a00c493a919301d616146ba93028063002401a802d057a00c414388951096226c42e887b1126212434b85490072067420a8977102d00e615e8031050e225c4578019050a46141188319231a22fc1a54035805a020c059804e805b00b4007c38900120fd406c8597001d00b6041802d015500ae15e8071112e256c01080190fae4d2c835909103c600962c28e4a8043000c00c828506ee0bda00cc055007a23fc01e8121000600bc010863d10de0fd401a837f0b52001400c8b7d020600ac2e3807a804300f409080210e86009400c8041008a3512010c00300ea00540428075007a0484001802100ce005400c80430ef61dd49fb8395070600e403e842b000a010415f815902362df201cc005005e00640328177007204dc04385410a6e10ac0db86f702d2440a01ec03d03a200f40908003000a0fd400488bf008e0c0c3554047805e00142bb84b70102016c00785bf07d2328c1a2801c808b445c2a2806c807b015400c8075002a001445f819f005d009e0908bf9004e011401e843f098100fe0ce8014804f00fc636803d087e009a022c03f18d9009e01f8c6d02422fe4336802718e500fe232805c807b00f457d8dc318d600f457d803f004e31cc0028c790096069c05880cb18dd00fe57d801302422fe402f8363016210c4639800500960704416899d18dd00f601e8c79007e004c639403f832a17cc01e877518f100f601f803d18e6098c0908bf9119e009a01ecc6b007e00143de812117f202fc01e8baf004e19b42188095015500f6635803f000a011401e80cb1a0d011621b80d1009500fe090886f17f1009e013864f02422fe431e806901ca011a013c0ab000a31dc2e38055004d00e63cd94bb014100de0d080fc80530b2c014403580ca04b4208402f815600140178b0d037201e2017c02700b2193c19e8afb00f201dc208402781920162010c2f1005e0bd200bd3d51272257c3de843727e90056006801480270064001968d125e00fc3ba87f1093a523403286290bde20dc260801309b2445c02488ff002e0ddcaaa8ae0802f008406d401380ca02ac88b89fd0026005c3bf876d01224d0c271830f0071005e0028065004e005c29f8531006d009e05880a5036e023401a803700b2014c2eb814b11025132007c01f0099003603a800d001e0c8c03a800d003200bc8e780ab09fa471a007c075001a15e42c180270aea1224017801900aa003c15e808b008a473c95392a31a8a57c45118346808b003c15e8075001a1224022806b08523514af891c880d701d400684f1013604cc949404580ea003434c800f057a122402296050c6a0d1c2358a2321e901160218075001a12248e480ff219201fc70680a301a500be353838d008a01d40bc839707020e4c0ed809f01160014044802f0ef611343ba876927ee02b4026805d00da01e4037816500e6009caa6841b10420f1c0438c9f017a323438b87bd011e384424d806b012716e4651408f87e6242407085c30f0e0514287402f805e016a044c7a7000a05e404f8393071a0064017808520f900bea1182e90cb600ba042c54b07ca0172020c6ab000900fe01f861f0fd20102017c02f012502060178080810700bc0414079805e01e2039c02f00e501de017808880df00bc05a406d805e02ba034c02f01310176017808480b700bc037404d805e01b2023c02f087901060dc874d045e00bc61480a6807f0104ad9403b805e031a01cc0690de20132019c2ef05ce030a013c0df001900960968064801b003400c802f007e00e2006c015024a0054013800d006602cc0124033803200cc055850109d635d4949403387a602aa012c01901560cb4091400d824200cc47f92910db211f48e38275253a1a4c7d08047004600ec006828d112600943d487ab059a4a642bd84b7251e1ac403b888f0e6a245c424803b0db209d409885a30a2a1d5402d8555094a0a2c06785d300ba) (ReplayFast.packedGroup 2 0x80cd0006508c00040038002000c0028dc300ae09a403083f70b82018c0b781b30b760072002c0030016001a001c05500120e342018001001e00241c683eb208e000400482910526003c1c6800308de11c4115822d1002200c0028027004a004c011871b064e030420c80190055000e000800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38768 : (runProg 6 (evenMask 217) (s38768,get4 s38768 0) p38768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),(R Z6574 u104 104),(R u1 Z3 1)⟩,⟨Z710,Z4522,(R Z7290 u116 116),Z710⟩,⟨Z1437,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1437,Z1437⟩,⟨Z2357,Z5860,Z2357,Z2357⟩⟩,⟨⟨Z172,Z3451,Z6767,Z172⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4797 u22 22) u86 86),Z7641,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5345 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6062,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3672,(R Z6989 u116 116),(R u79 Z335 79)⟩,⟨(R Z1045 u22 22),(R (R Z4941 u22 22) u86 86),(R Z7840 u116 116),(R Z1045 u22 22)⟩,⟨Z1938,Z5462,Z1938,Z1938⟩,⟨(R Z2778 u22 22),Z6200,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R Z7134 u116 116),(R u15 Z531 15)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z5052,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2145,Z5747,Z2145,Z2145⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6416,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3266 63),Z6616,(R u65 Z28 65)⟩,⟨(R u15 Z730 15),Z4646,(R Z7355 u104 104),(R u15 Z730 15)⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨Z2378,Z5931,Z2378,Z2378⟩⟩,⟨⟨Z188,Z3500,(R Z6826 u116 116),Z188⟩,⟨Z939,(R Z4870 u102 102),(R Z7675 u116 116),Z939⟩,⟨(R Z1787 u36 36),(R (R Z5366 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2573 113),Z6095,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3725,(R Z7024 u116 116),(R Z401 u104 104)⟩,⟨Z1141,Z4980,Z1141,Z1141⟩,⟨Z2019,Z5587,Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6228,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4039,(R Z7181 u104 104),(R u44 Z585 44)⟩,⟨Z1349,(R (R Z5084 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2189,(R Z5800 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z6465 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3298 127),Z6660,(R u65 Z62 65)⟩,⟨(R u79 Z753 79),(R Z4742 u102 102),Z7393,(R u79 Z753 79)⟩,⟨Z1530,(R Z5282 u102 102),Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5980,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3574,(R Z6894 u104 104),(R u65 Z237 65)⟩,⟨Z972,Z4892,Z7721,Z972⟩,⟨Z1871,(R (R Z5392 u22 22) u86 86),Z1871,Z1871⟩,⟨(R Z2645 u116 116),Z6132,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3763,Z7056,(R u65 Z449 65)⟩,⟨(R u24 Z1200 24),Z5009,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2050,Z5637,Z2050,Z2050⟩,⟨Z2880,(R Z6266 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4190 u22 22) u86 86),Z7227,(R u15 Z621 15)⟩,⟨Z1393,(R Z5158 u102 102),Z1393,Z1393⟩,⟨(R u44 Z2254 44),Z5817,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3140 63),Z6499,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z113,Z3370,(R Z6728 u116 116),Z113⟩,⟨(R u79 Z786 79),Z4776,(R Z7486 u116 116),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5308,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6018 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3619,Z6930,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z988 24),Z4920,(R (R Z7779 u104 104) u116 116),(R u24 Z988 24)⟩,⟨(R Z1920 u102 102),(R (R Z5411 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2727 113),Z6163,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z492,Z3828,Z7110,Z492⟩,⟨(R u90 Z1262 90),Z5035,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2113,(R Z5721 u102 102),Z2113,Z2113⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6310,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z689,(R (R Z4290 u22 22) u86 86),(R Z7250 u104 104),Z689⟩,⟨(R u90 Z1421 90),Z5174,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2338,Z5839,Z2338,Z2338⟩,⟨(R u122 Z3208 122),Z6546,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),Z6580,(R u1 Z8 1)⟩,⟨Z714,Z4546,Z7320,Z714⟩,⟨Z1445,(R (R Z5203 u22 22) u86 86),Z1445,Z1445⟩,⟨Z2361,Z5865,Z2361,Z2361⟩⟩,⟨⟨(R u100 Z176 100),Z3460,Z6781,(R u100 Z176 100)⟩,⟨(R (R Z886 u22 22) u26 26),Z4805,Z7648,(R (R Z886 u22 22) u26 26)⟩,⟨Z1712,(R (R Z5350 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6068,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,Z6997,(R u79 Z344 79)⟩,⟨Z1064,(R (R Z4946 u22 22) u86 86),Z1064,Z1064⟩,⟨Z1942,(R Z5478 u102 102),Z1942,Z1942⟩,⟨(R Z2800 u102 102),(R Z6206 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z545 79),Z3884,(R Z7154 u104 104),(R u79 Z545 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5057 u22 22) u86 86),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2154,Z5752,Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6428,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3270 63),Z6623,(R u65 Z34 65)⟩,⟨(R u15 Z741 15),Z4662,Z7360,(R u15 Z741 15)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨Z2386,Z5955,Z2386,Z2386⟩⟩,⟨⟨(R u1 Z200 1),Z3524,Z6837,(R u1 Z200 1)⟩,⟨Z949,Z4877,(R Z7685 u116 116),Z949⟩,⟨(R u100 Z1796 100),(R (R Z5370 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2577 113),Z6106,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3735,(R Z7034 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z4988,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2027 u104 104),Z5596,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6244,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z602,Z4078,Z7186,Z602⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨Z2235,(R Z5804 u102 102),Z2235,Z2235⟩,⟨(R u44 Z3079 44),Z6470,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,Z6666,(R u65 Z66 65)⟩,⟨Z758,Z4748,Z7424,Z758⟩,⟨(R u90 Z1538 90),Z5290,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5992,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z247,Z3582,Z6905,Z247⟩,⟨(R u24 Z976 24),Z4898,(R Z7734 u104 104),(R u24 Z976 24)⟩,⟨Z1885,(R (R Z5397 u22 22) u86 86),Z1885,Z1885⟩,⟨Z2669,Z6140,Z2669,Z2669⟩⟩,⟨⟨Z459,Z3773,(R Z7061 u104 104),Z459⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5022 u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2083,Z5651,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),Z6272,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z646 79),Z4210,Z7232,(R u79 Z646 79)⟩,⟨Z1401,(R Z5162 u102 102),Z1401,Z1401⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5823,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z6519,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z6737,(R u65 Z118 65)⟩,⟨(R u79 Z790 79),Z4782,(R Z7590 u104 104),(R u79 Z790 79)⟩,⟨(R u24 Z1623 24),(R (R Z5314 u22 22) u86 86),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2514 49),Z6024,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z300,Z3635,Z6944,Z300⟩,⟨Z999,Z4925,(R (R Z7800 u104 104) u116 116),Z999⟩,⟨Z1926,(R (R Z5415 u22 22) u86 86),Z1926,Z1926⟩,⟨(R u113 Z2738 113),Z6174,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z498,Z3854,(R Z7115 u116 116),Z498⟩,⟨(R u90 Z1268 90),Z5039,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2125,Z5728,Z2125,Z2125⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6318,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z694,(R (R Z4300 u22 22) u86 86),Z7255,Z694⟩,⟨Z1425,Z5180,Z1425,Z1425⟩,⟨Z2344,Z5843,Z2344,Z2344⟩,⟨(R u122 Z3215 122),Z6555,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),(R Z6590 u116 116),(R u65 Z19 65)⟩,⟨Z718,(R Z4597 u102 102),Z7333,Z718⟩,⟨Z1454,(R (R Z5207 u22 22) u86 86),Z1454,Z1454⟩,⟨Z2365,Z5882,Z2365,Z2365⟩⟩,⟨⟨(R u100 Z180 100),Z3467,Z6810,(R u100 Z180 100)⟩,⟨(R u90 Z904 90),Z4811,(R Z7660 u104 104),(R u90 Z904 90)⟩,⟨(R Z1736 u36 36),(R (R Z5356 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2541,(R Z6076 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z366,Z3690,(R Z7009 u104 104),Z366⟩,⟨(R Z1071 u86 86),(R (R Z4950 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),Z6212,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3986 u22 22) u86 86),Z7168,(R u79 Z556 79)⟩,⟨(R u90 Z1331 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u122 Z2170 122),(R Z5792 u102 102),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3031 63),Z6442,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3274 63),(R Z6639 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4694,Z7375,(R u79 Z745 79)⟩,⟨Z1500,Z5262,Z1500,Z1500⟩,⟨(R Z2395 u102 102),Z5962,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3551,(R Z6867 u104 104),(R u1 Z213 1)⟩,⟨Z960,Z4881,(R Z7694 u116 116),Z960⟩,⟨(R u100 Z1800 100),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3746,Z7042,(R u1 Z415 1)⟩,⟨Z1181,Z4997,Z1181,Z1181⟩,⟨Z2033,Z5604,Z2033,Z2033⟩,⟨Z2855,Z6248,Z2855,Z2855⟩⟩,⟨⟨(R Z613 u108 108),Z4107,(R Z7195 u104 104),(R Z613 u108 108)⟩,⟨Z1375,Z5116,Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R Z5808 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3093 u58 58),(R Z6483 u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R Z6692 u116 116),(R u65 Z70 65)⟩,⟨(R u15 Z762 15),Z4757,Z7445,(R u15 Z762 15)⟩,⟨(R Z1550 u86 86),Z5295,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2465 44),Z6000,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R Z270 u22 22),Z3595,(R Z6910 u104 104),(R Z270 u22 22)⟩,⟨Z980,(R (R Z4905 u22 22) u86 86),Z7746,Z980⟩,⟨Z1894,(R (R Z5401 u22 22) u86 86),Z1894,Z1894⟩,⟨(R Z2673 u36 36),Z6148,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z482 u26 26),Z3795,Z7071,(R Z482 u26 26)⟩,⟨Z1247,(R Z5026 u102 102),Z1247,Z1247⟩,⟨Z2096,Z5692,Z2096,Z2096⟩,⟨(R u49 Z2926 49),(R Z6283 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4254 u22 22) u86 86),Z7238,(R u79 Z657 79)⟩,⟨Z1411,Z5166,Z1411,Z1411⟩,⟨Z2305,Z5827,Z2305,Z2305⟩,⟨(R u127 Z3165 127),Z6534,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,Z6746,(R u65 Z129 65)⟩,⟨(R u79 Z794 79),(R (R Z4788 u22 22) u86 86),(R Z7620 u116 116),(R u79 Z794 79)⟩,⟨(R Z1654 u88 88),(R (R Z5320 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2525 113),Z6034,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3642,Z6974,(R u15 Z314 15)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4930,Z7813,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1930,Z5436,Z1930,Z1930⟩,⟨Z2750,Z6186,Z2750,Z2750⟩⟩,⟨⟨(R u90 Z502 90),Z3866,Z7120,(R u90 Z502 90)⟩,⟨(R u90 Z1315 90),Z5043,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2134,Z5735,Z2134,Z2134⟩,⟨(R u122 Z3002 122),Z6336,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z702,(R (R Z4306 u22 22) u86 86),(R Z7274 u104 104),Z702⟩,⟨Z1429,Z5185,Z1429,Z1429⟩,⟨Z2349,Z5850,Z2349,Z2349⟩,⟨(R u122 Z3222 122),(R Z6559 u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3261 127),(R Z6603 u104 104),(R u65 Z24 65)⟩,⟨Z722,Z4622,(R Z7340 u116 116),Z722⟩,⟨Z1465,Z5216,Z1465,Z1465⟩,⟨Z2370,Z5907,Z2370,Z2370⟩⟩,⟨⟨Z184,Z3493,Z6819,Z184⟩,⟨Z922,Z4855,(R Z7667 u104 104),Z922⟩,⟨(R Z1763 u102 102),(R (R Z5361 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),Z6088,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z375,Z3699,(R Z7016 u104 104),Z375⟩,⟨Z1129,Z4960,Z1129,Z1129⟩,⟨Z2002,Z5499,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6223 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u44 Z578 44),Z4030,Z7176,(R u44 Z578 44)⟩,⟨(R u90 Z1335 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2180,(R Z5796 u102 102),Z2180,Z2180⟩,⟨(R u127 Z3050 127),Z6455,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3294 127),(R (R Z6644 u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),Z4733,(R Z7381 u104 104),(R u79 Z749 79)⟩,⟨Z1516,(R Z5277 u102 102),Z1516,Z1516⟩,⟨(R Z2399 u102 102),Z5968,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3559,Z6884,(R u65 Z226 65)⟩,⟨Z967,Z4888,(R Z7709 u116 116),Z967⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R Z5387 u22 22) u86 86) u102 102),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2633 113),Z6126,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7047,(R u65 Z440 65)⟩,⟨(R u24 Z1190 24),Z5005,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2040,(R Z5622 u102 102),Z2040,Z2040⟩,⟨Z2871,Z6258,Z2871,Z2871⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4126 u22 22) u86 86),Z7200,(R Z617 u108 108)⟩,⟨Z1388,Z5134,Z1388,Z1388⟩,⟨(R u44 Z2246 44),(R Z5813 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3124,Z6488,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,(R Z6703 u116 116),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),(R (R Z4768 u22 22) u86 86),(R Z7461 u104 104),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5299,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6007,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨Z275,Z3614,Z6915,Z275⟩,⟨Z984,Z4914,(R Z7752 u104 104),Z984⟩,⟨Z1913,(R (R Z5406 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R Z6158 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z486,Z3811,(R Z7104 u116 116),Z486⟩,⟨(R Z1256 u26 26),Z5031,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2108,Z5705,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z6298,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,(R (R Z4270 u22 22) u86 86),Z7244,Z671⟩,⟨(R Z1415 u26 26),Z5170,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2326,Z5832,Z2326,Z2326⟩,⟨(R Z3198 u58 58),Z6540,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3417,Z6754,(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4793 u22 22) u86 86),(R Z7636 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5326 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6042,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3661,(R Z6979 u116 116),(R u15 Z320 15)⟩,⟨Z1023,Z4935,(R (R Z7827 u104 104) u116 116),Z1023⟩,⟨Z1934,Z5457,Z1934,Z1934⟩,⟨Z2774,Z6192,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3875,(R Z7125 u116 116),Z512⟩,⟨(R u90 Z1319 90),Z5047,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2138 44),Z5739,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6411,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z706,Z4354,(R Z7280 u116 116),Z706⟩,⟨(R u90 Z1433 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2353,Z5856,Z2353,Z2353⟩,⟨(R u63 Z3239 63),Z6564,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R Z6575 u104 104),(R u1 Z4 1)⟩,⟨Z711,Z4527,Z7297,Z711⟩,⟨Z1438,(R (R Z5200 u22 22) u86 86),Z1438,Z1438⟩,⟨Z2358,Z5861,Z2358,Z2358⟩⟩,⟨⟨Z173,Z3452,Z6768,Z173⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4798 u22 22) u86 86),Z7644,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5346 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6063,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3680,Z6990,(R u79 Z340 79)⟩,⟨(R Z1046 u22 22),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z7849 u116 116),(R Z1046 u22 22)⟩,⟨Z1939,Z5463,Z1939,Z1939⟩,⟨(R Z2779 u22 22),Z6202,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z539 79),Z3881,Z7135,(R u79 Z539 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5053,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 Z2147 44),Z5748,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6418,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3267 63),(R Z6618 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z731 15),Z4650,Z7356,(R u15 Z731 15)⟩,⟨Z1481,Z5243,Z1481,Z1481⟩,⟨Z2380,(R Z5942 u116 116),Z2380,Z2380⟩⟩,⟨⟨Z194,Z3501,Z6827,Z194⟩,⟨Z940,(R Z4872 u102 102),Z7676,Z940⟩,⟨(R Z1788 u36 36),(R (R Z5367 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2574 113),Z6096,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3726,Z7025,(R (R Z402 u88 88) u104 104)⟩,⟨Z1142,Z4984,Z1142,Z1142⟩,⟨Z2022,(R Z5589 u102 102),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6234,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z586,Z4046,Z7182,Z586⟩,⟨Z1350,(R (R Z5085 u22 22) u86 86),Z1350,Z1350⟩,⟨(R u44 Z2191 44),(R Z5801 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3062 127),(R Z6466 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3299 127),(R Z6662 u116 116),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4743,(R Z7395 u116 116),(R u79 Z754 79)⟩,⟨(R u90 Z1532 90),(R Z5283 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5982,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3575,(R Z6898 u116 116),(R u65 Z238 65)⟩,⟨Z973,Z4893,(R Z7727 u116 116),Z973⟩,⟨Z1873,(R (R Z5393 u22 22) u86 86),Z1873,Z1873⟩,⟨Z2658,Z6134,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z450 65),Z3764,Z7057,(R u65 Z450 65)⟩,⟨(R u24 Z1201 24),Z5010,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2051 u36 36),Z5639,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6267 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4191 u22 22) u86 86),Z7228,(R u15 Z622 15)⟩,⟨Z1394,(R Z5159 u102 102),Z1394,Z1394⟩,⟨(R u44 Z2255 44),Z5818,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3151 127),Z6500,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,Z6729,(R u65 Z115 65)⟩,⟨(R u79 Z787 79),Z4779,Z7568,(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5309,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6020 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3620,Z6936,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z989 24),(R (R Z4921 u22 22) u86 86),(R Z7780 u104 104),(R u24 Z989 24)⟩,⟨(R Z1922 u102 102),(R (R Z5412 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2731 113),Z6164,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3829,(R Z7111 u104 104),(R u90 Z495 90)⟩,⟨(R u90 Z1264 90),Z5036,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2115,(R Z5722 u102 102),Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6312,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z690,(R (R Z4292 u22 22) u86 86),Z7251,Z690⟩,⟨(R u90 Z1422 90),Z5177,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2339,Z5840,Z2339,Z2339⟩,⟨(R u122 Z3209 122),Z6547,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),Z6586,(R u1 Z9 1)⟩,⟨Z715,Z4551,Z7322,Z715⟩,⟨Z1447,(R (R Z5204 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2362,Z5868,Z2362,Z2362⟩⟩,⟨⟨(R u100 Z177 100),Z3462,(R Z6786 u104 104),(R u100 Z177 100)⟩,⟨(R Z887 u22 22),Z4807,(R Z7649 u116 116),(R Z887 u22 22)⟩,⟨(R Z1733 u36 36),(R (R Z5351 u22 22) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2538 113),Z6070,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z6998 u116 116),(R u79 Z346 79)⟩,⟨Z1065,(R (R Z4947 u22 22) u86 86),Z1065,Z1065⟩,⟨Z1943,Z5484,Z1943,Z1943⟩,⟨(R Z2801 u86 86),(R Z6207 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R (R Z7155 u104 104) u116 116),(R u79 Z550 79)⟩,⟨(R u90 Z1328 90),Z5068,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2167,(R Z5789 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3023 63),Z6436,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3271 63),Z6624,Z35⟩,⟨(R u79 Z742 79),Z4678,(R Z7363 u104 104),(R u79 Z742 79)⟩,⟨Z1496,Z5254,Z1496,Z1496⟩,⟨Z2387,Z5956,Z2387,Z2387⟩⟩,⟨⟨(R u1 Z201 1),Z3545,(R Z6841 u104 104),(R u1 Z201 1)⟩,⟨Z950,Z4878,Z7688,Z950⟩,⟨(R u100 Z1797 100),(R (R Z5371 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2594,Z6108,Z2594,Z2594⟩⟩,⟨⟨Z406,Z3739,Z7037,Z406⟩,⟨(R Z1177 u88 88),Z4989,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2028 u104 104),(R Z5599 u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6245,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z605,Z4090,Z7190,Z605⟩,⟨Z1364,Z5091,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R Z5805 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3088 44),Z6472,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,Z6667,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),Z4749,Z7426,(R u15 Z759 15)⟩,⟨(R u90 Z1539 90),Z5292,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5994,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z262,Z3585,Z6906,Z262⟩,⟨(R u24 Z977 24),Z4899,(R Z7741 u104 104),(R u24 Z977 24)⟩,⟨Z1886,(R (R Z5398 u22 22) u86 86),Z1886,Z1886⟩,⟨(R Z2670 u36 36),(R Z6143 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z472,Z3774,(R Z7065 u116 116),Z472⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5023 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2084,Z5656,Z2084,Z2084⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6278,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4218 u102 102),Z7234,(R u79 Z647 79)⟩,⟨Z1402,(R Z5163 u102 102),Z1402,Z1402⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5824,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3162 127),(R Z6522 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z6740,(R u65 Z126 65)⟩,⟨(R u79 Z791 79),(R (R Z4784 u22 22) u86 86),(R Z7594 u116 116),(R u79 Z791 79)⟩,⟨(R u24 Z1624 24),(R (R Z5315 u22 22) u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2515 49),Z6030,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3637,(R Z6968 u116 116),(R u15 Z305 15)⟩,⟨Z1004,Z4926,(R Z7801 u104 104),Z1004⟩,⟨Z1927,(R (R Z5416 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u113 Z2743 113),Z6176,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3860,Z7116,(R u90 Z499 90)⟩,⟨Z1277,Z5040,Z1277,Z1277⟩,⟨Z2130,Z5729,Z2130,Z2130⟩,⟨(R u122 Z2997 122),Z6320,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z695,(R (R Z4302 u22 22) u86 86),(R Z7269 u116 116),Z695⟩,⟨Z1426,Z5181,Z1426,Z1426⟩,⟨Z2345,Z5844,Z2345,Z2345⟩,⟨Z3217,Z6556,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3258 127),(R Z6592 u116 116),(R u65 Z20 65)⟩,⟨Z719,(R Z4605 u102 102),Z7335,Z719⟩,⟨Z1455,Z5210,Z1455,Z1455⟩,⟨Z2366,Z5890,Z2366,Z2366⟩⟩,⟨⟨Z181,Z3488,(R Z6815 u116 116),Z181⟩,⟨(R u90 Z905 90),(R Z4850 u102 102),Z7663,(R u90 Z905 90)⟩,⟨Z1737,(R (R Z5358 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z6078,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3691,Z7012,(R u24 Z369 24)⟩,⟨(R Z1072 u86 86),(R (R Z4951 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,Z5495,Z1978,Z1978⟩,⟨(R (R Z2805 u86 86) u102 102),Z6218,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3988 u22 22) u86 86),(R Z7170 u116 116),(R u79 Z557 79)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5076 u22 22) u86 86),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2171,(R Z5793 u102 102),Z2171,Z2171⟩,⟨(R u63 Z3037 63),Z6444,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3291 127),(R Z6640 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4696,(R Z7377 u104 104),(R u79 Z746 79)⟩,⟨Z1503,Z5264,Z1503,Z1503⟩,⟨(R Z2396 u102 102),Z5963,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z218,Z3553,(R Z6878 u116 116),Z218⟩,⟨Z964,Z4883,Z7695,Z964⟩,⟨Z1808,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3747,Z7043,(R u1 Z426 1)⟩,⟨(R u24 Z1187 24),Z4998,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2034,Z5605,Z2034,Z2034⟩,⟨Z2859,Z6250,Z2859,Z2859⟩⟩,⟨⟨(R Z614 u108 108),Z4110,Z7196,(R Z614 u108 108)⟩,⟨Z1376,(R Z5118 u102 102),Z1376,Z1376⟩,⟨Z2241,(R Z5810 u102 102),Z2241,Z2241⟩,⟨(R u122 Z3101 122),(R Z6484 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z6695,(R u65 Z71 65)⟩,⟨(R u15 Z763 15),Z4760,(R Z7446 u104 104),(R u15 Z763 15)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R u44 Z2471 44),(R Z6003 u104 104),(R u44 Z2471 44),(R u44 Z2471 44)⟩⟩,⟨⟨(R Z271 u22 22),Z3596,Z6911,(R Z271 u22 22)⟩,⟨(R u24 Z981 24),Z4910,(R Z7748 u104 104),(R u24 Z981 24)⟩,⟨Z1896,(R (R Z5402 u22 22) u86 86),Z1896,Z1896⟩,⟨Z2700,Z6154,Z2700,Z2700⟩⟩,⟨⟨(R Z483 u26 26),Z3799,(R Z7075 u104 104),(R Z483 u26 26)⟩,⟨Z1248,(R Z5027 u102 102),Z1248,Z1248⟩,⟨Z2104,Z5694,Z2104,Z2104⟩,⟨(R u49 Z2927 49),(R Z6284 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4256 u22 22) u86 86),Z7240,(R u79 Z658 79)⟩,⟨Z1412,Z5167,Z1412,Z1412⟩,⟨Z2313,Z5829,Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6536,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,Z6748,(R u65 Z130 65)⟩,⟨Z810,(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z7627 u116 116),Z810⟩,⟨Z1655,(R (R Z5323 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2526 113),Z6036,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3644,(R Z6975 u104 104),(R u15 Z315 15)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4931,(R Z7815 u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨Z2753,Z6187,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z504 90),Z3868,(R Z7121 u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1316 90),Z5044,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2135,Z5736,Z2135,Z2135⟩,⟨(R u122 Z3003 122),(R Z6338 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z703,(R (R Z4308 u22 22) u86 86),(R (R Z7275 u104 104) u116 116),Z703⟩,⟨Z1430,Z5188,Z1430,Z1430⟩,⟨Z2350,Z5853,Z2350,Z2350⟩,⟨Z3223,(R Z6560 u116 116),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3263 127),(R Z6604 u104 104),(R u65 Z25 65)⟩,⟨Z723,Z4626,Z7341,Z723⟩,⟨Z1466,Z5218,Z1466,Z1466⟩,⟨Z2371,Z5911,Z2371,Z2371⟩⟩,⟨⟨(R u100 Z185 100),Z3495,Z6821,(R u100 Z185 100)⟩,⟨Z925,Z4856,(R Z7669 u104 104),Z925⟩,⟨Z1765,(R (R Z5362 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6090 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z380,Z3703,(R Z7018 u104 104),Z380⟩,⟨(R u24 Z1130 24),Z4962,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2003,Z5503,Z2003,Z2003⟩,⟨(R u63 Z2821 63),(R Z6224 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z579,Z4034,Z7177,Z579⟩,⟨Z1341,(R (R Z5081 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u122 Z2181 122),(R Z5797 u102 102),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3051 127),Z6456,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3295 127),(R Z6647 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z750 79),(R (R Z4735 u22 22) u86 86),(R Z7385 u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5278 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2400 u102 102),Z5970,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3560,Z6885,(R u65 Z227 65)⟩,⟨Z969,Z4889,(R Z7714 u104 104),Z969⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2634 113),Z6128,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,Z7049,(R u65 Z441 65)⟩,⟨(R u24 Z1191 24),Z5006,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2044,Z5626,Z2044,Z2044⟩,⟨(R u24 Z2872 24),Z6260,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z618,Z4158,Z7221,Z618⟩,⟨Z1389,Z5144,Z1389,Z1389⟩,⟨(R u44 Z2248 44),(R Z5814 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3127 63),Z6494,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3355,(R Z6704 u116 116),(R u1 Z101 1)⟩,⟨(R u15 Z767 15),Z4769,Z7466,(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5300,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6008,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z284,Z3615,Z6922,Z284⟩,⟨Z985,Z4915,(R Z7756 u116 116),Z985⟩,⟨Z1917,(R (R Z5408 u22 22) u86 86),Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R Z6159 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3813,Z7107,(R u90 Z488 90)⟩,⟨(R Z1257 u26 26),Z5032,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2109,(R Z5717 u102 102),Z2109,Z2109⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6300,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z682,(R (R Z4272 u22 22) u86 86),(R Z7245 u116 116),Z682⟩,⟨(R Z1416 u26 26),Z5171,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2328,Z5833,Z2328,Z2328⟩,⟨(R Z3199 u58 58),(R Z6542 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3418,(R Z6757 u104 104),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4794 u22 22) u86 86),Z7637,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6050,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3663,Z6980,(R u79 Z328 79)⟩,⟨Z1037,(R (R Z4937 u22 22) u86 86),(R Z7828 u104 104),Z1037⟩,⟨Z1935,Z5458,Z1935,Z1935⟩,⟨(R Z2775 u22 22),Z6194,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z518 15),Z3876,Z7126,(R u15 Z518 15)⟩,⟨(R u90 Z1320 90),Z5049,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2140 44),Z5740,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6412,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z707,Z4358,Z7281,Z707⟩,⟨(R u90 Z1434 90),(R (R Z5195 u22 22) u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2354,Z5857,Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z6570,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),(R Z6576 u104 104),(R u1 Z5 1)⟩,⟨Z712,Z4538,(R Z7300 u104 104),Z712⟩,⟨Z1439,(R (R Z5201 u22 22) u86 86),Z1439,Z1439⟩,⟨Z2359,Z5862,Z2359,Z2359⟩⟩,⟨⟨(R u100 Z174 100),Z3456,(R Z6776 u116 116),(R u100 Z174 100)⟩,⟨Z864,Z4802,(R Z7645 u104 104),Z864⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6064,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3682,Z6993,(R u79 Z341 79)⟩,⟨(R Z1048 u22 22),(R (R Z4944 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1940,(R Z5473 u102 102),Z1940,Z1940⟩,⟨Z2781,Z6203,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z543 79),Z3882,Z7143,(R u79 Z543 79)⟩,⟨(R u90 Z1325 90),Z5054,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2149 44),Z5749,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 Z3012 122),Z6420,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3268 63),(R Z6619 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4657,Z7358,(R u15 Z732 15)⟩,⟨Z1482,Z5244,Z1482,Z1482⟩,⟨Z2381,Z5947,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z195 1),Z3517,(R Z6832 u104 104),(R u1 Z195 1)⟩,⟨Z941,(R Z4873 u102 102),(R Z7682 u116 116),Z941⟩,⟨(R Z1789 u36 36),(R (R Z5368 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6102,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3729,(R Z7031 u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1168,Z4986,Z1168,Z1168⟩,⟨(R Z2024 u104 104),Z5591,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6236,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z593,(R (R Z4058 u22 22) u86 86),Z7184,Z593⟩,⟨Z1355,(R (R Z5086 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2229,(R Z5802 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6467 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3300 127),(R Z6663 u116 116),(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4745,Z7413,(R u79 Z755 79)⟩,⟨(R u90 Z1533 90),Z5288,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5984,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,Z6899,(R u65 Z239 65)⟩,⟨Z974,Z4894,Z7728,Z974⟩,⟨Z1874,(R (R Z5394 u22 22) u86 86),Z1874,Z1874⟩,⟨Z2665,Z6136,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z452 65),Z3765,Z7058,(R u65 Z452 65)⟩,⟨(R u24 Z1202 24),Z5011,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2053 u36 36),Z5647,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6268 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4192 u22 22) u86 86),Z7230,(R u15 Z634 15)⟩,⟨Z1399,(R Z5160 u102 102),Z1399,Z1399⟩,⟨(R u44 Z2258 44),Z5819,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3152 127),Z6504,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z6731,(R u65 Z116 65)⟩,⟨(R u79 Z788 79),Z4780,(R Z7571 u104 104),(R u79 Z788 79)⟩,⟨Z1606,Z5310,Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z6022,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3632,(R Z6939 u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z990,Z4922,(R Z7794 u116 116),Z990⟩,⟨Z1923,(R (R Z5413 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z6170,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z496,Z3830,Z7112,Z496⟩,⟨(R u90 Z1265 90),Z5037,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2116,Z5726,Z2116,Z2116⟩,⟨(R u122 Z2992 122),Z6314,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z691,(R (R Z4294 u22 22) u86 86),Z7253,Z691⟩,⟨(R u90 Z1423 90),Z5178,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2342,Z5841,Z2342,Z2342⟩,⟨Z3211,Z6548,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3255 127),Z6587,(R u1 Z12 1)⟩,⟨Z716,(R Z4590 u102 102),(R Z7329 u116 116),Z716⟩,⟨Z1452,(R (R Z5205 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2363,Z5869,Z2363,Z2363⟩⟩,⟨⟨Z178,Z3464,Z6791,Z178⟩,⟨(R Z888 u26 26),Z4809,Z7650,(R Z888 u26 26)⟩,⟨(R Z1734 u36 36),(R (R Z5352 u22 22) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2539 113),Z6072,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z353,Z3688,Z6999,Z353⟩,⟨Z1069,(R (R Z4948 u22 22) u86 86),Z1069,Z1069⟩,⟨Z1944,Z5490,Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6208 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,(R Z7156 u104 104),(R u79 Z551 79)⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5069,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R u122 Z2168 122),(R Z5790 u102 102),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3024 63),(R Z6438 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3272 63),(R Z6631 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4680,(R Z7370 u104 104),(R u79 Z743 79)⟩,⟨Z1497,(R Z5259 u102 102),Z1497,Z1497⟩,⟨Z2390,Z5958,Z2390,Z2390⟩⟩,⟨⟨(R u1 Z207 1),Z3546,(R Z6865 u104 104),(R u1 Z207 1)⟩,⟨Z951,Z4879,(R Z7690 u104 104),Z951⟩,⟨(R u100 Z1798 100),(R (R Z5372 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2595 49),Z6110,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,Z7038,(R u1 Z408 1)⟩,⟨(R Z1179 u88 88),Z4990,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2029,Z5601,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6246,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z608,Z4105,Z7192,Z608⟩,⟨Z1366,Z5095,Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z5806 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3090 44),Z6478,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z6668,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),Z4750,(R Z7427 u104 104),(R u15 Z760 15)⟩,⟨Z1542,Z5293,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3589,Z6907,(R Z268 u22 22)⟩,⟨Z978,Z4901,Z7744,Z978⟩,⟨Z1892,(R (R Z5399 u22 22) u86 86),Z1892,Z1892⟩,⟨(R Z2671 u36 36),(R Z6144 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z480 u26 26),Z3793,Z7066,(R Z480 u26 26)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5024 u102 102),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2089,Z5659,Z2089,Z2089⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6280,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4238,(R Z7235 u116 116),(R u79 Z648 79)⟩,⟨Z1403,(R Z5164 u102 102),Z1403,Z1403⟩,⟨Z2295,Z5825,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6524 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3392,(R Z6741 u104 104),(R u65 Z127 65)⟩,⟨(R u79 Z792 79),(R (R Z4786 u22 22) u86 86),(R Z7609 u116 116),(R u79 Z792 79)⟩,⟨Z1629,(R (R Z5316 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6031,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3639,Z6969,(R u15 Z308 15)⟩,⟨Z1010,(R Z4928 u102 102),Z7806,Z1010⟩,⟨Z1928,(R (R Z5417 u22 22) u86 86),Z1928,Z1928⟩,⟨(R u113 Z2744 113),Z6182,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z500,Z3861,Z7118,Z500⟩,⟨Z1280,Z5041,Z1280,Z1280⟩,⟨Z2131,Z5732,Z2131,Z2131⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6324 u104 104),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨Z696,(R (R Z4303 u22 22) u86 86),Z7270,Z696⟩,⟨Z1427,Z5182,Z1427,Z1427⟩,⟨Z2347,Z5847,Z2347,Z2347⟩,⟨(R u122 Z3220 122),(R Z6557 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3259 127),Z6594,(R u65 Z21 65)⟩,⟨Z720,(R Z4606 u102 102),(R Z7336 u104 104),Z720⟩,⟨Z1456,Z5211,Z1456,Z1456⟩,⟨Z2367,Z5891,Z2367,Z2367⟩⟩,⟨⟨(R u100 Z182 100),Z3489,Z6816,(R u100 Z182 100)⟩,⟨(R Z913 u86 86),Z4851,(R Z7664 u116 116),(R Z913 u86 86)⟩,⟨(R u100 Z1752 100),(R (R Z5359 u22 22) u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2544 49),Z6080,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3694,(R Z7013 u116 116),(R u24 Z372 24)⟩,⟨(R Z1074 u86 86),Z4953,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1980,Z5496,Z1980,Z1980⟩,⟨Z2806,Z6220,Z2806,Z2806⟩⟩,⟨⟨Z565,(R Z4014 u102 102),Z7173,Z565⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5077 u22 22) u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u122 Z2172 122),(R Z5794 u102 102),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3045 127),Z6453,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3292 127),(R (R Z6642 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4710,(R Z7379 u104 104),(R u79 Z747 79)⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨Z2397,Z5964,Z2397,Z2397⟩⟩,⟨⟨(R u65 Z221 65),Z3555,Z6879,(R u65 Z221 65)⟩,⟨Z965,Z4885,(R Z7698 u104 104),Z965⟩,⟨Z1817,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7045,(R u65 Z434 65)⟩,⟨(R u24 Z1188 24),Z5000,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨Z2860,Z6254,Z2860,Z2860⟩⟩,⟨⟨(R Z615 u108 108),Z4113,Z7198,(R Z615 u108 108)⟩,⟨Z1381,Z5120,Z1381,Z1381⟩,⟨(R u44 Z2243 44),(R Z5811 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u122 Z3110 122),Z6486,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩⟩,⟨⟨⟨Z88,Z3345,Z6696,Z88⟩,⟨(R u15 Z764 15),Z4762,(R Z7450 u116 116),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5297,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,(R Z6004 u104 104),Z2478,Z2478⟩⟩,⟨⟨(R Z272 u22 22),Z3602,Z6913,(R Z272 u22 22)⟩,⟨(R u24 Z982 24),(R Z4912 u102 102),(R Z7750 u104 104),(R u24 Z982 24)⟩,⟨Z1911,(R (R Z5404 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u49 Z2701 49),Z6155,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3800,(R Z7079 u116 116),(R Z484 u26 26)⟩,⟨Z1251,(R Z5028 u102 102),Z1251,Z1251⟩,⟨Z2105,Z5700,Z2105,Z2105⟩,⟨(R u49 Z2929 49),Z6286,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4262 u22 22) u86 86),(R Z7241 u104 104),(R u79 Z659 79)⟩,⟨Z1413,Z5168,Z1413,Z1413⟩,⟨Z2318,Z5830,Z2318,Z2318⟩,⟨Z3177,Z6538,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z6752,Z141⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4791 u22 22) u86 86),(R Z7630 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1656 u88 88),(R (R Z5324 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2527 113),Z6038,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3647,Z6976,(R u15 Z317 15)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4933,(R (R Z7820 u104 104) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1932,Z5447,Z1932,Z1932⟩,⟨Z2756,Z6188,Z2756,Z2756⟩⟩,⟨⟨(R u90 Z505 90),Z3873,Z7122,(R u90 Z505 90)⟩,⟨(R u90 Z1317 90),Z5045,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6340 u116 116),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z704,(R (R Z4310 u22 22) u86 86),(R Z7276 u104 104),Z704⟩,⟨(R u90 Z1431 90),Z5189,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2351,Z5854,Z2351,Z2351⟩,⟨Z3227,Z6562,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3264,Z6606,(R u65 Z26 65)⟩,⟨(R u15 Z726 15),Z4634,(R Z7350 u116 116),(R u15 Z726 15)⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨Z2375,Z5915,Z2375,Z2375⟩⟩,⟨⟨(R u100 Z186 100),Z3496,(R Z6822 u104 104),(R u100 Z186 100)⟩,⟨Z934,Z4857,(R (R Z7670 u104 104) u116 116),Z934⟩,⟨Z1783,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2551 49),(R Z6092 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z390,Z3704,(R (R Z7019 u104 104) u116 116),Z390⟩,⟨(R u24 Z1132 24),Z4963,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2015,Z5504,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6226,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4037,Z7178,(R u44 Z580 44)⟩,⟨Z1343,(R (R Z5082 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u122 Z2182 122),(R Z5798 u102 102),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3056 127),Z6460,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3296 127),(R Z6648 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z751 79),Z4736,Z7386,(R u79 Z751 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5279 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z232 65),Z3561,Z6889,(R u65 Z232 65)⟩,⟨Z970,Z4890,(R (R Z7715 u104 104) u116 116),Z970⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R Z7050 u116 116),(R u65 Z446 65)⟩,⟨(R u24 Z1192 24),Z5007,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2045,Z5635,Z2045,Z2045⟩,⟨(R u24 Z2875 24),Z6262,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z619 15),Z4166,(R Z7224 u116 116),(R u15 Z619 15)⟩,⟨Z1390,Z5146,Z1390,Z1390⟩,⟨(R u44 Z2249 44),(R Z5815 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3128 63),Z6496,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,Z6719,(R u1 Z103 1)⟩,⟨(R u15 Z768 15),Z4773,(R (R Z7471 u104 104) u116 116),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5301,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2503 u108 108),Z6014,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z294 u86 86),Z3616,(R Z6925 u104 104),(R Z294 u86 86)⟩,⟨Z986,Z4916,(R Z7763 u116 116),Z986⟩,⟨(R Z1918 u102 102),(R (R Z5409 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2717 49),(R Z6160 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z489,Z3817,Z7108,Z489⟩,⟨(R Z1259 u26 26),Z5033,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2110,(R Z5719 u102 102),Z2110,Z2110⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6302,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z683,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7246,Z683⟩,⟨(R Z1418 u26 26),Z5172,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2329,Z5835,Z2329,Z2329⟩,⟨(R Z3200 u58 58),(R Z6543 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3420,(R Z6761 u116 116),(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4795 u22 22) u86 86),Z7639,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5341 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6054,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3666,(R Z6985 u104 104),(R u79 Z331 79)⟩,⟨Z1038,(R (R Z4939 u22 22) u86 86),(R (R Z7830 u104 104) u116 116),Z1038⟩,⟨Z1936,Z5460,Z1936,Z1936⟩,⟨(R Z2776 u22 22),Z6196,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,Z7129,(R u15 Z519 15)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5050,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2141,Z5741,Z2141,Z2141⟩,⟨(R u122 Z3008 122),Z6414,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z708,(R Z4518 u102 102),(R Z7287 u116 116),Z708⟩,⟨(R u90 Z1435 90),(R (R Z5196 u22 22) u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2355,Z5858,Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z6571,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3252 127),Z6578,(R u1 Z6 1)⟩,⟨Z713,Z4542,(R Z7304 u116 116),Z713⟩,⟨Z1440,(R (R Z5202 u22 22) u86 86),Z1440,Z1440⟩,⟨Z2360,Z5864,Z2360,Z2360⟩⟩,⟨⟨Z175,Z3458,Z6777,Z175⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4804 u102 102),Z7646,(R (R Z885 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5349 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6066,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,(R Z6994 u104 104),(R u79 Z343 79)⟩,⟨Z1063,(R (R Z4945 u22 22) u86 86),Z1063,Z1063⟩,⟨Z1941,(R Z5477 u102 102),Z1941,Z1941⟩,⟨Z2790,Z6204,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z544 79),Z3883,Z7150,(R u79 Z544 79)⟩,⟨(R u90 Z1326 90),Z5056,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2151 44),Z5750,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R Z6423 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),(R Z6620 u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z734 15),Z4658,(R Z7359 u116 116),(R u15 Z734 15)⟩,⟨Z1494,Z5245,Z1494,Z1494⟩,⟨Z2384,Z5954,Z2384,Z2384⟩⟩,⟨⟨(R u1 Z199 1),Z3521,(R Z6836 u116 116),(R u1 Z199 1)⟩,⟨Z948,(R Z4874 u102 102),Z7683,Z948⟩,⟨Z1791,(R (R Z5369 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6104,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3733,Z7032,(R (R Z404 u88 88) u104 104)⟩,⟨Z1174,Z4987,Z1174,Z1174⟩,⟨(R Z2025 u104 104),Z5595,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6242,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z599,(R (R Z4060 u22 22) u86 86),(R Z7185 u116 116),Z599⟩,⟨Z1362,(R (R Z5087 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2230,(R Z5803 u102 102),Z2230,Z2230⟩,⟨Z3071,(R Z6468 u104 104),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z6664 u116 116),(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4747,(R Z7420 u116 116),(R u79 Z757 79)⟩,⟨Z1536,Z5289,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5990,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z244,Z3579,Z6901,Z244⟩,⟨(R u24 Z975 24),Z4895,(R Z7730 u116 116),(R u24 Z975 24)⟩,⟨Z1879,(R (R Z5395 u22 22) u86 86),Z1879,Z1879⟩,⟨(R Z2668 u36 36),Z6138,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z455,Z3767,Z7060,Z455⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5021 u102 102),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2056 u36 36),Z5650,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6270,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4194,(R Z7231 u104 104),(R u79 Z645 79)⟩,⟨Z1400,(R Z5161 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2261 44),Z5820,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),Z6512,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,Z6736,(R u65 Z117 65)⟩,⟨(R u79 Z789 79),Z4781,(R Z7585 u116 116),(R u79 Z789 79)⟩,⟨(R u24 Z1617 24),Z5312,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2511 49),Z6023,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3633,(R Z6943 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z998,Z4924,(R Z7799 u104 104),Z998⟩,⟨Z1925,(R (R Z5414 u22 22) u86 86),Z1925,Z1925⟩,⟨(R u113 Z2733 113),Z6172,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3831,Z7114,(R u90 Z497 90)⟩,⟨(R u90 Z1267 90),Z5038,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2122,Z5727,Z2122,Z2122⟩,⟨(R u122 Z2994 122),Z6315,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z693,(R (R Z4298 u22 22) u86 86),(R Z7254 u116 116),Z693⟩,⟨(R u90 Z1424 90),Z5179,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2343,Z5842,Z2343,Z2343⟩,⟨(R u122 Z3214 122),Z6554,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3256 127),Z6588,(R u1 Z18 1)⟩,⟨Z717,(R Z4593 u102 102),Z7332,Z717⟩,⟨Z1453,(R (R Z5206 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2364,Z5871,Z2364,Z2364⟩⟩,⟨⟨Z179,Z3465,Z6806,Z179⟩,⟨(R (R Z889 u22 22) u26 26),Z4810,(R Z7653 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1735 u36 36),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6075 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3689,(R Z7002 u104 104),(R u24 Z365 24)⟩,⟨(R Z1070 u86 86),(R (R Z4949 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1948,Z5491,Z1948,Z1948⟩,⟨(R (R Z2803 u86 86) u102 102),Z6210,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z555 79),Z3978,(R Z7167 u116 116),(R u79 Z555 79)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5073 u22 22) u86 86),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2169,(R Z5791 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3025 63),(R Z6440 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3273 63),(R Z6632 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4690,(R Z7374 u116 116),(R u79 Z744 79)⟩,⟨Z1499,Z5261,Z1499,Z1499⟩,⟨Z2393,Z5960,Z2393,Z2393⟩⟩,⟨⟨(R u1 Z211 1),Z3547,(R (R Z6866 u104 104) u116 116),(R u1 Z211 1)⟩,⟨Z952,Z4880,Z7691,Z952⟩,⟨(R u100 Z1799 100),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2596 49),Z6112,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3745,Z7041,(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),Z4996,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,⟨(R u127 Z2852 127),Z6247,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z612,Z4106,Z7194,Z612⟩,⟨Z1369,Z5098,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z5807 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6482 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R Z6690 u116 116),(R u65 Z69 65)⟩,⟨(R u15 Z761 15),(R (R Z4752 u22 22) u86 86),(R Z7431 u116 116),(R u15 Z761 15)⟩,⟨(R u90 Z1545 90),Z5294,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z5998,Z2454,Z2454⟩⟩,⟨⟨Z269,Z3591,Z6909,Z269⟩,⟨Z979,Z4904,(R Z7745 u116 116),Z979⟩,⟨Z1893,(R (R Z5400 u22 22) u86 86),Z1893,Z1893⟩,⟨(R Z2672 u36 36),Z6146,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z481,Z3794,Z7070,Z481⟩,⟨Z1235,(R Z5025 u102 102),Z1235,Z1235⟩,⟨Z2095,Z5662,Z2095,Z2095⟩,⟨Z2912,(R Z6282 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z656 79),Z4242,Z7236,(R u79 Z656 79)⟩,⟨Z1404,Z5165,Z1404,Z1404⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6527,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,(R Z6745 u116 116),(R u65 Z128 65)⟩,⟨(R u79 Z793 79),(R (R Z4787 u22 22) u86 86),(R (R Z7615 u104 104) u116 116),(R u79 Z793 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2524 49),Z6032,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3641,Z6972,(R u15 Z309 15)⟩,⟨(R Z1017 u88 88),Z4929,(R Z7812 u116 116),(R Z1017 u88 88)⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨(R u113 Z2745 113),Z6184,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3864,Z7119,(R u90 Z501 90)⟩,⟨Z1287,Z5042,Z1287,Z1287⟩,⟨Z2133,Z5734,Z2133,Z2133⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6328,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z697,(R (R Z4304 u22 22) u86 86),(R Z7272 u104 104),Z697⟩,⟨Z1428,Z5183,Z1428,Z1428⟩,⟨Z2348,Z5848,Z2348,Z2348⟩,⟨(R u122 Z3221 122),(R Z6558 u116 116),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3260 127),Z6596,(R u65 Z22 65)⟩,⟨Z721,(R Z4610 u102 102),Z7339,Z721⟩,⟨Z1464,(R Z5213 u102 102),Z1464,Z1464⟩,⟨Z2368,Z5903,Z2368,Z2368⟩⟩,⟨⟨(R u100 Z183 100),Z3491,Z6818,(R u100 Z183 100)⟩,⟨Z917,Z4853,Z7665,Z917⟩,⟨(R u100 Z1753 100),(R (R Z5360 u22 22) u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2545 49),Z6086,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3697,Z7014,(R u24 Z373 24)⟩,⟨Z1075,Z4955,Z1075,Z1075⟩,⟨Z2001,Z5497,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6222 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u44 Z569 44),Z4018,Z7175,(R u44 Z569 44)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u122 Z2179 122),(R Z5795 u102 102),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3049 127),Z6454,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3293 127),(R (R Z6643 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4714,(R (R Z7380 u104 104) u116 116),(R u79 Z748 79)⟩,⟨Z1510,Z5266,Z1510,Z1510⟩,⟨(R Z2398 u102 102),Z5966,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3557,(R Z6881 u116 116),(R u65 Z225 65)⟩,⟨Z966,Z4887,Z7701,Z966⟩,⟨(R u100 Z1848 100),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2632 113),Z6124,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,(R Z7046 u104 104),(R u65 Z437 65)⟩,⟨(R u24 Z1189 24),Z5004,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2039,Z5607,Z2039,Z2039⟩,⟨(R u24 Z2863 24),Z6256,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z616 u108 108),Z4116,(R Z7199 u116 116),(R Z616 u108 108)⟩,⟨Z1382,Z5124,Z1382,Z1382⟩,⟨(R u44 Z2245 44),(R Z5812 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6487,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,(R Z6702 u116 116),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4764,Z7451,(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5298,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2496,Z6006,Z2496,Z2496⟩⟩,⟨⟨(R Z273 u22 22),Z3613,(R Z6914 u116 116),(R Z273 u22 22)⟩,⟨(R u24 Z983 24),Z4913,(R (R Z7751 u104 104) u116 116),(R u24 Z983 24)⟩,⟨Z1912,(R (R Z5405 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u49 Z2705 49),Z6156,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3810,Z7080,(R Z485 u26 26)⟩,⟨Z1254,Z5030,Z1254,Z1254⟩,⟨Z2107,Z5704,Z2107,Z2107⟩,⟨(R u49 Z2930 49),Z6288,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4266 u22 22) u86 86),Z7242,(R u79 Z660 79)⟩,⟨Z1414,Z5169,Z1414,Z1414⟩,⟨Z2319,Z5831,Z2319,Z2319⟩,⟨Z3197,Z6539,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3413,Z6753,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4792 u22 22) u86 86),Z7633,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1657 u88 88),(R (R Z5325 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2528 113),Z6040,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3649,Z6978,(R u15 Z318 15)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4934,(R Z7821 u104 104),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1933,(R Z5455 u102 102),Z1933,Z1933⟩,⟨Z2767,Z6190,Z2767,Z2767⟩⟩,⟨⟨Z507,Z3874,Z7124,Z507⟩,⟨(R u122 (R u90 Z1318 90) 122),Z5046,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u44 Z2137 44),Z5738,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3005 122),Z6410,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z705,(R Z4334 u102 102),Z7279,Z705⟩,⟨(R u90 Z1432 90),Z5190,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2352,Z5855,Z2352,Z2352⟩,⟨(R u63 Z3235 63),Z6563,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3265 63),Z6608,(R u65 Z27 65)⟩,⟨(R u15 Z728 15),Z4638,Z7354,(R u15 Z728 15)⟩,⟨Z1471,Z5220,Z1471,Z1471⟩,⟨Z2377,Z5918,Z2377,Z2377⟩⟩,⟨⟨(R u100 Z187 100),Z3498,Z6825,(R u100 Z187 100)⟩,⟨Z935,(R Z4868 u102 102),(R Z7671 u104 104),Z935⟩,⟨(R Z1786 u36 36),(R (R Z5365 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6094,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R Z400 u88 88),Z3706,(R Z7020 u104 104),(R Z400 u88 88)⟩,⟨(R u24 Z1136 24),Z4964,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2016,Z5506,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6227,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4038,Z7180,(R u44 Z581 44)⟩,⟨Z1344,(R (R Z5083 u22 22) u86 86),Z1344,Z1344⟩,⟨(R Z2184 u108 108),(R Z5799 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),Z6464,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3297 127),Z6659,(R u1 Z45 1)⟩,⟨(R u79 Z752 79),Z4740,(R Z7392 u116 116),(R u79 Z752 79)⟩,⟨(R u90 Z1527 90),(R Z5281 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5979,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z6890,(R u65 Z233 65)⟩,⟨(R u24 Z971 24),Z4891,(R Z7716 u104 104),(R u24 Z971 24)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R Z5390 u22 22) u86 86),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2636 113),Z6131,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,Z7051,(R u65 Z447 65)⟩,⟨(R u24 Z1199 24),Z5008,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2046,Z5636,Z2046,Z2046⟩,⟨(R u24 Z2878 24),Z6264,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z620 15),Z4174,Z7225,(R u15 Z620 15)⟩,⟨Z1392,(R Z5157 u102 102),Z1392,Z1392⟩,⟨(R u44 Z2252 44),(R Z5816 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3136 63),Z6498,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R Z6724 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z785 79),(R Z4775 u102 102),(R Z7472 u104 104),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5307,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),Z6016,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3618,(R Z6929 u116 116),(R Z295 u102 102)⟩,⟨(R u24 Z987 24),Z4917,(R Z7766 u116 116),(R u24 Z987 24)⟩,⟨(R Z1919 u102 102),(R (R Z5410 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2719 49),Z6162,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3823,Z7109,(R u90 Z491 90)⟩,⟨(R Z1260 u26 26),Z5034,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2112,(R Z5720 u102 102),Z2112,Z2112⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6309,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z688,(R (R Z4282 u22 22) u86 86),Z7249,Z688⟩,⟨(R Z1420 u26 26),Z5173,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2330,Z5838,Z2330,Z2330⟩,⟨Z3201,(R Z6544 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3437,Z6762,(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4796 u22 22) u86 86),(R Z7640 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6056,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3668,Z6988,(R u79 Z334 79)⟩,⟨(R Z1044 u22 22),(R (R Z4940 u22 22) u86 86),(R Z7837 u116 116),(R Z1044 u22 22)⟩,⟨Z1937,Z5461,Z1937,Z1937⟩,⟨(R Z2777 u22 22),Z6198,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R Z7130 u104 104),(R u15 Z524 15)⟩,⟨(R u90 Z1322 90),Z5051,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2143,Z5743,Z2143,Z2143⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6415,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z709,(R Z4520 u102 102),Z7288,Z709⟩,⟨(R u90 Z1436 90),(R (R Z5197 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2356,Z5859,Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z6572,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38768 ok38768)
