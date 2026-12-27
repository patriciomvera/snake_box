import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1269911) (lf 7822203192758487072784) (lf 1269911) (lf 1269911)) (node (lf 129757137682572) (lf 7748515291257270468616) (lf 129757137682572) (lf 129757137682572)) (lf 9298240007368016167084)) (node (node (lf 9740061028098951421956) (lf 981891930814890000) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 7822194192156302082076) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002017000365523092) (lf 9002902902068126203924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 13892706439) (lf 783720904101576748) (lf 13892706439) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 9298113868637915480104) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053717661) (lf 8707854088174666743850) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131228)) (node (node (lf 12282159251) (lf 963886874261880867) (lf 12282159251) (lf 12282159251)) (node (lf 17181450400) (lf 9150666026733141884986) (lf 17181450400) (lf 17181450400)) (node (lf 66528037642281) (lf 8117513257211776352326) (lf 66528037642281) (lf 66528037642281)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 9298086833846011674640) (lf 10805813393) (lf 10805813393)) (node (lf 1071970524325265550) (lf 9002749775282748817420) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8855513644349823500462)) (node (node (lf 5033271307) (lf 954870333587488792) (lf 5033271307) (lf 5033271307)) (node (lf 102816082665643) (lf 8043645193033766928412) (lf 102816082665643) (lf 102816082665643)) (node (lf 16711868629) (lf 107763145932836) (lf 16711868629) (lf 16711868629)) (lf 16577880247)) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 9150422824656682041388) (lf 16443023509) (lf 16443023509)) (node (lf 1990887) (lf 115461874925636) (lf 1990887) (lf 1990887)) (lf 2056431)) (node (node (lf 10805780629) (lf 1117024662070427760) (lf 10805780629) (lf 10805780629)) (node (lf 11953940565910645915652) (lf 9298276011418640646208) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638241449) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923201055662114) (lf 8855193843688383250456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 133605092909203) (lf 134149814779916) (lf 133605092909203) (lf 133605092909203)) (lf 7986896979)) (node (node (lf 9887652990688889487364) (lf 837759151358033948) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 6420241649148895789096) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510733439179) (lf 9002893903664964468772) (lf 121510733439179) (lf 121510733439179)) (lf 16712114409)) (node (node (lf 15944596496403) (lf 1080971125167358006) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617260679318) (lf 8855401020266358947884) (lf 100617260679318) (lf 100617260679318)) (node (lf 7315693637) (lf 129757136912476) (lf 7315693637) (lf 7315693637)) (lf 17249018097)) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 1630405) (lf 6051162634893771505672) (lf 1630405) (lf 1630405)) (lf 16040943819) (lf 3522881))) (node (node (node (lf 4765048839) (lf 107214866432035) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 8855392002071987912728) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 120956211920916) (lf 64327672045589) (lf 64327672045589)) (lf 68727597867109)) (node (node (lf 10537246853) (lf 774711505823563816) (lf 10537246853) (lf 10537246853)) (node (lf 129753983254668) (lf 7600896320263237877800) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605909) (lf 108862791794726) (lf 68725718605909) (lf 68725718605909)) (lf 16846119099)) (node (node (lf 10268876933) (lf 954870336271843392) (lf 10268876933) (lf 10268876933)) (node (lf 4362559533) (lf 9298113871936450363438) (lf 4362559533) (lf 4362559533)) (node (lf 7449944167) (lf 129757942218856) (lf 7449944167) (lf 7449944167)) (lf 3244301)) (node (node (lf 121506840682637) (lf 7822176171160722800656) (lf 121506840682637) (lf 121506840682637)) (node (lf 14698504331) (lf 93467615510536) (lf 14698504331) (lf 14698504331)) (lf 139104396091627) (lf 3211601)))) (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 7822257235954015617040) (lf 1318945) (lf 1318945)) (node (lf 5302214727) (lf 8117477194329896861704) (lf 5302214727) (lf 5302214727)) (lf 7449960495)) (node (node (lf 11342520455) (lf 1116999919636250640) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 9150359765465805717532) (lf 128104447402149) (lf 128104447402149)) (node (lf 1540295949585891398) (lf 9002956945263654748180) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 9298276040563618513108)) (node (node (lf 1140973577) (lf 878307491996762156) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 9150666016837537234984) (lf 16308953267) (lf 16308953267)) (node (lf 843877) (lf 127555295051826) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 14429905047) (lf 981901280086278228) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 8855365002464456196160) (lf 581699) (lf 581699)) (node (lf 13282196226605860044840) (lf 8117513259410799607882) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 9298113855443775946768) (lf 12953329809) (lf 12953329809)) (node (lf 925713) (lf 7231889365801174908940) (lf 925713) (lf 925713)) (lf 13577380161132323242088)) (node (node (lf 10403029131) (lf 1080971123154092056) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 7822347314543632957468) (lf 129205167038635) (lf 129205167038635)) (node (lf 1745049) (lf 120957285662756) (lf 1745049) (lf 1745049)) (lf 9150697582724241866934)) (node (node (lf 5570453523) (lf 963877534318641198) (lf 5570453523) (lf 5570453523)) (node (lf 134152365310100) (lf 7896071249239915102252) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925315) (lf 134153572876356) (lf 1925315) (lf 1925315)) (lf 8658067577)) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9298113889528636407886) (lf 1630279) (lf 1630279)) (lf 16712016041) (lf 3326259))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 11611218085) (lf 7600833261072361553944) (lf 11611218085) (lf 11611218085)) (node (lf 8929188018558074372242) (lf 7748542315054057996300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577896691)) (node (node (lf 86321394720907) (lf 927831143905607708) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020201997) (lf 7600833269868454576168) (lf 3020201997) (lf 3020201997)) (node (lf 121510733373595) (lf 9002920925262728740900) (lf 121510733373595) (lf 121510733373595)) (lf 8389615707)) (node (node (lf 10182981046451145187346) (lf 864793393975787578) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1107986125593821334) (lf 9150666019036560490540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778560549) (lf 107764085456946) (lf 6778560549) (lf 6778560549)) (lf 3162371)) (node (node (lf 1946378261) (lf 7084252365015470014480) (lf 1946378261) (lf 1946378261)) (node (lf 1908933) (lf 6051198663690790535176) (lf 1908933) (lf 1908933)) (lf 15772246187) (lf 3227973))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 6346436651858344083484) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832804051) (lf 7748434233061047418900) (lf 14832804051) (lf 14832804051)) (lf 13724936101522781798484)) (node (node (lf 1171471) (lf 837761900606865448) (lf 1171471) (lf 1171471)) (node (lf 1360147563759878182) (lf 9297996775047603634216) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 6241820701) (lf 134151559610406) (lf 6241820701) (lf 6241820701)) (lf 68727329366109)) (node (node (lf 14295474325) (lf 1080971125838446656) (lf 14295474325) (lf 14295474325)) (node (lf 8389091373) (lf 8855301946572114755638) (lf 8389091373) (lf 8389091373)) (node (lf 6912794663) (lf 8707755023276515573828) (lf 6912794663) (lf 6912794663)) (lf 3490065)) (node (node (lf 990879889489084564) (lf 9297915697060171284496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15906463941) (lf 108860778528776) (lf 15906463941) (lf 15906463941)) (lf 139104127639725) (lf 3342675)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 270365) (lf 7822284257551779889168) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 9003001974662858768392) (lf 61028197556295) (lf 61028197556295)) (lf 16175194343)) (node (node (lf 11342520453) (lf 774708756306296856) (lf 11342520453) (lf 11342520453)) (node (lf 127554691580068) (lf 7084387479601361141788) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430134471) (lf 93469494558756) (lf 14430134471) (lf 14430134471)) (lf 8121147479)) (node (node (lf 79724190736521) (lf 981891932693938220) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 8855220876281263800364) (lf 102816619585683) (lf 102816619585683)) (node (lf 942187) (lf 1654858) (lf 942187) (lf 942187)) (lf 1007735)) (node (node (lf 1261025489527685140) (lf 981902379597906006) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1630403) (lf 8855392024062220468288) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8707908158857985982556) (lf 132506789404841) (lf 132506789404841)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 6346382606463792283672) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 1146892) (lf 63228026200147) (lf 63228026200147)) (lf 1153054011731837160)) (node (node (lf 13624270987) (lf 756694358065217564) (lf 13624270987) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 8043735265026314502172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794139) (lf 97867541135396) (lf 1794139) (lf 1794139)) (lf 1693419988264583272)) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 7822347323339725979692) (lf 65424633258023) (lf 65424633258023)) (node (lf 1597603) (lf 120959835799626) (lf 1597603) (lf 1597603)) (lf 1056889)) (node (node (lf 6107389979) (lf 6862873421732043227152) (lf 6107389979) (lf 6107389979)) (node (lf 14430101703) (lf 9298122900026426048596) (lf 14430101703) (lf 14430101703)) (lf 7315742763) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 7822203197156533583896) (lf 15369347237) (lf 15369347237)) (node (lf 51132995625029) (lf 8560027921910960783380) (lf 51132995625029) (lf 51132995625029)) (lf 16577880275)) (node (node (lf 10537246859) (lf 963877533110681628) (lf 10537246859) (lf 10537246859)) (node (lf 95119232770189) (lf 8855211866882985787432) (lf 95119232770189) (lf 95119232770189)) (node (lf 990912328639266970) (lf 8560280132286187012132) (lf 990912328639266970) (lf 990912328639266970)) (lf 16980599027)) (node (node (lf 86321931657363) (lf 963877535123947578) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001260109995) (lf 7822257252446690033710) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 115461874925636) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 6241361941) (lf 8855139796094808195088) (lf 6241361941) (lf 6241361941)) (node (lf 1663051) (lf 7305577260705321746440) (lf 1663051) (lf 1663051)) (lf 62129722662957) (lf 3162439))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 8043537106642709839900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134705007206611) (lf 120956211920916) (lf 134705007206611) (lf 134705007206611)) (lf 139104664576213)) (node (node (lf 5301985295) (lf 954870334661230632) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 9150449844055423057960) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853205) (lf 111062083518506) (lf 14832853205) (lf 14832853205)) (lf 114852675792889672658419804)) (node (node (lf 1677910035) (lf 954876376337989699) (lf 1677910035) (lf 1677910035)) (node (lf 8389140509) (lf 7822284280641524072506) (lf 8389140509) (lf 8389140509)) (node (lf 15638257831) (lf 9002920942854914785348) (lf 15638257831) (lf 15638257831)) (lf 3326229)) (node (node (lf 270359) (lf 7600833256674315042832) (lf 270359) (lf 270359)) (node (lf 15906463885) (lf 127552476479496) (lf 15906463885) (lf 15906463885)) (lf 132507057823917) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 4362346513) (lf 9150449830861283524624) (lf 4362346513) (lf 4362346513)) (node (lf 130855776895174) (lf 90169349013516) (lf 130855776895174) (lf 130855776895174)) (lf 16040943791)) (node (node (lf 11342651529) (lf 878304192119652376) (lf 11342651529) (lf 11342651529)) (node (lf 127554691563656) (lf 9150422815860589019164) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430036119) (lf 8707628904894762926116) (lf 14430036119) (lf 14430036119)) (lf 16712130791)) (node (node (lf 79724123619464) (lf 1135001675037114412) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929061901273685835922) (lf 7084387488397454164012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 1933420) (lf 1990885) (lf 1990885)) (lf 2105595)) (node (node (lf 84122774184073) (lf 1080983770423492698) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459221260487139394) (lf 8855419045659984740416) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 136905372803301) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 8043483061248158040088) (lf 1400995) (lf 1400995)) (node (lf 133605361361107) (lf 115458116829196) (lf 133605361361107) (lf 133605361361107)) (lf 140753663525096)) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 8855419025868775440412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696388745191374922) (lf 7748515306650433257508) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 16712130805)) (node (node (lf 14161240211) (lf 927848737836482614) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 8043735273822407524396) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852597349) (lf 120960372670546) (lf 7852597349) (lf 7852597349)) (lf 1056833)) (node (node (lf 14698127515) (lf 8043465042451602014224) (lf 14698127515) (lf 14698127515)) (node (lf 14430036103) (lf 9150666041026793046100) (lf 14430036103) (lf 14430036103)) (lf 16040960235) (lf 3375425))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 7822284261949826400280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 9002776801278559600660) (lf 46734814781461) (lf 46734814781461)) (lf 16309182643)) (node (node (lf 95118293082253) (lf 1080971123422527516) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119165653132) (lf 9150368779262130241576) (lf 95119165653132) (lf 95119165653132)) (node (lf 1810525) (lf 9003056033251550101540) (lf 1810525) (lf 1810525)) (lf 16846315739)) (node (node (lf 14295408787) (lf 1135009371618508858) (lf 14295408787) (lf 14295408787)) (node (lf 137451504287914) (lf 7896161322331974303790) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443547813) (lf 120959835799626) (lf 16443547813) (lf 16443547813)) (lf 3227913)) (node (node (lf 121506572230805) (lf 6715371526736136437776) (lf 121506572230805) (lf 121506572230805)) (node (lf 14698537163) (lf 90169080578056) (lf 14698537163) (lf 14698537163)) (lf 13429734148749317144620) (lf 3342663))) (node (node (node (lf 22541666230281) (lf 927831143100301328) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832803989) (lf 7748515297854340235284) (lf 14832803989) (lf 14832803989)) (lf 139104933028053)) (node (node (lf 13892722831) (lf 1080971124227833896) (lf 13892722831) (lf 13892722831)) (node (lf 130853629149326) (lf 9150512894450206359592) (lf 130853629149326) (lf 130853629149326)) (node (lf 14832853149) (lf 134151828045866) (lf 14832853149) (lf 14832853149)) (lf 141304224719085)) (node (node (lf 10268893331) (lf 1080977171206242382) (lf 10268893331) (lf 10268893331)) (node (lf 175930450911264) (lf 7896161328929044070458) (lf 175930450911264) (lf 175930450911264)) (node (lf 16577781927) (lf 8707908145663846449220) (lf 16577781927) (lf 16577781927)) (lf 3391773)) (node (node (lf 1288047087359016974) (lf 8855211853688846254096) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15906611341) (lf 111059801817096) (lf 15906611341) (lf 15906611341)) (lf 16980484325) (lf 3440987))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 1269903) (lf 6863008529720864587792) (lf 1269903) (lf 1269903)) (node (lf 1062970471896088716) (lf 8117450172732132589576) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1957999)) (node (node (lf 9731907719) (lf 1080953530431176720) (lf 9731907719) (lf 9731907719)) (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761367) (lf 7748542319452104507412) (lf 1761367) (lf 1761367)) (lf 16980549861)) (node (node (lf 13892968591) (lf 819749701120606252) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 8855401018067335692328) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353181) (lf 9003001993354556440618) (lf 16980353181) (lf 16980353181)) (lf 1153060609606975724)) (node (node (lf 14429642899) (lf 963886874261880899) (lf 14429642899) (lf 14429642899)) (node (lf 17181450400) (lf 9298239979323086733370) (lf 17181450400) (lf 17181450400)) (node (lf 13282196226605860044900) (lf 9002956972751445442630) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 8043735258429244735504) (lf 12953329821) (lf 12953329821)) (node (lf 925775) (lf 91268860657676) (lf 925775) (lf 925775)) (lf 1974385)) (node (node (lf 5033287691) (lf 963859940656201752) (lf 5033287691) (lf 5033287691)) (node (lf 96218878664843) (lf 8855301932278463594524) (lf 96218878664843) (lf 96218878664843)) (node (lf 2040023) (lf 108862657576996) (lf 2040023) (lf 2040023)) (lf 16577781975)) (node (node (lf 1812111379) (lf 878307492130979886) (lf 1812111379) (lf 1812111379)) (node (lf 11946721428) (lf 9297996777246626889772) (lf 11946721428) (lf 11946721428)) (node (lf 1892547) (lf 120959433146436) (lf 1892547) (lf 1892547)) (lf 2023663)) (node (node (lf 10268876937) (lf 1135039060579942512) (lf 10268876937) (lf 10268876937)) (node (lf 1745093) (lf 8043735292514105196622) (lf 1745093) (lf 1745093)) (lf 16712081641) (lf 3506479))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 9150341748868272947224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605361344659) (lf 107761535320076) (lf 133605361344659) (lf 133605361344659)) (lf 8255332435)) (node (node (lf 9887652997286160605194) (lf 878304192388087836) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3020251149) (lf 6715389554328785485864) (lf 3020251149) (lf 3020251149)) (node (lf 138003542139091) (lf 8560181053094384680996) (lf 138003542139091) (lf 138003542139091)) (lf 17249018089)) (node (node (lf 15944596496389) (lf 1116999922186387510) (lf 15944596496389) (lf 15944596496389)) (node (lf 135252212596902) (lf 9298122878036193493036) (lf 135252212596902) (lf 135252212596902)) (node (lf 7315693605) (lf 134155183489116) (lf 7315693605) (lf 7315693605)) (lf 17249018049)) (node (node (lf 14698373275) (lf 6346382602065745772560) (lf 14698373275) (lf 14698373275)) (node (lf 15637995717) (lf 76974940848136) (lf 15637995717) (lf 15637995717)) (lf 16040943787) (lf 3547567))) (node (node (node (lf 9597689991) (lf 138551552344099) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 9298113859841822457880) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135043605) (lf 127553281785876) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867093)) (node (node (lf 11610988677) (lf 878296496611885096) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 120957419880486) (lf 51133398294557) (lf 51133398294557)) (lf 9298289549712696230074)) (node (node (lf 14295441557) (lf 963877535526600768) (lf 14295441557) (lf 14295441557)) (node (lf 4362559517) (lf 8855274924974350483510) (lf 4362559517) (lf 4362559517)) (node (lf 7986815079) (lf 134155988795496) (lf 7986815079) (lf 7986815079)) (lf 3293453)) (node (node (lf 121506572181645) (lf 8043537100045640073232) (lf 121506572181645) (lf 121506572181645)) (node (lf 129206509461643) (lf 7231889363602151653384) (lf 129206509461643) (lf 129206509461643)) (lf 16175177963) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 9150422809263519252496) (lf 2214830105) (lf 2214830105)) (node (lf 7449731147) (lf 8117513223126915891208) (lf 7449731147) (lf 7449731147)) (lf 7449927759)) (node (node (lf 9731907717) (lf 1135014318145765392) (lf 9731907717) (lf 9731907717)) (node (lf 128104447402121) (lf 9297933718055750565916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1540278906820018198) (lf 9003001981259928535060) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2023543)) (node (node (lf 1140957193) (lf 927848737165393964) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 9298239969427482083368) (lf 12550824083) (lf 12550824083)) (node (lf 876645) (lf 134152364916786) (lf 876645) (lf 876645)) (lf 1153060609204256988)) (node (node (lf 7896026202252887867526) (lf 1080980471888609364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 9298086860234290741312) (lf 614467) (lf 614467)) (node (lf 13282196226605860028456) (lf 9002956974950468698186) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649611399312) (lf 9298140877041540218896) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 184725470298128) (lf 7748398199865981878284) (lf 184725470298128) (lf 184725470298128)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 1116999920173121560) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 8855364982673246896156) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711852185) (lf 127554355527716) (lf 16711852185) (lf 16711852185)) (lf 2039929)) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 10134659219) (lf 10134659219)) (node (lf 134152365310100) (lf 8855301941074556616748) (lf 134152365310100) (lf 134152365310100)) (node (lf 1925283) (lf 120959567364166) (lf 1925283) (lf 1925283)) (lf 1056893)) (node (node (lf 3959660571) (lf 6346364587667236257808) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504854511682) (lf 9150666037728258162766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9150666052579048063144) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 11342749829) (lf 7822194189957278826520) (lf 11342749829) (lf 11342749829)) (node (lf 8929206032956583854226) (lf 9002956940865608237068) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846332147)) (node (node (lf 95117487743115) (lf 927848736091652124) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234853) (lf 7822194198753371848744) (lf 7315234853) (lf 7315234853)) (node (lf 138003407855819) (lf 8117513238520078680100) (lf 138003407855819) (lf 138003407855819)) (lf 8389615675)) (node (node (lf 10182981044251920580612) (lf 878307492936286266) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 9298239971626505338924) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 9002893911361545863218) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 51129237069845) (lf 7600761199080276983824) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613961) (lf 81372987424776) (lf 1613961) (lf 1613961)) (lf 9224444023324234301610) (lf 3260741))) (node (node (node (lf 11208351879) (lf 878296495001272336) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916741) (lf 9002812830075578630164) (lf 14295916741) (lf 14295916741)) (lf 13724936103172250566740)) (node (node (lf 1140973575) (lf 864783498371137576) (lf 1140973575) (lf 1140973575)) (node (lf 1360147563759878158) (lf 7822284270745919422504) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8389369885) (lf 107763280150566) (lf 8389369885) (lf 8389369885)) (lf 8389566573)) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 8389091357) (lf 8855392018564662329398) (lf 8389091357) (lf 8389091357)) (node (lf 16040927463) (lf 9002902928456405270596) (lf 16040927463) (lf 16040927463)) (lf 3178773)) (node (node (lf 990879889489084556) (lf 6715389541134645952528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713357) (lf 111059801817096) (lf 13624713357) (lf 13624713357)) (lf 15906726061) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 7896071233846752313360) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 6051198665889813790732) (lf 43435743043599) (lf 43435743043599)) (lf 16175194319)) (node (node (lf 92919001391241) (lf 878296495538143256) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 7600896313666168111132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16577650899) (lf 7231889378995314442276) (lf 16577650899) (lf 16577650899)) (lf 8121147447)) (node (node (lf 88520417976457) (lf 1080958479508570156) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213631667) (lf 7084369473998944649260) (lf 133603213631667) (lf 133603213631667)) (node (lf 106994141370981130044981282) (lf 1720402) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1007727)) (node (node (lf 1261021641035644936) (lf 1080981571400237142) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1663171) (lf 9150539929242110165056) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 9003074085033454960744) (lf 16712016103) (lf 16712016103)) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 6862891440528599253016) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 107761535320076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132507124990184)) (node (node (lf 11476885643) (lf 878294296783290396) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695816810658) (lf 8855392004271011168284) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51133398278219) (lf 107763145932836) (lf 51133398278219) (lf 51133398278219)) (lf 1693423836756623464)) (node (node (lf 12013723795) (lf 878304194132918326) (lf 12013723795) (lf 12013723795)) (node (lf 1396146124410372118) (lf 8855364991469339918380) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8929278100447367282850) (lf 127556905664586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034753)) (node (node (lf 10537361555) (lf 7084234350616960499728) (lf 10537361555) (lf 10537361555)) (node (lf 15503843527) (lf 8855419056655101018196) (lf 15503843527) (lf 15503843527)) (lf 7449960523) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 7084387477402337886232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327672045651) (lf 91269397528596) (lf 64327672045651) (lf 64327672045651)) (lf 16577880243)) (node (node (lf 11610988683) (lf 981874339434151964) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125925) (lf 9150359772062875484200) (lf 130303739125925) (lf 130303739125925)) (node (lf 1126020867820241050) (lf 8707854084876131860516) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16980599019)) (node (node (lf 10268876947) (lf 981891933633462330) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109979) (lf 7822284274044454305838) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 120959433146436) (lf 15906676933) (lf 15906676933)) (lf 3326211)) (node (node (lf 6241361933) (lf 9150287701274697891856) (lf 6241361933) (lf 6241361933)) (node (lf 12175256455500754599946) (lf 7453151213295266594824) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727060930605) (lf 3211591))) (node (node (node (lf 13356032135) (lf 878304191582781456) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 8855193845887406506012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510330785941) (lf 134150351650836) (lf 121510330785941) (lf 121510330785941)) (lf 16980549875)) (node (node (lf 9731956875) (lf 963877533915988008) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 9298023796645367906344) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103053766869) (lf 120957688315946) (lf 139103053766869) (lf 139103053766869)) (lf 139105067245805)) (node (node (lf 3691192343) (lf 954876383787122766) (lf 3691192343) (lf 3691192343)) (node (lf 8388976669) (lf 8855301948771138011194) (lf 8388976669) (lf 8388976669)) (node (lf 16040911047) (lf 8117513256112264724548) (lf 16040911047) (lf 16040911047)) (lf 3375385)) (node (node (lf 221207) (lf 7822194185559232315408) (lf 221207) (lf 221207)) (node (lf 15906611397) (lf 129751499767816) (lf 15906611397) (lf 15906611397)) (lf 16980517101) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 270353) (lf 9298023783451228373008) (lf 270353) (lf 270353)) (node (lf 113813011087502) (lf 90169349013516) (lf 113813011087502) (lf 113813011087502)) (lf 16040911055)) (node (node (lf 6198790635083801870468) (lf 864780748853870616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 9297996768450533867548) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 9002776810074652622884) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 87970662170764) (lf 1135014320024813612) (lf 87970662170764) (lf 87970662170764)) (node (lf 12013838485) (lf 7600896322462261133356) (lf 12013838485) (lf 12013838485)) (node (lf 1876163) (lf 1998964) (lf 1876163) (lf 1876163)) (lf 2105591)) (node (node (lf 10268893333) (lf 1117012567442522202) (lf 10268893333) (lf 10268893333)) (node (lf 1459212463387459588) (lf 9298140903429819285568) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16175145189) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 8855139800492854706200) (lf 1466531) (lf 1466531)) (node (lf 133604958691475) (lf 120955675049996) (lf 133604958691475) (lf 133604958691475)) (lf 1990771)) (node (node (lf 1155085) (lf 878297595318222876) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9298140883638609985564) (lf 1417261) (lf 1417261)) (node (lf 12765561280206010400794) (lf 8117450188125295378468) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 16712130793)) (node (node (lf 14161436819) (lf 954870335600754742) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 8855392013067104190508) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258181) (lf 127557442535506) (lf 7047258181) (lf 7047258181)) (lf 17249050873)) (node (node (lf 12550627475) (lf 8855121781696298680336) (lf 12550627475) (lf 12550627475)) (node (lf 15503777927) (lf 9298239993616737894484) (lf 15503777927) (lf 15503777927)) (lf 16846266603) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 8855301930079440338968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 1212436) (lf 64327135158293) (lf 64327135158293)) (lf 9224480056519836713138)) (node (node (lf 10537279629) (lf 1116999920441557020) (lf 10537279629) (lf 10537279629)) (node (lf 129753983303844) (lf 8855256902879259574312) (lf 129753983303844) (lf 129753983303844)) (node (lf 6241869909) (lf 93469628776486) (lf 6241869909) (lf 6241869909)) (lf 16846315707)) (node (node (lf 86321931657349) (lf 1135014320964337722) (lf 86321931657349) (lf 86321931657349)) (node (lf 137451504287898) (lf 8043735274921919152174) (lf 137451504287898) (lf 137451504287898)) (node (lf 15369543845) (lf 134154512400466) (lf 15369543845) (lf 15369543845)) (lf 3293449)) (node (node (lf 121506572230797) (lf 6862945479326081286160) (lf 121506572230797) (lf 121506572230797)) (node (lf 15772278987) (lf 90169080578056) (lf 15772278987) (lf 15772278987)) (lf 13429788193594314407980) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 927848735286345744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 6862963500321660567580) (lf 1384489) (lf 1384489)) (node (lf 16443416773) (lf 8117450179329202356244) (lf 16443416773) (lf 16443416773)) (lf 16980582645)) (node (node (lf 11745222795) (lf 1116985077504344104) (lf 11745222795) (lf 11745222795)) (node (lf 130853629116558) (lf 9298086847040151207976) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103053766813) (lf 9002893906963499352106) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719069)) (node (node (lf 10268893319) (lf 1080977173353726030) (lf 10268893319) (lf 10268893319)) (node (lf 1581216) (lf 8043735281518988918842) (lf 1581216) (lf 1581216)) (node (lf 15503777959) (lf 9003056050843736145988) (lf 15503777959) (lf 15503777959)) (lf 3359007)) (node (node (lf 1319067) (lf 9150359758868735950864) (lf 1319067) (lf 1319067)) (node (lf 129757137682628) (lf 115457848393736) (lf 129757137682628) (lf 129757137682628)) (lf 139104127590573) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 1237135) (lf 7084369458605781860368) (lf 1237135) (lf 1237135)) (node (lf 129757137633420) (lf 9002893888271801679880) (lf 129757137633420) (lf 129757137633420)) (lf 7584211023)) (node (node (lf 92919001325703) (lf 1080971122617221136) (lf 92919001325703) (lf 92919001325703)) (node (lf 1333122667058085924) (lf 8043555121041219354652) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 65426781003847) (lf 9002920916466635718676) (lf 65426781003847) (lf 65426781003847)) (lf 16980549845)) (node (node (lf 7600842263877932630150) (lf 837764099630121004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 9150548923247225389096) (lf 12550856883) (lf 12550856883)) (node (lf 1135028616763703452) (lf 1458226) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1153060609606975708)) (node (node (lf 12282159239) (lf 963886881576763476) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 9298276008120105762874) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 8707854103567829532742) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 8855391997673941401616) (lf 10805780625) (lf 10805780625)) (node (lf 647185) (lf 91268860657676) (lf 647185) (lf 647185)) (lf 7584211049)) (node (node (lf 5033517067) (lf 963877532842246168) (lf 5033517067) (lf 5033517067)) (node (lf 129204361732267) (lf 9150449837458353291292) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761433) (lf 111061680865316) (lf 1761433) (lf 1761433)) (lf 16577781943)) (node (node (lf 3422724115) (lf 927848737299611694) (lf 3422724115) (lf 3422724115)) (node (lf 16376021156) (lf 7600923344060025405484) (lf 16376021156) (lf 16376021156)) (node (lf 1892515) (lf 127556503011396) (lf 1892515) (lf 1892515)) (lf 140754267586798)) (node (node (lf 10805780617) (lf 1135043456478969976) (lf 10805780617) (lf 10805780617)) (node (lf 1876165) (lf 8855392031758801862734) (lf 1876165) (lf 1876165)) (lf 136905372803241) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 6862963498122637312024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056162730178) (lf 120955675049996) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8255332403)) (node (node (lf 9887652997285959254020) (lf 864780749122306076) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234859) (lf 6862963506918730334248) (lf 7315234859) (lf 7315234859)) (node (lf 121510733439131) (lf 7748542328248197529636) (lf 121510733439131) (lf 121510733439131)) (lf 1153058410315284712)) (node (node (lf 46731190542357) (lf 1135007172595253302) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252212596886) (lf 8855419034664868462636) (lf 135252212596886) (lf 135252212596886)) (node (lf 7852564549) (lf 129757942218856) (lf 7852564549) (lf 7852564549)) (lf 17248952513)) (node (node (lf 8043618171440365453450) (lf 6715317483540607893520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1908935) (lf 76974940848136) (lf 1908935) (lf 1908935)) (lf 16846250187) (lf 3178821))) (node (node (node (lf 10134560903) (lf 878285499884830736) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 9298140881439586730008) (lf 127005875314855) (lf 127005875314855)) (node (lf 12544308438262509879364) (lf 129752305074196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 66528306045013)) (node (node (lf 11611119757) (lf 878297596123529256) (lf 11611119757) (lf 11611119757)) (node (lf 25841409253391) (lf 8855274917277769089064) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 127554489745446) (lf 68725718605853) (lf 68725718605853)) (lf 2072701)) (node (node (lf 10537312389) (lf 981891934036115520) (lf 10537312389) (lf 10537312389)) (node (lf 8389140539) (lf 7600923349557583544374) (lf 8389140539) (lf 8389140539)) (node (lf 7047274567) (lf 7748524331441874059332) (lf 7047274567) (lf 7047274567)) (lf 3326221)) (node (node (lf 720662262378037388) (lf 8855193839290336739344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 1114120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507057873069) (lf 3162451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 9297996761853464100880) (lf 2214830097) (lf 2214830097)) (node (lf 7449731143) (lf 9002956938666584981512) (lf 7449731143) (lf 7449731143)) (lf 7449731119)) (node (node (lf 92919001325701) (lf 878287699444989976) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 7822203199355556839452) (lf 128104447385737) (lf 128104447385737)) (node (lf 1540295949585891350) (lf 91270471270436) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8121147507)) (node (node (lf 2214731785) (lf 954870334929666092) (lf 2214731785) (lf 2214731785)) (node (lf 16308986035) (lf 9298275998224501112872) (lf 16308986035) (lf 16308986035)) (node (lf 876647) (lf 1605700) (lf 876647) (lf 876647)) (lf 1056891)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 9003002010946742485066) (lf 136905372803303) (lf 136905372803303)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 8707628891700623392780) (lf 1728595) (lf 1728595)) (lf 141303419347177)) (node (node (lf 13624254603) (lf 1134996726496591896) (lf 13624254603) (lf 13624254603)) (node (lf 129205167055019) (lf 9298086840443081441308) (lf 129205167055019) (lf 129205167055019)) (node (lf 2039961) (lf 129753378816036) (lf 2039961) (lf 2039961)) (lf 13872528070710259515496)) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 10403094675) (lf 10403094675)) (node (lf 16375906452) (lf 9150449846254446313516) (lf 16375906452) (lf 16375906452)) (node (lf 1990851) (lf 129755660517446) (lf 1990851) (lf 1990851)) (lf 8658067521)) (node (node (lf 6107144219) (lf 6420151563962208682000) (lf 6107144219) (lf 6107144219)) (node (lf 12027736546106338197510) (lf 9298239990318203011150) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1925227) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 15369314469) (lf 8855211858086892765208) (lf 15369314469) (lf 15369314469)) (node (lf 8929206034056095482002) (lf 90169885884436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16443662547)) (node (node (lf 9731940491) (lf 954852741669879836) (lf 9731940491) (lf 9731940491)) (node (lf 59926403915789) (lf 7895981175048344272936) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410684874907) (lf 8560235096289913225252) (lf 120410684874907) (lf 120410684874907)) (lf 8255332443)) (node (node (lf 10182981046450943836164) (lf 927848738104918074) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840811) (lf 9298276000423524368428) (lf 3959840811) (lf 3959840811)) (node (lf 16443580645) (lf 9002956961756329164850) (lf 16443580645) (lf 16443580645)) (lf 3219847)) (node (node (lf 1946329101) (lf 7822122127965194256400) (lf 1946329101) (lf 1946329101)) (node (lf 1908873) (lf 81372987424776) (lf 1908873) (lf 1908873)) (lf 1941613) (lf 3293509))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 127005338427527) (lf 7084306414808068325404) (lf 127005338427527) (lf 127005338427527)) (node (lf 16443416787) (lf 107762072190996) (lf 16443416787) (lf 16443416787)) (lf 139104933028083)) (node (node (lf 3154255887) (lf 878307491728326696) (lf 3154255887) (lf 3154255887)) (node (lf 1360147563759845390) (lf 8043645199630836695080) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 68725718556701) (lf 1392682) (lf 68725718556701) (lf 68725718556701)) (lf 8389566557)) (node (node (lf 7822122132367603810436) (lf 1135012670153392192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362444829) (lf 8855401025763917086774) (lf 4362444829) (lf 4362444829)) (node (lf 16577798375) (lf 7748542345840383574084) (lf 16577798375) (lf 16577798375)) (lf 3277077)) (node (node (lf 990878240020267148) (lf 6862963493724590800912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906611403) (lf 115457848393736) (lf 15906611403) (lf 15906611403)) (lf 139104396091621) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 4362346521) (lf 8043645186436697161744) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 81373255860236) (lf 131405532717255) (lf 131405532717255)) (lf 16175194287)) (node (node (lf 10268844169) (lf 878297595049787416) (lf 10268844169) (lf 10268844169)) (node (lf 1044928033423917192) (lf 7822257242551085383708) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134423) (lf 7748398213060121411620) (lf 14430134423) (lf 14430134423)) (lf 7986667575)) (node (node (lf 720655664502898824) (lf 1116987276527599660) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 7822239236948668891180) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892581) (lf 1802332) (lf 1892581) (lf 1892581)) (lf 974959)) (node (node (lf 1261025489527685128) (lf 1117010368419266646) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (lf 136904835915945) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 102158438020455122562727954) (lf 108861046964236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 140753663541484)) (node (node (lf 13624369291) (lf 774708756574732316) (lf 13624369291) (lf 13624369291)) (node (lf 8633859947400709554314) (lf 9150539909450900865052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 67626206978131) (lf 115459727441956) (lf 67626206978131) (lf 67626206978131)) (lf 1693423836756607080)) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759362289686) (lf 9298086849239174463532) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1876069) (lf 129755928952906) (lf 1876069) (lf 1876069)) (lf 1056881)) (node (node (lf 10537361547) (lf 7600743184681767469072) (lf 10537361547) (lf 10537361547)) (node (lf 13893165191) (lf 9150566961834990714964) (lf 13893165191) (lf 13893165191)) (lf 8255266891) (lf 3277117))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8855274908481676066840) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 93468420816916) (lf 51132995624981) (lf 51132995624981)) (lf 16846315731)) (node (node (lf 95117487743109) (lf 981891931620196380) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 9297933724652820332584) (lf 130303739125901) (lf 130303739125901)) (node (lf 1126020867820175514) (lf 9003001990056021557284) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 16980599003)) (node (node (lf 10537312403) (lf 1080971125435793466) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 8855301942174068244526) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676901) (lf 134153572876356) (lf 15906676901) (lf 15906676901)) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 9297861653864642740240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328513094792527882) (lf 7748299118475156291592) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13429788193594314408036) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 9150341751067296202780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470319253) (lf 7305793440084505690132) (lf 134704470319253) (lf 134704470319253)) (lf 16443662549)) (node (node (lf 9731956871) (lf 981891932425502760) (lf 9731956871) (lf 9731956871)) (node (lf 96218677297294) (lf 7822347321140702724136) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510733455517) (lf 127554758180906) (lf 121510733455517) (lf 121510733455517)) (lf 139105067245789)) (node (node (lf 5838675991) (lf 963883583041880142) (lf 5838675991) (lf 5838675991)) (node (lf 1423205655862673436) (lf 9150449853951027707962) (lf 1423205655862673436) (lf 1423205655862673436)) (node (lf 16040911015) (lf 9002956971651933814852) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 221199) (lf 7895981161854204739600) (lf 221199) (lf 221199)) (node (lf 14832672909) (lf 134149546344456) (lf 14832672909) (lf 14832672909)) (lf 139104396091565) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 532513) (lf 7822347307946563190800) (lf 532513) (lf 532513)) (node (lf 130855776895118) (lf 7231862344203410636812) (lf 130855776895118) (lf 130855776895118)) (lf 16040911023)) (node (node (lf 1138699) (lf 878307490654584856) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 7600923335263932383260) (lf 32438747504683) (lf 32438747504683)) (node (lf 1108003719927611542) (lf 97867541135396) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712130743)) (node (node (lf 87970662170760) (lf 878301994572759086) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443138213) (lf 7822257251347178405932) (lf 16443138213) (lf 16443138213)) (node (lf 1876131) (lf 108864805060676) (lf 1876131) (lf 1876131)) (lf 2105583)) (node (node (lf 10268893321) (lf 1135026965952036954) (lf 10268893321) (lf 10268893321)) (node (lf 1459221259480481796) (lf 9150666030031676768320) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712016101) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 9297861658262689251352) (lf 1351717) (lf 1351717)) (node (lf 133605361377491) (lf 127552744914956) (lf 133605361377491) (lf 133605361377491)) (lf 7852679251)) (node (node (lf 24740957921293) (lf 819744752848519196) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020251173) (lf 9298239962830412316700) (lf 3020251173) (lf 3020251173)) (node (lf 12765696388745191374874) (lf 8560172045895129923620) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141303956283625)) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 9150539918246993887276) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258149) (lf 134154512400466) (lf 7047258149) (lf 7047258149)) (lf 17249050865)) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 9298239996915272777818) (lf 127008023109831) (lf 127008023109831)) (lf 15906726091) (lf 3473729))) (node (node (node (lf 2617319431) (lf 107212852977692) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 9298023787849274884120) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045637) (lf 107762072190996) (lf 64327672045637) (lf 64327672045637)) (lf 2007157)) (node (node (lf 11611021453) (lf 1134996726765027356) (lf 11611021453) (lf 11611021453)) (node (lf 129753983303820) (lf 9150404808059149271080) (lf 129753983303820) (lf 129753983303820)) (node (lf 8389369947) (lf 1359910) (lf 8389369947) (lf 8389369947)) (lf 16846250203)) (node (node (lf 10537345173) (lf 927847087293972544) (lf 10537345173) (lf 10537345173)) (node (lf 137451504222362) (lf 8855392014166615818286) (lf 137451504222362) (lf 137451504222362)) (node (lf 9003074085041038983332) (lf 129757136912476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326217)) (node (node (lf 88521223348365) (lf 7084306408210998558736) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893197963) (lf 7231862342004387381256) (lf 13893197963) (lf 13893197963)) (lf 13429788191944845590572) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 954870333050617872) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 7084324429206577840156) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295802005) (lf 9002893894868871446548) (lf 14295802005) (lf 14295802005)) (lf 16712114405)) (node (node (lf 13892706443) (lf 1134999476013858856) (lf 13892706443) (lf 13892706443)) (node (lf 1071952929991475342) (lf 8855392010868080934952) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16980353237) (lf 8117513241818613563434) (lf 16980353237) (lf 16980353237)) (lf 141304224653533)) (node (node (lf 12282175639) (lf 1117005970372755534) (lf 12282175639) (lf 12282175639)) (node (lf 2097345) (lf 8855392020763685584954) (lf 2097345) (lf 2097345)) (node (lf 9076870068535266164902) (lf 9003074065242245660740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408159)) (node (node (lf 1319063) (lf 9297933711458680799248) (lf 1319063) (lf 1319063)) (node (lf 120959836651660) (lf 120955406614536) (lf 120959836651660) (lf 120959836651660)) (lf 15906676909) (lf 3244381))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 87971266216078) (lf 7084387473004291375120) (lf 87971266216078) (lf 87971266216078)) (node (lf 1695823) (lf 7748542312855034740744) (lf 1695823) (lf 1695823)) (lf 7584210991)) (node (node (lf 10268778631) (lf 1116982327450206224) (lf 10268778631) (lf 10268778631)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834326425623) (lf 8117513229723985657876) (lf 47834326425623) (lf 47834326425623)) (lf 16443547861)) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8855419032465845207080) (lf 12282388627) (lf 12282388627)) (node (lf 193522637176864) (lf 120958225186866) (lf 193522637176864) (lf 193522637176864)) (lf 1153060609606910172)) (node (node (lf 14429642887) (lf 981901277938794580) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 7822347334334842257472) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 9003002008747719229510) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 12953329817) (lf 9150539902853831098384) (lf 12953329817) (lf 12953329817)) (node (lf 7583948817) (lf 93467883945996) (lf 7583948817) (lf 7583948817)) (lf 7584194665)) (node (node (lf 9597722763) (lf 981891931351760920) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 9298023790048298139676) (lf 102815948431499) (lf 102815948431499)) (node (lf 2040021) (lf 115459727441956) (lf 2040021) (lf 2040021)) (lf 16577650871)) (node (node (lf 5570207763) (lf 954870335063883822) (lf 5570207763) (lf 5570207763)) (node (lf 16376021140) (lf 7822284272944942678060) (lf 16376021140) (lf 16376021140)) (node (lf 1990891) (lf 129755526299716) (lf 1990891) (lf 1990891)) (lf 2105473)) (node (node (lf 720660063086346376) (lf 1135043458626453624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613957) (lf 9150539936938691559502) (lf 1613957) (lf 1613957)) (lf 16175145129) (lf 3227955))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 7084324427007554584600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043744303020015894674) (lf 127552744914956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7718199347)) (node (node (lf 9887652997286160605188) (lf 878307490923020316) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139083) (lf 8560199067492894195748) (lf 138003542139083) (lf 138003542139083)) (lf 2056315)) (node (node (lf 46731190509573) (lf 1135014320695902262) (lf 46731190509573) (lf 46731190509573)) (node (lf 135252212498582) (lf 9298140892434703007788) (lf 135252212498582) (lf 135252212498582)) (node (lf 7852564517) (lf 134155988795496) (lf 7852564517) (lf 7852564517)) (lf 1157563659344281792)) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 7231754255613330292744) (lf 1630345) (lf 1630345)) (lf 16846250155) (lf 3195205))) (node (node (node (lf 11208302727) (lf 734172510832263184) (lf 11208302727) (lf 11208302727)) (node (lf 127004935774343) (lf 9298239960631389061144) (lf 127004935774343) (lf 127004935774343)) (node (lf 12544308438262509879316) (lf 134150351650836) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13724918087124272316500)) (node (node (lf 6346382602072256233604) (lf 878301994170105896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 9150422822457658785832) (lf 61026049777679) (lf 61026049777679)) (node (lf 8389369941) (lf 129753513033766) (lf 8389369941) (lf 8389369941)) (lf 8389615725)) (node (node (lf 117108525670533) (lf 1080969474624847936) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959791645) (lf 7822284278442500816950) (lf 3959791645) (lf 3959791645)) (node (lf 7047274535) (lf 8117459212916736180292) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 9150341744470226436112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14832722117) (lf 107761266884616) (lf 14832722117) (lf 14832722117)) (lf 16980484331) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 7600923328666862616592) (lf 4362346525) (lf 4362346525)) (node (lf 5302181903) (lf 8707854069482969071624) (lf 5302181903) (lf 5302181903)) (lf 16175194347)) (node (node (lf 10268778629) (lf 878294296514854936) (lf 10268778629) (lf 10268778629)) (node (lf 92919873962120) (lf 7822239228152575868956) (lf 92919873962120) (lf 92919873962120)) (node (lf 1540295949585793046) (lf 7305658340891777351716) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 8121147495)) (node (node (lf 10035172900632860393480) (lf 963877534184423468) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16308920467) (lf 7822203208151649861676) (lf 16308920467) (lf 16308920467)) (node (lf 942183) (lf 1622086) (lf 942183) (lf 942183)) (lf 1056887)) (node (node (lf 10330320810210796666888) (lf 1135023667417153620) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 8043735284817523802176) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 9003002015344788996178) (lf 16175145191) (lf 16175145191)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 9002776796880513089548) (lf 50033618231379) (lf 50033618231379)) (lf 1153054011731837160)) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 7896161312436369653788) (lf 129205167022219) (lf 129205167022219)) (node (lf 136353804877976) (lf 134151425392676) (lf 136353804877976) (lf 136353804877976)) (lf 1693423836756623476)) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9298023798844391161900) (lf 1499191) (lf 1499191)) (node (lf 1990819) (lf 134153707094086) (lf 1990819) (lf 1990819)) (lf 8658034801)) (node (node (lf 3959644171) (lf 6715299469142098378768) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504384708614) (lf 8855401042256591503444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7315742795) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 9297933715856727310360) (lf 11611185285) (lf 11611185285)) (node (lf 1744981) (lf 7231862348601457147924) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 95118293049483) (lf 954870333855924252) (lf 95118293049483) (lf 95118293049483)) (node (lf 7315234829) (lf 8043555127638289121320) (lf 7315234829) (lf 7315234829)) (node (lf 1126020867820241098) (lf 9002956954059747770404) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8255135803)) (node (node (lf 10182981046451145187332) (lf 954870335869190202) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 7822239238048180518958) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 9003001997752602951730) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 51129237020685) (lf 8043483056850111528976) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556637982856) (lf 7231790284410349322248) (lf 127556637982856) (lf 127556637982856)) (lf 62129722712109) (lf 3342661))) (node (node (node (lf 11208417415) (lf 878301992559493136) (lf 11208417415) (lf 11208417415)) (node (lf 127005875298439) (lf 7822176177757792567324) (lf 127005875298439) (lf 127005875298439)) (node (lf 14295916693) (lf 115458653700116) (lf 14295916693) (lf 14295916693)) (lf 16712114419)) (node (node (lf 5301739535) (lf 927848736896958504) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 8855301938875533361192) (lf 96218744414351) (lf 96218744414351)) (node (lf 12839492372788973043740) (lf 107763548586026) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389501021)) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 8389140525) (lf 7600923351756606799930) (lf 8389140525) (lf 8389140525)) (node (lf 15638257863) (lf 8117477227315245695044) (lf 15638257863) (lf 15638257863)) (lf 3293461)) (node (node (lf 990879889489035404) (lf 7084324422609508073488) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14832722061) (lf 120955406614536) (lf 14832722061) (lf 14832722061)) (lf 16175177957) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 270361) (lf 8855301925681393827856) (lf 270361) (lf 270361)) (node (lf 113813078204559) (lf 6272631652368769122316) (lf 113813078204559) (lf 113813078204559)) (lf 16040943823)) (node (node (lf 11342585993) (lf 878301993096364056) (lf 11342585993) (lf 11342585993)) (node (lf 127554691580040) (lf 8855274910680699322396) (lf 127554691580040) (lf 127554691580040)) (node (lf 16577650887) (lf 8117333094534983532580) (lf 16577650887) (lf 16577650887)) (lf 16712130803)) (node (node (lf 720655664502898824) (lf 1116999921515298860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 8855256905078282829868) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925349) (lf 1900648) (lf 1925349) (lf 1925349)) (lf 1720445434587955310)) (node (node (lf 1261025489527668744) (lf 1135024766928781398) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1613893) (lf 8855401031261475225664) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 7822122132363240767512) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 111060070252556) (lf 120410953392339) (lf 120410953392339)) (lf 140753663541480)) (node (node (lf 13624500363) (lf 878296495806578716) (lf 13624500363) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 9298113862040845713436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 67626072694859) (lf 120957285662756) (lf 67626072694859) (lf 67626072694859)) (lf 136905775554793)) (node (node (lf 12013756563) (lf 878307492667850806) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362191382) (lf 7896161321232462676012) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7315726437) (lf 134153975529546) (lf 7315726437) (lf 7315726437)) (lf 8657969217)) (node (node (lf 12550643867) (lf 7822104113566684741648) (lf 12550643867) (lf 12550643867)) (node (lf 15503909063) (lf 9298140914424935563348) (lf 15503909063) (lf 15503909063)) (lf 7181262891) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 9297996766251510611992) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 8117333085738890510356) (lf 64327135158341) (lf 64327135158341)) (lf 16846315699)) (node (node (lf 9731940485) (lf 1080953531236483100) (lf 9731940485) (lf 9731940485)) (node (lf 130303739076749) (lf 7822203205952626606120) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126020317460381850) (lf 8707908128071660404772) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16980598971)) (node (node (lf 117108525670547) (lf 1116999922454822970) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816283967642) (lf 7822347324439237607470) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443547845) (lf 120959567364166) (lf 16443547845) (lf 16443547845)) (lf 3211529)) (node (node (lf 86322065875085) (lf 6346436645261274316816) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 8117233999950018412552) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 110016824881924623630630956) (lf 3293511))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 9297915703657241051164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16443482325) (lf 7453367392674450538516) (lf 16443482325) (lf 16443482325)) (lf 139104933028069)) (node (node (lf 11745239183) (lf 1080956280485314600) (lf 11745239183) (lf 11745239183)) (node (lf 130853629149350) (lf 8855364989270316662824) (lf 130853629149350) (lf 130853629149350)) (node (lf 16980353243) (lf 129753781469226) (lf 16980353243) (lf 16980353243)) (lf 139105067180253)) (node (node (lf 5838921751) (lf 981897981551394894) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 9003002007648207601732) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 188431) (lf 8043555114444149587984) (lf 188431) (lf 188431)) (node (lf 15906414733) (lf 108860778528776) (lf 15906414733) (lf 15906414733)) (lf 16175177901) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 9150512881256066826256) (lf 10805813401) (lf 10805813401)) (node (lf 130855776862350) (lf 7748371178268217606156) (lf 130855776862350) (lf 130855776862350)) (lf 16040714415)) (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 7822284264148849655836) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761493) (lf 1343524) (lf 1761493) (lf 1761493)) (lf 16577880279)) (node (node (lf 87970662154376) (lf 837765199141748782) (lf 87970662154376) (lf 87970662154376)) (node (lf 16443138197) (lf 8855274919476792344620) (lf 16443138197) (lf 16443138197)) (node (lf 1925351) (lf 111063828348996) (lf 1925351) (lf 1925351)) (lf 2056439)) (node (node (lf 88520954912905) (lf 1117024659922944112) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940565910645915652) (lf 9298239982621621616704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835899561) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 6346436649659320827928) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410953375891) (lf 129751768203276) (lf 120410953375891) (lf 120410953375891)) (lf 7852679219)) (node (node (lf 9887580933094851559428) (lf 878301993364799516) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 9298275991627431346204) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765696388745191309338) (lf 8707745998485074772004) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249018101)) (node (node (lf 1220629) (lf 981891933365026870) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9298113870836938735660) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 127558113624156) (lf 7852630117) (lf 7852630117)) (lf 17249050817)) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 5460866824533992112136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726059) (lf 3506497))) (node (node (node (lf 4764803079) (lf 107214061027363) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 8855364980474223640600) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995510293) (lf 115458653700116) (lf 51132995510293) (lf 51132995510293)) (lf 68727597867123)) (node (node (lf 95118293049477) (lf 1135014318951071772) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 7084387486198430908456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241869853) (lf 107763280150566) (lf 6241869853) (lf 6241869853)) (lf 16846250171)) (node (node (lf 117108525703317) (lf 927848738507571264) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126002723126591642) (lf 9150539919346505515054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 134155183489116) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 121506840682645) (lf 7600815242275805528080) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772377291) (lf 91268592222216) (lf 15772377291) (lf 15772377291)) (lf 13429788193594314358828) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 963877532305375248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 7600833263271384809500) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416725) (lf 7748524305053594992660) (lf 16443416725) (lf 16443416725)) (lf 16712114389)) (node (node (lf 11745222791) (lf 1135014319756378152) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 9150539916047970631720) (lf 1466419) (lf 1466419)) (node (lf 14832803997) (lf 9002956957358282653738) (lf 14832803997) (lf 14832803997)) (lf 139104664527069)) (node (node (lf 14429659287) (lf 1135020368882270286) (lf 14429659287) (lf 14429659287)) (node (lf 17181450400) (lf 9298113878533520130106) (lf 17181450400) (lf 17181450400)) (node (lf 1908841) (lf 7748542346939895201862) (lf 1908841) (lf 1908841)) (lf 3440927)) (node (node (lf 1319055) (lf 7084333429808762830864) (lf 1319055) (lf 1319055)) (node (lf 129755929673868) (lf 127552476479496) (lf 129755929673868) (lf 129755929673868)) (lf 16980484269) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p33933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac215ac23905690ace11c82b287cb0e4c1f24445872a111213bc23704ed09ce11b827284f308dc13c42b784720ada226c3950899111e1ca844684e308dc138431984760c6215cc23905710efe1c883be88970e542254e8b87223b3a744c5551d15396e11c8e5a8a6314c47444ef78446390277ac6150c6d3bce08e806b04e93bc60c88eef900a1dd641f87749ddb09c413b857505f13bae17a80ff01ee026a3bec77d03f13ba601f839e9dcf0534608cc11073d1e5641f87948fe7202c3f947ad907e1eb2772c06b040d3b8e30a86309dc30a841ab4edf80f22f9276ec22502393b6e0db81e49db3199c1cf8ed78f9a20d276ac1251d2d3b4e11183809da301ac76582749d9f01cc2bd83be9d9b08ec36b86d106313b2e07f80fb00550e7e1c3839e9d93005c28d82529d8f148c00f82749d8b1a74761c17d06893b0639c85069d7f31840e68c3a88930e542244ebd81ee371275dc2350ae238cc00782769d73116c6b94eb78e623ad421787f50fee214c42688010fde141c0f8848c9d6b06c43678eb3885e12f2758c225034d3abe36b83589d5b184430785329d5705f41a04ea9842213a4753c7310a0e1ab4752c805107b20fc41e4ea3842213a42834ea197222e5c2178b989d3f15c42d54e9d80ce011404d4c0b8ab6302a74dc11f0f893a666458d7708b2363a74bc387007e052c608839e889319642244b2196422a9454c836115113a560da80cf03c93a4e39e85f50e053a466948c671d1f116469e444982761122746c1ad085e12ea737c3930b9214ca590ce6f165a0d8c5904e8b809a0b5c1294e898a46007c13b4e8783f608040d34e85808e019c04d479f8f6e1e7a741ce71043e08040f44e818262112a73fc017003e026a73ece751ced39ee022816d1cf3006c04d4e7780ce09da73ac5790aea1c92739c2a106b10c0611983009ce3087c0d34e6f86ce0db45ba4e6d859e3062735c39502621122734c6d706b5384639e8e109ccf0e54224481d903a1d6e3ff875a9ccb34bc2048d369ad735ac2048d709cc708dc2b8827286ff089c1bf4e618442140c72e4e5f8dae0d7272ec1b703d5396e2e480b7056d396611080d90235395e111837a9cab309c1628c3e9ca714ec2c34e5185ee393e30e86190a650e6e1c3839a9c9b08c404f829e8f2f0b1c3cb4e4b97ca042c6184751871616dc3a88e498462029414f43a18a820e823cbc5410b620e1c118809f00760a7c3cb83a08f9b1ffc3e6476f8ffe1dba707c387039e377c7078c118f9e1dc63db8770981701541294c039816304422b8c029c8f147c29086e29b5715ec6d54e458a9615c47134e438e7e1c1a720c73f070138fe11483809c7b0e1c2a0839c9c77027c6fd4db18a7e36c23d2ce270e761c9208fc8450f49046608f81ff023138e607c811699d733ac13e8cb29c6f04ec2264e35806a0e7403d87578eae1f1a719c54f04a538c601a839c9c5f0e440368103077d0c560158daf062a0d12716c54f1c570b44714c04d04a51e8642987a08ef321343bc4e278da61b442994e258452388e07b811c84a708d41294275846e09d26d5c2371b550e0e3a183829c430e44114811d00da03e41df4e1f835a12fa64bc103192d387636c843909a5386e07b81189c331efc404c80b1011385e10e83789c2b012c6db802a9c271b7c708c60f0e4907be370872483db07b40fd81ee9bef144c6fb85dc9c1f118c092814c9c1b14f41224e0b8ad201841d74e09848601f4703c7870eaf211c3ab4e058c2a18d2701c2cb048d380641087889bff1fb442987729bfb0a0c1214dfb805e042c0604df98e961f126fbc81f108a203a6f2c22d007237926fac6271be716bc2ec4df1825e00aa6f7c5b1058e17626f6c0e703ae07741034deb873a37a62ee8de78f92208641c88209bc31bac33447979bc21e5a3a7c74f106619a26f2c2cd048d378e353818906891f6e3ed8de1908a1f126efc545007e118c1d04ddd8c5a18ac3924ddb88b6049c0a64dd9842207e4283877b10a620023b6c78b10521db26ebc7db108a1d7a6eac6b70d7a1c926e9c1750d2237460ca86b31b9f1ddc40588409b9b184c31a4dcb83fe07f417d8dc98e460d1a6e3c5bf0a66009415b4dc58c2a0bea6e1c1730d260cdc35987ab10a620ea6e0c533056e36fe36d830d06b518e605580e68bbf1aec36187248bb7177c28585da8c6718cc38e86389b7b16bc2ee4dbb8dbe0d626dcc50d0b0936de096812b040d325e30f841c8f3b187c210470b858a325a384c7090e321c2a003c00700061e726dac17d034d1f5e3c987ff0fad1e9e3d387968fa321143ed474b8e961f4240bc7d1108a205a6d9c8450f2d1f4e3e987dc9b631bac2ee47e78e9e1f9a40cc00700021f7e2b283ac8e9b1d3440c47d38e9a1f4a3cec5af07a91d461ea87510f391e9e422881e8ea31d443ef4791908a1e423ccc7a710721e623b3c82d0ecd061e0c18187005536be0c28181005505ee0bd8179005536b631a854b0c6d36ae03982769b530f6420e4da7984e0b3467b4da5983232b41638c909b4707f410081ea9b4307640ef82069b3f07fc10181ea9ab711742288d5a848708b41214d9d846e148418982789b371c646ccc1b706b5304e035806f040d2efe6cc8bbf005e00cc6094bbf9b322f2401c8bbe9b3300c401b803d1781365e16782c5184d365616282cb1921) (ReplayFast.packedGroup 6 0x34464b8ff71f123ffc5ce900914593ffe2148fff143137067ac8ff11b823fee7fd8b489b8337047ac8ef71fe24004802842920122e72805c429133d402621483611701401e070816503d937c60ff8d9f03d203846f85005876617e42f383910dae06dc7348f8904763fdc8028532a00317e41c885e70766221c2998e272002401628180fd07ba107433990038e3a1c12800cef714323fdc7c48fff86c2282a6e0c5f90bce0e447f88fdf0c3e040c64b8f05036e0bec1ee82611b813ff60558ff69ff710a44fd4ff9812e04727fbc5bf05693fd636784be9ec313dc7b04ff38a061c1a7f8c5ff01ca3cfe12482e09e6306dc7344f0f9fba070c79f835c88730e8c27e86d507b23c8478784cf07f6080c21c85e71e62106a7f7c0ff04d20bea7f6c04301cd096e02e825a9fc7187c7f14feb8eee1eba72ec0e51cb9055e0d9815703cd1c5e3d887169fd311342404fe79d960bea7f2c395072613427f1c10305f53f860db81e89fbf325c72d8f049fbb0f840e084d49fb70f6438c871d1fb31354101841c9faf0e047eac71b0e3a3f227e9c04b0c713f4602580e69f9f0a8c17c4fcd835a12f27e5c20309a93f1e12e82f705ea1c8c7e34fc984ba0bec7e3c205068d3f161508f0582063c127e1c0c11f831d943e74fbf8e9a1f1a7dec1ed1b3e07ac7de81169c73036c71c4fbd808a020c7c84fbb8dbe0aa41ae4fb9808a3bb40154fb79dda026a7dac3d907f93ece101811c9f631dd43dd83789f5f172420e4f218daa3c827d6c5f50c693eae1da841a9f0f08440a28f871d453ea60e1835a9e7f0ad415885c91e7d3e9e28b82b49f4b1fc44024fa3876a107a7d0c6d3056d3e7e72d83fa9f3b05140ea4f9b8fee200a7ccc42f09713e5e7aa839e9ed71cf42fa8e049ed33dac150838103f607fc7b44f9584d20c440154f938e8a38fa7c8c1b3036a00aa7c7c1bb040d3e360b981949f1708a47204f89836e397a7c3ceef032d3e1638d871f0e0d3e0e3b288269f031a7c3924f7f8db60d6c7bec6530e493dee1118f798e8a0e027bbc60d05d53dd62c38f738e9a1e1a7b8c71d05f53dbe36f835c9edb1cfc1bf4f6b85421c6438e835d04063d027b4cf411ecf1c841ae4f658b7e0aca0adc7450c6d05460ad815100553c3639e8f0c9ec7036c79c4f618daa3d7e0dc8f209ebb3bbc0ca416781c2059c0f34f5b85ea0bec30c82b69eb317cc79d4f578a9201041cc82451eab1e3c3e74f53840a069a7a8cdaf068d3d3e37084d681ab05140c840cb81aa032c0154f4d8d2a3d2e0bb848e9e9317dc3194f458db63d127a3c0f502393d160dd831706bd3d0e07b8f4185420be279fc1c309a91df63bc877c9e7b17dc79dc5a70c653ce604b81189c6b169c71a4f3781f2047225fc1b1097d3cd60be83469e67025476e4f31876614ca797c06704e937e66fc83ac9e5b15c413a4f2b82ea0652794c1b909a93c9e10181169e4b06b42728f238d9212fa790c3d909a93c7e70085dc9e27036c1108f129e3b0f6464b4f1b81b6046a78cc1c30dc2135278bc3b108353c5606e811a9e2703e408d4f1181ee0be2787c5f90d021c02786c5f31b993b5e07b8f068cd73b5c335482f8f8220ba785c7770f7d3c260d686c91d653c1e30a82f89e0b187c17c4f038c1a0bb2780c6c90979214641988509dff20cc4014efd850232aa6f5c1751bd53bee06d81e68f030e743e687808f3f1e7c3c147979a3233b4686879718613be640888009ddb018c03282069db3152c2d54ed183f22052767c613083d3ade02180e71cfb006404d4e6d8a8a3b62289c8290a2539162a58e9e9c77184c3174e1f8d92387a71ac6130c6d38c66508545195d38463958e0f89d6141a706c1751bb137b630a82f69bd71dd40ca4dc1847237026e3c04b1bd9216e1c38dea90b308dc77648578d223ada42ac2371cf9214e1c38e34909b08dc768484b8e62141a423c2391b8d21162a38de0907f1b4c7084751814a1d4241cc2cb1cd920b611b8e4487430e1c1d0480b870e38c23ffc03f1c1d1fee1638e3a8fbf1d1431a438987121f7a3e1c22d1c1908fe116823e853f08c414f43ab87120eaa1d7c389075d096e117825a84b308bc12c43d587160f52122c22d048909061168240848f08b4123430384660c0a1cec38707390e661c3839888670e3421943ad87120eb23bfc7c30efd1f063e187c08f631f0c3d841f9901607e23dbc80b0ff51da640587688eef202c3bb400d8f6e00323c7c7b70f1d1d963db87648ebb1edc3ae47a98f6e1ea23b1c7ff0ec520ae416882a8fd720fc3f547f1907e1fc2419c84d10951fde42687f69023214c408475390a61d4a3fac8530fe91fb642987ec8f57214c3d54829905220ca3dac8290f691ff641c87fc8fc720e43f1476190721d823f0c8470fc1203e422880e8e9321143a447e5908a1f9238bc85b0e2d214642a8716902b216438b481390ae1c5a408c8510e2d144e4088512901f203c2894783902a144a3c0c8130a2507e63c081f88eff1e0c0fc477b8efe07e23a9c77b03f100363a9800c8e931d240064e03845a14fc70143d387160f4a1ebc38b07ad10d61c684349d8308747604ebb85123aea742c2871d0939de11b8e769cdf08e47374e6181b63982740c3951d01385e39c8e169c9316dc7244e378cb238da6efc3871bbd37962a18de49c170e2470542b18472)) (q (ReplayFast.packedGroup 6 0x134a89bc5c107c944d62dc854b0a6544ce27f84f9089501b60368206a263098c1a3512f844203d4103512d8ace0962895c0f9040d44a610a8190914b137c28348a39146229429951278c2e14ca892c64f0d11448e05582b6a2431c743908700a23f1d0c1bf511d8dae0c141ad820106813c5607c82291e2938e61108e389ff71cc47fd4af595ea108c57e511b8fda20ea869cba5084a289284ac4b321a6425288cc02107c9445e3e2839ea093412412251158f92175641085d4a2273a2c17d506d850641b2888c0ab05691f663ae87d8a21f3a2c14b4bbd977a2af23c1c1290c8e1e0a5bdc4b316f544362128b349f7f0b0c0e980c49ca73efc729510b8f9e1d948384bbd89be2ef2884c40900c1439687287c6a20f102440f87d12189441637285049bfb14f46fe51038b7e0ada880c21d0e720de45dace191d812ad65da84df156943fe1d483cea1fb16fc30050e58e9a160a82ac39b21ca1f3a163c2c720aa3f041d048138d5a20f4409406180c215a41d650fb8a0607a287cc21721ef1cc428390f59d4a1aca879c175042e1cac7788506a1e301743a4474f8e9e1f2a42dc54110b5121e1908702890b02dc2e483e48827121c242841308223b42877c01901cd43b61a28347061229961328532947328e426f84eb14c93dde0788f76a1d717cc31850e980f602fc3b08758a1cf04c422350e58ee2053271bc3951c6d438e30090e18b7a0ff2558cab709ba2ac286fc6e103860d72529c37106d6294a84dc5412135191632286cb0605437611b823505214006273866310963a943574a39a00228e286dc39921b33efc2c250d79f5e11b47334f2783f63c9a86ac06104b1434e2888434a0cb02842d79064a1a30b2412350cf8daa133a866c18d095d432e08580c6a193028406050c78372135a862c0a10b5e0f52845c56521151f5621a87d50711430e36b87028b0f15942c350c18e3e1c6c85fc6830e0540163539004978f00e40198bc6a17b0a9c0df8356a177130474050b980420ae278fcf1f048942be2a48041215d42de2a48f9780823e5a85ad06b102942ce0058302a1631524020839ca15f0aec7cb50ad8b621772421c7c110851e0e18187a90f0542ae10a8378a1531f041bc50a78e660de2852c3711645428e28b90a18a4e1a2284fc3cd0521426684c88250bb942762d885d8a1370e7c6f385d8a0a3010482850998f9a377a6f0c45b0c7a3782333c4570ccd425e1668242a12b028425983d6a12738042ec508b80be422a848c565211f189c2c2508d80fa20742c2508b88120eb240cc3f7079d1f4e20480070fa62062844c5650b09421e3e983d4a10b193473350838a4e0ae2840c035073e1d5c03e507f85c20b642df82b8a09f413c121479f8b6e1e7c724507d8f5a1dea83dc12f063141e66e78190a0ef13042224ed588c63b5283acfc120a941ce05582b8a0e3027c060506f8b9202dc15c506d80661f0a3f3c5b707a91f563f387d49eeb14f47ba87c29c0f381c121506b81e207e2834c57b00e609e2833c543048e38046de50658f0a1e343c487d10ec620841ea80c1084e1762830c549008241827cbcf97048d418e05080c4a0c3413c123505f8f5e1ddc0c8505d8c9a1a2282dc13b0cb20c622ebc8210bad416611f90530181415e7c180c4a0ab027c0624e4d869a16c472650538ec21e22828c245209f1e343e6839c8edb02ac15843af8aca017c1d7414b824e151c01e814b0eda0912826c5651ca510ce32381290865412e1238667209320a43c550478c7e199a822c64d1d01410e0338270a0831b2c408503f847208dc17b503d8882127281dc74506fd3df632b8f7ca07319341944fcf80563b2c7e7503785f20bec15282610a6540d60ff841ca06702c405383fea063036c11081eaa05f089c1bd502d9c0e0912815c57f079d40a60e186e109a5409e07980f50055409638e8c1305f5408e1d18480a0431a540bb8336870708a41c1501f82ea1a44246501d85fe19741954a498846292280dc4eb160140665f28d170506327a3d8c7b11019405e114837aa02b36bc01583070689404e185835a9c2b02ac11c8e14a02305cc3498336a01f40245a384df1515402626e84eb150940160c4849ca003137451e4fff842e06527fdc6910d5d3fc60d981e49f5f04e409a82069f4706dc1034f598202184c7d14df1836e0d726e0c1b907be13525c0c7190db61b7c6d68532945b2e9c2128a269417080c1d48417091610b4268416789fe059c0ab802a933f267c2148a2d1b823d647f88ffb143e2e046f88a0b1dee0d8450c4df19112221c28186d7036e39a438387090c9e1c7420f841d07660f6c34185329703267c7ac8a2d143e3fc47fd80fd020210a40ff82030a06221c4448b81141637c47344b8186c2390450c499f9eb228b450f8503133e26845c0820303fe03f40808d9f03d203840aa802a97033d645168a1f0a063fc47fd8dc11f5e101420083dd17020f048064faf9342267c06880e1170240341da802b03663f7c1858e6897033ebc7c48b8106c23bdc5ce4a2d9e2628b27d7c2b50c2e3eba6e0cdc114592eae06d8118945b3d647b18a1f943e28b42128baa943f10a42118a1e9b833d647f88ef71e2637042818ffb200240247ff900d2009402680690091739403630f8103083d40261b08b81200b3e246cf8ff7016e106a800cffb07e2) (q (ReplayFast.packedGroup 6 0xcca94dc491079d4a662b983bea4370e4c90d929781f2106a94ac0f500e938260198e08a52701bc93d529187221c8c147928d00e649ea947c21d0422085c51a528da2624052945c5c3057145f60fe917ca51303d40c28074803b007400c800f04c636bc03a5287973e2a8c1b58b7297372a9c26f8b9a9d2719cc7495285a2620c5290ec1fd24394a0e1248298a503037408c527f85ba0d6c15c456b8ad615d4149527d8a8245ca90dc523243549ee390871d24e149e605480a7040d49de02780e6a4eb170c15a5273879e12941df52719cea09e291bc17b246e00aa937c56b0aea0a5a936c21f02ba3a0c0f4808d010a06cc0da802b046a08ec191526b82ee495a934c3051cd2499e1008344a4cb00840b6526382da04c426b526182d2497e06d822122ae079a89ec47708d244f27d9c1fb1f6548860fe9220a4bb0f343195231a4621dca8bcd1791149496e07c8ff8a4b30fbc08c524b8386492a92bc4df035a376292ac0770329494e1ca9029133949463f987bea49f1ca41058145249b198c83c48518d922142925c4f11c3949260268638a48f0f2c1fd52458ce6490e390871d0e060fe43824d99861a3662920c6730cb548fe73f83ce866b0cd43d787ab10121ddc41d884b03221184357523d8e46062491e90050722393c11b823b069148f630c861d0e460e547eb8e4f046e0d22810cfd709393fae7f59020a477095c8104feb9fd63ffa91cc3f70c6548de0a981a6a46b08dc11a828ea46710f432d5231835a1d4a917c5210a4e188283cc1730d2641e2916c64f1cd148a628192289f530c347d4522b9c52094c0238118a45317cc8905227868a0d0c0c282748f3f0d643cf835aa44b06fc15a5223872a12720abc0db09fe046408d915702ae079c0229026a443081408d521f8be618ca90ec2050239486e2948620871b08cc1c64ff38e421c747f94eef9dde141a90cc2172001485e2dc8600a42b15cc1e75213836e4846182835aa41f13fc0f6520d812e0a5a905c23704760d0a904c5c322213a9675286b0a40f1c8438e84fd0e094816390871d0e05480e2b585aaa4031c7471f51278c36449a8ffc7290cc61aba8fecdcf225147ee12f8074a3f3012c0b651f7872212728fac3f902313f5e11d83950cb214ca6e5cfd704ba372a449c891112614ca48ac915122e14ca8f9c309068947c61848ec2a3df0c4c1ad51ed842e05147788ea28d6b08e411b91708d631ad438786b0a3d71a1438251e981320a628f3c105040d479610889c8a3c713dc26a51e180e60f3a8efc42d09ad477605782b49bff37fc7ff51db89fe101287fc07721fd47662cd91d0a3af166c3194ef39e5e3bca8eac1b909f213528e9c4fb1e5141e683c86aea3a317bc31951cf860a378a8e6cf2f0eae0f3a8e5c17709191f6601787d8a39310a421189f08fb3017c1d787d900f9471e38e87230d891c5e34a8717204147161108f1aa3871cac2738506a3833e1c55151bf885e12328dec3051cd146ee1008348a37305cc19a51b789aa133c0de8e66a36b1a4424751b382e60642289c5130cd146c674583cea35f0f3c2518e8a903b017c40e9088a35b36dc0c551ab81ae36ba8d4c34f040d469e1d88620a34b04dc1034dd18d2605cc6e851a3838606ec22551a18eb601f28cfc731032a373c357519d83120d1a827c041209d2f8e019804117c5175e2eb8788a1ab15a486a519b82ba3f42829c0390186414c121502d806601740cbd02d00f9064e0cb81f10325466623190b6a32f3a2c71782f4a32b279421189dea327093414c519180de09da8c7c0650939463627b87008eaf01cc13a40818eae02028c5c05d22e52e262128b88a313210c3594b6d82ea05cc5b651878d2640023aac75500f93cde1128f369da31a4c0b98ed0a1df003c87751859bce0e828c1c03510b546060188bdca2ff16c442d517d840a045240ec81d00f945ee02f9172a2f31b3c77c4f379e6e18828bbc02101cd45d627e8700818f1a4c35940c3818e000c0614b2395160d8c5915173806a45ca599c425166545ce03e8757101545c607b82f4a2df0bc4310516d81ee45ae110811ca17f1a4c3d590bea2d308840f2516796160dbc57750d9a1b20e728b2caf306e629b28b1cad514d20dc456350bf90761aba3cfc0b305691e0e390871d217d0e361c6878287170e2c3cf4fcfa07e3f3a81bce4f206d2e063908b809f2b08ec7ca43158a5a0c527dfc09f1f7d423e29b908ea2c300ec1ce50018e524002865c02f21953c3e3708f0ea26b15ac89a48a58422229284bc039212d457e01e82449dd314ec774515d80760e7a848c5372121456e2a08dbc9beb14dc6fa4e4d858a3932812c0ff20493c262718f089d1b138c74651418e62370a898c185226137f60198dfc978f01045e3503d8d3e40f26e0c4f91b813c8627b8f209ebf13e47af5045808e45027fec2d51ff911d623a9044a2b303e4767515783f6080c08d5155a2aa455c4ac836311b9455e1b28371118145564a4896d06d623128a9c53b10153e5e2a4845f1f2d45462a2839ea29f3d6c1584fbd84423ef28a6c3dd01fa106a8a5c56b0ada1c9221bc4f5086d0cd63498334a2930a8486f51478156029c17c4437886e44fa8a2c63322870fdc08c5141851a38ca89fc1b909a544f639187210cb63ab289cc6d9227144ee10081fd03cd44e60dc843d09f2) (ReplayFast.packedGroup 6 0x4142649d29115a130a664982bd059230a291ed23d22553a460e7814d001602fa335c545007e118c3354c6d9d2231b2611cc3d04fe308a982c55504a5400e3909002a6074c0c633845d18b94c0e230845f1a5148f634186730d0a48f425748278eca209c2ed411581ee0452980c57504e520be41792eaa5ff0c1475752fda00a12ba8b7c57522dd4bee5f28d1705023372616c2c918594be629e805f032d4bce2a79202a5bf1c8438e831d0e054a7e6d282c11b4d4a462118ac8905f20bc96f47e7814a1f9a922d2071655324e64982c31839326e5938a8106c62c7264acc9b1926115c64a524188ba11446064c6f98de046290dc42314fd29c626d8a70a3ef1174736466b8cd60e728ebcb3b08462cc2747c239046a0b6a66cc5a3243d31ce2a28cd898df03747474c6d98da31cc22b8c6e9d1f3a3c8fb848723ae38a40839291090e3a3c8fb8615046e3b1c8ba51f78be63a3e06e8e8ea39b049c22c8e969eb70cb497283249d1f3d6c390871d1d1e0fd43834e8f819a036c7ad92f3090e38a439092430cf6480c74791cd24123e2c7d98cf706ba2f7c8fb51cd879e0e446cac6b51b293a3e7728575079e3a3c8e651f7958e29a41b18ac499af150429d8cd6a34f14f42a185491af144ae2ba82749eb70fdc7ad8fb3243a047489580f7243647da7add24125e60fe41f883f70b7208947ad921b23ee4a5c1e292430d0a19ec8d3521588de4a728fbc5b9245e188494f913524293d6e11281ff03fa07ec06687210e3a1c8c30e86b51eb639a438292451fae1a1433d853323ee12ba920c3f7019a3b942ba92f3090e49043ab8e8f8c3e3a3a920c575079e16ac33d92429c6338c42a385491a513a3e2ba82370e421c8c1c891971b56393c2488783861249022fdc5fb0f0535566aa84631d1d35566aa845b1aa140b613e902ca5ef189c5f952f5893a12ba979c5f90f054bbe025847325392f7e77e8bf117be2f6277ed2ef1dfa3232977c28304fa3392748ce9108b6118c6904bdf850609fc5ef52ed90524b2631e8668a5871f6c1ea52919a3233745f28c9f0abb09f42ae522399ba2f9413e8c9ea3c31604358517b8506065a79bc6831e6d45d6390871d0e061e0c79bc6731d5915ae47588b106c623a22aec05d0ad5121e79b855d090d3b9617892748ad7150c0cbc033032d020640580350101157606e8f3e890f025c08c80971e6e1c8438e8ee50ad6157479b848725e2487475883f5049a08d48ba8723095e4bbc97683c52445338601f84631cd915ae79b855d25e208d41fa856b051248241f7926f090e09ec37281070b4e0f1494b86210b5a34646708bcb17c22f9c01f82c510b533865f1927d1a192f8e02f805d19c115ae06b80cd1e6e1c8c14b863324364a348f0455d9e6e15ac35a855d0b523cdc2b586b501ee15741e291750e46487476e84af0b4212741ca92ec8abb4bc41fa855d25dd15ae79b87210e3a48245f1856b1dcb19ec381456b846e033406b8f3705324a442b580db22ea1c8438e87230b4e16841e4921b1f664874946927b1dca006c112816d095e12748bd870107f619cc961517b89ee323e191865908952f8e79b82990ad609ec372810725e20fd41f785a7078a45ec94b86210b5a323c2a18be2991f32846478bd897c74bcc964824105822f8a979c78d0f121f3441090b10bba0b04677517b9a4e34b45f98cad0a9245ea8f0d1e124f54ad632c92b48297116c0a55059813e0afc82c4bcf807a2f3a964c5430489121e390871d090d323e2a08035101649f43e7805f00ba1e3c1228c8ea2eb1c8438e868522e93656390871d0e061e0c964455d849a1a0c2ae4cf79b2a33dc15e8cac9b2f0b0c6cb8cf6a5e31c8438e8706a5af08d4125802a8d631ccc3588378a40f4b5c5438361152d31ee643845718f53cde79b80f70d6a17e439180971dba046490e83f725de16a497683950722127490384aea5df0f3c1c892eda48a393a79bc5f30b724bb4049926f1e6d4bb62f985b9012e486c08c83f725da48bc94f913525ba481c8d352ed812e04641f887230b7217cc90d85f9243a43b407c841b076a49ec1e28296a5d71cdc1bc52e98e0a4b9e23c832ca5cb04bc0b652078d0a481a971c20b1f393dd601c8f74a5c31fc424552df8e6e18a296ec71d0e464b6e33d86c4a5b30f6420d52d786da0d8c58f52d5a53a196a8d3c3cf234e12ba8d5c0cd235543b690590ec94cb482c0c4919d23e62992969c3a9085a4b42912ceaf244a39a2522c36d06c62912968c69109114b3e06e83fea59b1b240d684e509794b2e098865aa59319cc7274b8581ba0b8255fcabf06ca0dc454c4abf957e0d8c5c251a78ae6469a8efc1a923bd4b1e95d8a1aa58b026414b52a18b860ae495080af040d4b0e2e085329087026414746b190861ac2960c239046a0b6295fc16903d9483e0b4920e9c1f1ca470752bba57627241b58a06a57b0ec424e52bb86ca0dc44e34aa189ba2a8295cc323064a19d40b652b78bf614ca949c8330de13b969498ee504f13a4e3908e930bea1e0c75652b58276112a959c15d1ce14ac628283faa55f057419652ad8e421c8c933c30524ce0d6a827c549209d381e703807ea5570ed403a52a98612196a953c15503c94a9618290bca5470a1c1a352a181664a2a94fc5250a56188290dc39124354a76098816c94cf0dc4533433382e6)))) (q (q (ReplayFast.packedGroup 6 0x4f4e2aa82988937126c1df50d18a8e43429e8cced069a34129b0c04526c11dfe0b9877ea79f08041ad53cd8d420c241a453cb8e860df2935c73124d54f2614086b2a78f10a44db53c58e8a0df29e1d017136e0df43a2842914c14f0698c8ed8a77f025c94053bda602398c31b53bb8cba1c129dcc5030e11130e2618444a0cb150c83253b7a56a40129dac1931f6308547d8430182520c029d9c72318560d1a99dc21526754ec62ca859f0a6546b68d68206817f3f0405f53af87fa4ccc2024475a56a11d41924d938a8214ec2a28d9298e714ec639506580720b3483253ad8a3e145c2d553ab881235329d4c5250a3a16aa994c23926514e9e0c091a5274b1a741a253a3860e0d028fec73302ea47f49a053a19f220792062c037039a03129cfc5432126425a9a5c7bb107a1fc43ba84290e6246d40ba93411ff64cfc7ff853900be4d2a9cec25719b94b0e0e981d1182941260288e329f9b0b4c9824fc38462027c3a44dfd9f86202a6a6d2c3216131ae2a39049259110d6093845b0c7a10d2634cd4d18d6115c6344d4d88c611646a645878a7a0a0c6fe8f730b0d3ad62708eb48fef138c7e6470f83fa0e02386c70f0e1a10bc24684bd0fdf1fdc3f75231a46206427fcc2291ff1036606c8e58a70707049c1536580864d929cdc31d06b54e663a0873d0d114de625783b126f14dfe20c937f08394de69bc841ea72f0f641d88fcaa72b0f647ec539387b20fea9c7c1c31e9e11249c7539183864e3e370835a9ebf1b847af538da00a4ad46f1538b8a3a14bc34453898a9a1a229c3c1d902d94df61c9937ca6d30e4c2a89368a70b168c31b5383837a00aa9c0c3df09ee179c1fd537f8406105c26b537d87b614ca9bdc41908361c8c9bcc20509394dde36a84d69f97106420d87211f9541968328de49e9f070c7a7537589ee133a36ec6d90dba14ca9b9c61308394dc61f88118a6df03e420f536d802a009c0b652658022499234fc56d0d3e14ca9b5c04d01cd4da62de85328fbb1f843ee5367803605b285dc47321754d96056802a80fb042c03e5363814e02b420e5361826200aa1d7c74b075d0c063238300a62b140c98a535f85a63fda03ec02f00f9496e114925aa6bb1a743924dd3842601e46e945998c2a053a2c6c5990b1a14ca9adcc1304f14d6630a8dc526a74d4c17b504b8a8e412a9abc01901f609dc6e253558caa19443924cb988a632e2665c45719954d4e07d82b6a6a315c413b47e38fc61f229a7c64b0c921c929a6c6c909c21bc2317c5a30c5d4cf60aa81651d953c0e3a08e048fab0d6c09e86e10db61112321c0f11e05189639c821d06f21eec41e86910d664cec0ba933d0d221ce410e84230c4a44041bc87bb0f721dd43f88811225246d480f8643096a049c02f87d4a6971eec3f891b5084a422440b8388a6931a6434b8532a56f092419645e98bd24ada9a3c5a925054d163a18ed2a68709747e382d305214d0634886b29baf43246eb90c4a67f01e499ecfff1e173c2c70b533b82ea1a4439983790f761dd43f8883d2252407c22d86aea36b05d48da53398b26167471353378762403299ac5db1f06030a3fec257066d110e22184d689df11846ef87fd09dd4cce2de83e4a66315dc392532f82163102996cd151a321ba468d532ba07e00ac765806705f54ca611b82fca64f05740f6532584321ac2991c6631cc942862a890a10c014c861c9838f0a52146c30083faa63f1934222531d8c0e2042981d3031a46350c2318c60a637117c69053198a2a147c3004c1b9a2e306c64f4d3b9a76349422c8c62a31346241bc53179a4634e422c8c60a62b17fc38440d983fe080c06c9169254e059481353138b761802988c7210e3218c2987c58f0b36389a986c0e503d94c2e26c9100a6131c8438c8634829f16940a4c7410c6d00160a7800502914bbe1b28a6aa5d302dc837901300552e2e54e8b6f06d62e2a56fca6d15e60dac56f52df86ca2af296ec7350e562e7a967c4e909b62ae2538c4e914e14a7e15f8cf4a3e715048b04de18a7e378242bc4db10ad45be2e1916e99af152466b51f183c64bba8e9c73f06f9467635091f29f531b847d450978a86425a8c7c6a123e1366636d8d98a07b1b548e94f558d4e46723abc57b0ead37060c1903c9b2b1b746e04c6f80d2463a60dc27f19b92e161c992ce90ab34646868c31193e150442a8f551bc921561ce90b10076306a27dcde70731121e94f868310aa31bc27d83cd0796022c24392dd170a4b7c97482dd22ae39a496783931b2a41ba974cc6f079a0f2c243808b10aa4a7c34180dd25b92e1627d8b84a5bb094c948485598de020c04a848710aa4a7e390871d0e0613ee2ff84faa21700ec885839c89f717cc2438c6f1b4e4a7c27d848718de4a7c3419203010602541e588552523345c64f8cdd2522343294fc3cd25b913ee63783c72486121c6d3808b012a488427d87210e3a4ba227dc7210e3a1c8c257849d064a1c14196865909f5369e02393049b4b369494f8da7057e30fa983cb1504ae2c3a948c27f20a148f64c98999085e262a42ac67b0e421c7491e8854982f0b3c16282cb182d325654f84df171d30be72d83fc89f73a0427d929c9857019c89547fd8ffa1f22547ca8f04ae2a32610c4db1509307e6148c2b192a0b0c60f8457184130ae16482bd1856115c61750518a92) (ReplayFast.packedGroup 6 0x40c24a5c7f50fda12ac4b788771c1a4dd44b285311246257c07884a9095a25844b58731085e215c26d92d112963984463925703e6102425d4e0d87220e4c94b493787220e5480284a528ad21de49b8876983f17cca4c49698be60e3c1c9949a91db0e4c1ca9376895723b42e6838f072624dc2558876926f10a4212896928c2257a255c3ff0956242606d88c691db3834a3589690e5612ac4638f9b0a62248c0128529071e0e4ca30895f084a21dc7b180db11da3b1c1ff83fd0bee136427f82b512123b244b08c1f109e212440487a11022190ca31825712d624dc9ee889d2947085c8e14c1f871e0e54378865d183d51aea5183910726108ca3554a3885221daa4cc38f07260feaa2bc93702e622727cdc393072a1b2ca2b44ab9c1a12ac4b5872928c60e4c1ca821109d6141c4008809102a4104a2b4e0d8a62248c1c883930c06183420c895e895752643958f9b1c1a2594250896324ae05d4255889ca93314c44918391072603b4078887728d74a5c4af4e0d9f3612844b184eb0e5614c4491839107260e547a784f11296133c7f281ab0e42080c210895f01e212ac706889c9f370e4c1ca8f9b1e9e0dac4a54f9b92c2259478484a312c53c2627582110e563c247cd8506a8c30e441c9944e8a635184a4c946b202e25bc46380f706d60dcc4a589091e860a8417a872106b20c14298824901ba0b62a36d46728da237aa35d4611f1651aca2a895f294317cc2118968a93f025c1e7546b871e0e4ca358961293713f41fd546b889e526ca3080f728d62424a4c88c7071e0e441b3894b090e0bec12a949f1f663b741e791bd113a15fc2ef8937228225aaa4fc029003e148c00b8097012a3b2413b816d293b0c14191549ba8c22e161c78b84a9334f54a305485871e0e4c06d850308055186a30948528aa4f14a3a5497884a25faa0ec22702fa50741a25495884a227a7cec8a71e9e22623bec77d1f39524e9e28884a92320543498691291f21bc802887ea91b07ec1c0548b8f5a4042a42d3c529095226432886923da129c43e5487a90621f2a42c88528aa108c43d548389d2136ca40c86928862202a3fc7310e6a2682a3ec0e505c151ee47f838f072a39fc4578079180551e63428708a8ef0e3c1c983fb0bee51d6212842912f551ce45f900511a151c67f284cf28df07ec38c8380a8db137c4ce546b804a14a439086d7056e0be2a34c393072a433aa33c4eb09ba2352a32c4eb09ce233aa31c391072a1a4c3488937200a258aa30c87728aa10944af545f82d21202317c7410c5d517627e8960a8b70a8416c537587260e5436a9374a8b313e4a2154558c3e5152a2bc94b0d923d3c4b2545587220e4c0818420a8a708040fe81e89a03168c1e7470b9a021c2c6694d01857a0b2c680545181ca100aa27c6130831510e0dc8fe49277233ca23893b036e253ca21945112c1510e7bd80db217f21f4214898a9b370e441c980ed01de510a4c6c0e5264124eea2588a11b36514c4a791bd1cd224ec77b8961217e1ce44c650bf8dae1c1439e898b0852398443e498d8cba19ec4c690bf289d514e6cd94531dee2582a29d44728a303941b0890ca8930e441ca817302ea51126cdd44701ca366a3cec1030f39366e6cd894f131e0da44864d9b9fca26244c784dd2896228410b944912c24d144c6884b100a1eb4a278d9b1da5513e17f8305237224eaa26c35d0e323b4aa24d449131d512e10f815d03d15126a2380e506de2432a23c38f07260ff2a22c93b200a2612a21c9730f3a249aa20c1b302aa07a2a1fc691203e446c357543d844607a23d8c2171c1e1ec48dc543b9b563f8aa1cc21f1f4550de27e848089971c94265942ea86b1bf437b8724a8670fb420e54318aa2506a3f1c7e3085550be9aa844aa85b02d41f2542b89961202a14c3190645509e2dc85bb0e4950960b98ffea3cf49e48f354238852273aa10c5fd0bd614caa0fc505275d3e3e1778f8f2205507638d8380a837393c29985bf05f146a619c91a8a8331544a0bc64d273150565598b9128270dc45dd5411860e04f2064cf910442081c08d80c91b5d4b7e2dc85bf1e214a1e94392df152e0dc45c152df86c64b7a599cb3313f12bde2128af6a81f07fc38e82f8a34f0a9416d4cd78c9a112a1f1c0fd07c532fe8d38cd7197e14dc65e46778cda19dc299540d8e360df2a05c5050809430e39f90c2a8130ad415885c706b5501e34e8348856716fc1594ed58a8a3b52a02d1250645500e01f839ca803011c124809a9ac7151429d8d62a7ff18fc18153fd80764fee29d856721b14fe639e8636a7ef033c93253f58aa244929f9c2d1222107260e48123029929669e18a58a7e31c6c3918636a1670d34859829e8567440c15980af05f50f8e1f1841ca7df16fc16a8600a7db1d5c6d58f051bc63a2a9f5c03f08be3b9a52fc42514bd4fa63a28ef49bff05d46ff91b4a533184c94c519181ee0bea7a5c3d10d2a3d2c24683a9096e108430188109dc716fc16a91229cab1d042d18ef49b2f17cc39e8ee2982305f48c840059822001261fcd971ca920e641c8cad059230fa729ce5322a54f9e26092b4a7cb0ec49b753e3863a378a9f0c55904a54f7e13b8e6300d60be29eec69d1e6941f60b9907d23711e9e16285dd0f4e39229edc2bf20c1457622e915ca7b3149c22553d78be638129eac0f72389)) (q (ReplayFast.packedGroup 6 0x3d3c7f284cf1f96230c100871f1196410424e840d236a234202dc70b0ba60e3c1c8839500b6401432082170e560e3c1c8839524be23440ba8fff032201dc09f848109b2141c402883d035f40ac359405b842e1cac1c78395035e120426c8507100a20f402d942509fe22fa0d7c13f02d206440b988be80b7085c3958385071e0e543d6805b035e197c0b986932372031c80881910d5e08cc09285390502159c02e813f0062376c240876b09b21e4408f880f0a0e44b412c88010c12410232fc38f072a22fc320c16909fe12020d7c6410cbe1aba02dc7ad0fe2085c80f805b032205cca2b405b842e1cac227838f072a04fc018848109b2141c400880d00b6048c0a6876b023e06bc4c881b128ae096634991b927fe1aba0d7c38507260e547a784f51186217445f81af21e2404202dc7f509b200c42278393072a3c044c88f4f09ea230c92f88bf20821acc8dc877f20220b9c2b0812500b60a0412c814d0ede1e4a4c8c49f13211c2e385899507260e5462b81ad035626747fdcf4f12b5315e4578217134e1cc438584d90a0e20343e08801115e227410b8c5712623e6e70b853098af1d4c07680f11f351c2e45789a70ba60e3c1ca8481027e05a446f870b10061de462b9446913b0e441ca817502e6227262bc8df1ff6085c012801707220e4c1ca80bb03aa51b462b8fe5099e222c07382030e421084a3b4ffb835206b47f2899c98af237c26f925312b603741b3891a8e171cc410b838f07220e4c1ca88a5133a494c7f284cf1f9606a4100871f0d8e25fc1fd83fd093a10942118ee3132e222c4d181750d223b5c62b89308ba70e3c1c985d30e1613fc724c3fd01ca036c990888b28c2525a385c5d3134e22bc32e88df08ee1c2c29889311c92210445b4e498e62085c1c88393072a2024452899d1fca133c7e581a904021c7c4bf906b093a05d44cb48b78e620e441ca88b68e171cc41c883950e1622de3578ffb10671a4c44e470b90822024452925306c6256a2e9c38f0726174c23b870b106651542988371116e232c2128869115703741fe48338ba611dc395865d07260e5472484cf28da20cc2558ec1100a20f4455929386e2236a455c371252520ce1ca8393099e1c2c395865d06fa1c6c3a288331156229c446889511521b24452836b0c0e200440886910d264c7444b48338e8a0e541c984cf071e1cac296851b0a52148c10b85071002200c41992ed06d6518c4cd891513421b2421486f11112173406e8402a8c7085c2838805107a1c6c7fd86af0d264c74a2bc49f12794c761c88395200a499c4a8492987220e5448e900512514bb646d88bb11aa236492f86c92639392638c8e491fca51b4976888d06e212ac9e7ce3f26ef21942128429113e518445452ed8cba1c6439582170a0e201441e92ed06e20df425552ed91b64a4e357925f87220e54348869328e5392639086c70e3e1cac1c88393072a06a41008203093a108472484eb111a236c45d88d11196085c0ba869118ad39261c8871f072a080424e81fb0e3219741c084ab1d820dc440288db11a220f47fd470b8cba009429482bb1c920dbc385853109560c7415a92ed216b0d5ca3783589c931cac1c88393072a13aca33888d11b63f94267821703520804101871f0d8e1c84210849d119623440ba869118ae22ec1b7853098af183485a470b85761cac012852907260e541b78531056a0dcc38592ed111a17347a7821711aa141c36492928ba7315c32e84ff027e174c9e7836f279e510c26e84ab287a06dc1b489528ba704fc395945726ee174c283821b042e497c43245d3a8861cac401883306de12aca1e81b71c92174c1b48f7b12a951760db943ca8af04fc9865377a8861cac296851b0a52148c4498911042e1b24283880310661bc42e6949898af11dc9bb816918ad4f3ea2184dd261a2442638c991200a24fa62bd4430e561974012852918e20aec1b4836f0a6212ac15a943d036e254c44c86c909ba085c62b8507058a4a4e949880298e3510c986891109ba31c29bbc47f26ee51b4630537787260e547a78fe5099e07ec38c93cf06ca4dda9e7c8c306e24dde1c084aaa5db0dcc1b488c29f37222c706897e9ec7327c8278d0c8607191c1814e498de21b2c3648952932b13fc27e88de92df51844d1496b93263e4c43f47a98c0e25ea333c5450c7e0c043d488370ccd1e6634e8342860704a41a683030f3239223edc40922c21f6c8624965a5da208a412c1b706ad001e2a085af0bb2207c41287d10f9a001c1ce4963890e3c424b0c28904ed257e182834306821c7c9e743af875e1f1249bc3630955248e19081ec921315fc31848c7a00a265244ec947200a265a43bc50307f51df6012838f002e0e4c212946112fe3cf42f983fb07fe140c073470d89b213ac26e9480895721dc255896f0a62248c1c783931c1a257c0788f631212252c463821129421c341fd83ff12c613f405d84a5126e25843be889c92974dd4012838f0a06036c9d7470d9212252c400870c921312ac4b7802510ee38349ba8965071e136426f8909275d1c364b5889d02ea21dc7068f63095625bc9ba896512be0e3c1c994a10a0e0fec386945c92d712ac4b7937512ca12a4256896112d6136c425494b90ee38347b185311246257c078894b0ea605d444e4f63895625bc9ba896510ee06a40d688c70a06) (q (ReplayFast.packedGroup 6 0x20043fa8811097e12f4208897f28aa2422208c4310b66136c42b89970d9e201441e8863070a0e3c1c8860d0c0a182c2088931134614c41b0891b116e17dc33284571bee35a248bc77f10f6516446f4909921224c2367c84b042e129445746c787260e5436386cf218e267243dc36b0efe0d8c255840304221cc4006898f09d2141c400887b0d8e0e4c1ca86cf133a135c0fd837a90f71cc432f8811121221ec49849098c1a181c4b7897e8eff4dd43bf48d19c2e12aa465c38f072617fca284877880600341c8839512711dfe48b877f10ee2444465888128c210944bb48cb8bea2e1243bc5f328c225dc2128881290a0d9c46a477f922e00343bf8877119e0d8c45dd3c5095521de2f9838f072621da3bfc5f3071e0e4c43b84db0806215c39894610be61b3c39e8391072a1dfc92f88cb11a2401445f89090a6222ec30688111002212c10b84a5111924263988ec1100a200441e8811018e180c484477f8efe21ee1b185308eff100c42b9461126e0844201873103621b3c3bf8f9310f51dfe2018915101a08440d88957124a24a4077877f1eda22524abc4030e6200341c8839501da495c0b7895710ba18348bc868b093a3db42574957922a2034108873103621a4c3bf91790c1a3db444f487b90f621b44078f6d01e218347688864922f100c006947f122e262c4cc88571326255c1c88393072a4dec4bd94750c1a2214495894b0a620d8c46c495787220e5442b8993200a250434986cf09b60e4c8bc881111b22004425821b26f6252c4424917922e108c4bb8e0d085222024aac5ff1e7d250e21791ca922f003421488db1c1a245c302860712e6249426d91010a6124e634886932889245ea3f842911b6108c48b492d871e0e44a4f49179c1a100c006897310ae217434991791296232a46dc403001a0e441c9839510fa215c43f842326f621ea444c6050c1a24aa320c391072a1a443498c708807100c4d084291112108c706897c88070e4c1ca84031e9e4dd44ab89a711b613e432048db88064dd44d3839507263d3c4ab94430c830dac46d4403a8c200941c783930c8224b44d384030a6212ac9d783fb0bee3ff448b837306d2236c4ab81b72899100e49689a708060dbc48b4403925a269c320838f072617dc20180e5252524b660f86418c82140c46d946112fa17cc1c78393084a0ffc44480dd1f26245c1b684aa912710244494641801a51844be85050c82269c1c7839301b60ffc2fb8917114f0dbc7c984aa91270e3c1c88c8108ae31d23f4c39107260e54641840918fd1c2e2318c4903c6320a320c4251111075627e85ff28f100360ea800d11121904212897c8c830754006888908521902280c4872321096639e8fac801b0754006839107264a5c4be842312d22682109cf6d0955075624f81d50426264c12c842312e909661c88393252e10a443f421392d200320eac4a9001a140410981d507220e4c94b889f12d209620eac7e9114e223448a88030ef2084426f81ad0d0a0e3c1ca88650e1624b40ea470b8a5a146c294838f0a460e4c05d80bd112613f438549158e622292109c501001a24e43ba87bb0426245439990aa8427084c8538832927300340ba88330d0a0e3c1ca9129125b04fca1b4915801a3e2c255485f900a1eb4400886910be1d4c07780ed1196515445d485f835206c44618e69237a0bfc8dc88be9067474c25547e989e651a2280c00d0a020e3c1ca868528bd1e4e4328e0d113d1c2e2ff84028427082c10988688cbf0e441ca869110651906a3089a08c1305d489445d38a5a146c294852307220e5434886931146401444b443399da327c15f8c30846714b4014853109563b1c1138381064e1c6c79a8318801b12a4006414384924aba075cf7b0955028e44f817512e9016e1c983951f390036119870b00b6174c00683710956028c4cd80eb027e050c1b589528287050449f87b105fe0c9a0a0c305064d03ae275872b0422141c402877507220e540c890f302e631c2051c393072a13c4a38400d801a0dc4255400d86e60ddc2988609027e050c0a084eb0d921cac108850710021fd40d684bd1c3e20143f8844f070a19043c989150cbe03a40fb80a301da03bc075885f123a249400687b11e961fa42194915a78a0c9c182836b118f10a44aa465f842213ac3958507101a1dfc32f479386ee14c43c9901710d91e4e275872b0422141c4068391072a1e4c6ec877f02de05d41b5880f1c7e1c6c38c849d263a24f242ec391072a24e48028974901f0e441ca948e8f2703c407483910726405c20d887a8c830ddc298852d0a3614a4291892d122a190407880ed12fa3c5444446418422141c4068391072a37643bf8175118e250a304c3710956182480b888908524f144d0460989d61cac108850706e212ac29881ad0d9220143ba86090c8246cc48e80ed0cbf37640ba94568c831cac27581ad0422141c401877906e214c436484ab0c120754402877507220e5480293c50c8205d4085818e8c8310a44c946098c12405ca4946098e56141c4048391072a405c4368607292108ce385805b046621941b890170955096621188a884670dc425593cf08521d14454405b8ba60e3c1ca805b0c82223202dc5d3071e0e5402d864111b5016e10b870b0e56174c1c7839107260e5402d87730eea1fb4402850709b212040b4925f28ce) (ReplayFast.packedGroup 6 0xe4c1c78425084621f44c580db07fe17dc453890c80b7138420584590c82104402d840d0a5a146c006868901d6100c014838f002e0e441c983950a0a3d3c4618665129a1024640816d034612941e789510afe1a44754440b8c8214b428d800d0d12102a320c05b0806198c1ca839301d6256c7a7800d0a0a1046270840d0a5a146c006868901d6100c1c783910726190420484110cc6256c4bf83fd07f6518420d841927de080c7b3441180b614b428d800d0d12197c1ca84111b1d197e075800d07260e54a3694651ff51046270852d0a3600343448451082119061c883950c82117422b8d808c830e441ca8d8308a2361a02dc05b0cbe1904a21840d0a5a146c006868901d6100c1c88393072a139c6c38d8f08121b2ca30929708364dec91e81ff085221cc72e93208d971dfc21789768cbf0e3c1c98e488c83016c07584030cc61b2c4ad405b89c203ac20184d900b6198c22b846312b606dc32088af043e05743f481e512fe036c3db4641842e2274306cef11095016e296851b001a1a2402d813f096f0e541c78c6c88170e5469e405b89c20e44296851b001a1a241ca840b1b06071c27c84d9081a0e3c1c98c8903c6312c1ff80a10076173402d818d03463034085805f21d1102e27c84e1081a14b428d800d0d12100c22c840b0e1610bc378440b89b20e3c1c88393081232040f183ff0b9a102c4ce8425084622044cc8f930bee12ac1b789108817102c25b842f0c1a197c4cb87311df21b3a306c391072a1ca49a6884f109220244088693084a108c760880f09563e4c4b590051281138630684e109f21384306840d0a5a146c006868908060e3c1c883950f52198c4ce86411aca10244bf8e0d0f6f518444584291345190633184d907220e4c1ca845b085e265c9bd8641112625fa3d4c52d0a360034344838f072a35d41c983911ad61c2c21784030de31bc4a30877e8de3100c00686f10eff25fc42e89750d8e129444f46f187220e4c1ca8e0d26f61bc443f470b801a0e441c9839512ee3834a30937b11021bc6214923c89c31834206852d0a360034344838f07220e4c1ca944309c21b2c6bb8d6b1aea12cc4bb83fd28c22632365c1b70a5a146c006868908060e3c1c9866324a60ff4a25903101ca222c990877d09b651ea306c40d0a5a146c006868908060e3c1c88393072a183436584e10de2198c46f925309c635cc6b3842f0812265c9bd897e8de30e3c1ca8d771aea12cc46a84ed24a51386296851b001a1a240758403071e256c4a9866309c235da365c52d0a36003434480eb08060e3c1c88393072a3d3c7e5895b129a198c6b5460d8a5a146c006868901d60e3c1c88393072a18346b585051e9e2534332ce0d28c2231c439460d801a03ac2018393072a198c4ad8f4f0a091036296851b001a1a240758403071e0e4c1ca840d1ada35c4331845308b6256c3068c771e9e267421789970a0a19060ae88af0d9e085c44e8ef0881b14b428d800d0d120e4c3208d3680b7100c006839107260e54257900526f61994201872900b6225c49f8217269a3bfc425405b88061ca407586930d8e227c02d840d10a24d32363c6932431199645789470e62085c83c46418d8e14b428d800d0d12100c1c88393072a198c332845d08ae118c3068d7f190619040ae9161115e12bc3e28483200a1b3c3a58947100a382ca4546c78a5a146c00686890d8e1bc422e86ca8de31b1c296851b001a1a241c983951b161144365c5050c191b1e296851b001a1a24075840300520e3c00b839107260e547a7895b1186198c2768d8b08b23214108816d034612941e789510afe1a44753464187260e5422b870a8c1b0e3c1c983951ade362422b8d8c8c171a4c3574605836e512a218cd1b1a26115c6864411871e0e546a18d3908ae348a119c391072a2544802893284471c7c38241b1890e18d2075c0eb10f6100c208800d119e0d942988025069614a415c84ab0cc614b428d877f0d1200a41c78017072a06c467f8cfb08b23164817816c836321ec2018411001a233c1b284ab0cc614b428d877f0d120d2c014838f002e0e441ca902f02da12bc802834d063231a46a540eb81d621ec006893b2886100c208852d0a3600343bf8689069600a401285290cc6139c1b284310a620c6415c8d4f069a340a075c4d90806104439486cb001a13e411980eb10ee0d9425f8531095625cc493860d102a20242838217094a4f0a075c4d909f208cc218840308221ca41c8839506ca14c4255822301d61a2c3498641093a24740d8816f02fe174c10b850710023de43a9894101da405c46d40eb89b203ac1b284ab0cc61ca4365838f07220e4c1ca88111026212437883690b9a189c9bd8ed307fe1d1406d80e5166503ae1b2853107220e4c1ca80eb26f622243d4892481d70d940754233882208cc20184110e521b2c00686048863100c20887290d9600341c88395200a10c4302c877131226140d884bf12e6181440a860d124e0d94298460590121fcc3db85071e4607c4204848e897f3834a3090be886310441c88395200a08ce2188369082214b428d800d0efe1a2448784af06960d941194431882214b428d800d0efe1a241a5840310ae10c41b28369122208ce0ae8143046510c600684ae88231dfc43d88df0d8e100c32f800d131e1cc448b899d0362136c42b89970d9e))))) (q (q (q (ReplayFast.packedGroup 6 0xe5403c93451dfa05b43608c6d10fa108c1c240a3801a129c25f821300ee10440c6801f071e0e441ca8e1704ae108c3dd8e0d079e1dd44b980a30d823554894421388ca12ac2088217003e1cd40c6800d097e129c2118429042605d47ff8775100a141c9a29465291238347c5897e88cb104410b801f1c2e10a421187bb097e37ac1094411801a12b400f851b08461e4a119c00d095a119400684a7097e10442558233003e146c43f887d0e6a4d140ba91ed10d1146e214801e88cb08cc9bb4411801a129c1198257803e440421484d9290d084e4ba8e0d10fd016e1908d1a803f003400f84ad094e12fc02d82131175016e02d83931282264c4c588a902ee00942558739220247b427384db11b2268c81e89988427084c88084d90d5a521a078cf4104063b8200fc41101e2119402d85d3097e007c29884ab0a3621bc320887f10da21940bb82571fd5146e00687411c7d007e25f801f0a4609dc3028ebd0c82087470b87bb0eea1eb428d893d1e56225a28dc52d0a3614a42918f8d114648ec44a4605801a168c1c783910c8248fa2e9c05b128203c423284bf0c82264c454869502ee3ffc3b987750f561eec2e983368823041c20886411cfd174e12b8f9b125510462e98411001a12b425f80f108ca264c454869502ee4cfc7ff85310ee624ac3d587fc8823003402d838f072234044a040f1801a12b400f805b0a4609dc23288f911ce03c473f841081e300341c891591d7a23bc47280f1097e1904479888f02ea1a542538fff042e23c43b987750fda1d4c40289430352470c47a88ed11fd119600684ad00ee104423285d31152003410b84bf00b62db4253898b1c1a00a41c7801707220e541e786c11aaa31b40c8816d0eea252c40291c31345119623288a900f22212232c0770ba51046006838f0722340447c405b87220e54802841113261904454817508ca23e402d800d094e262c39c933f23da221446c82211e36003410280f71d8e06ba208c4650c8200341c8838f082239fc6804411801a1d04232805b0c820e441c9839522b2181472a85a3094e3b1c3198637035e1c840b78201040a488426b8e891836223c47188ef11ca23c447a82151cb203c420888b28c0b119402d800d1caa168c2538ec7035e080476382bb1d9200343a08393072a18dc60d872111e2135c88084db11e9119602d84650c0a084e109800c8c0b003434e86050d96003488084d90e1a520c445867910f91b2e00684a70d5b51843be84252202139c4b9446580b619041c88395200a22a44c9821502ea119403b8f0b0329199634a89428cbf0b4414c4465801a0e441c784648c8312b400646058e82169436245d3801a0e3c1c88d0089c3102466344bf8946003225bc73b25b5119e18d8c6c88cb16a41e744038fa21f9a19ac249051d08ce00685a91259084e2d2892c835f1a741a340eb8e56141a02dc4ab004b4f2c006c395072603ac7a781af004a085c2018731031a016c00683910426233c92f88d509c2212c40287750f5a20f4359857f095e401445f81732022509442f8281125a22ca109c1af00b6003410985031275084e075805b1e620bfc36b839507263d3c01282170806084c9098233127e1efc26d8809109508ce02d8ef711a1084e10b87310d2605cc19a40eb835e009410b84030e62063402d80eb001a0e441ca894f1186084c9ba850312a6136c42588050eea20f40c8813f095e120ca298233093a1a4c38d871f27761aba0d7c4030e620094075800d035e253c8f68213804a03ac0b98175046506be1ca83931e9e084c0d78403004a071c398800d1312512425f9257100a12dc3ba836d10fa3ffc486807725010e167068972835f100c3988025031a00341c78391072a3a8c402883d23da3e1c0b78077095e127434581ae842720cc02d4025804a016c2018213070a15fc496888f0b02487c4544385801a084c45084030e62009402d8e0d129622347518805107a174c359421388061cc4012805b1c1a252c9ba838f072202541e7857f042621dc87a84be8427016c012838504260e441c78095079e15fc25284030e6238344a5937509c23b04402883d018e119449e8fb323791196201869100b64dd40128e0d129613841c8838f012a0f3c2bf873121ea3b041094385804a016c706894b26ea03ac201800d129e230c4a9889908ca25343988ea3094a201440089510fe21fd4348848908123a32012c05b26ea03ac20180250a520e3c1c88393072a119c28188cb0c821814430895310e6226423282b70e62136c10d84a51b1236046b98cfd109625442db880510021a443f887f5091a07cc25e86cd070a118c0ae8c868c0b016c2338503119600942948f89056a5154302949510c919060e3800d1275119e02d9375001a119c270898909be233a270c4db09d22352233c05b26ea100c23384bf0e62212c751821b10d112fe201800d1312245446744b781d2366a233c805107a12fc2018731001a00a400b846688cb016c9ba80eb001a253c4a98899085e12944a84385907a1fac201838508c9119e2e9816d0d5e003425b88a088cb1ab423384650aca14ec01f8780897f016c40687c11eda234225bc65d096d10460a29230881b139c880440b891a07cc780405b81d600341c78393072a016c4a7898f1e9e12fc4b98425081621f4467850507fa03741b9890c8817) (ReplayFast.packedGroup 6 0x4e82444c00d2655221e0068f90910b003499c4883801a4d22440c00d267921fe0068f5090fb0034987487b801a3cda43cc00d22e921de00691aa90eb00348764873801a2992438c00d25ad21be0068e92803b003400e486d801a4a32435c00d246d21a6006926c90cf00348934865801a44f20abc00d02ad218e0068fbc90c3003489a485f801a3f3a42ec00d204d214e006903690a3003480a4151801a05420b3c00d02cd213e0068e14909b00347274849801a2e0221cc00d0871210e0068f94906700347dc40cb801a032a417c00d109920b60068eac904b00347284815801a20b23d2c00d0f49204e0068e26901f00346d7417b801a05ea0c3c00d030d00ae006802a8a67003429947fda2ae02e23f5c6e90bb51fa667a827f19b514c63a085308fb7150442947b789fe49822c6c4ff0b19008e01183fe8f53134c9d747998e4218da3c9c23b046e501a3c0c5410fb514be07c9432873700ec1cd45298a5e14a218ac52f0629126e2bb849a89871954261477f8daa478a385c03921a11b9e2a2915c8d97152463946998e8a3812320c1812745110e0de84428c0b1ce496e43e38c2e0f8a2e9c00d05c612ac76545a5806e3a42296c03920b114a635092848717193486b423184620e2a18ac6a10629148e14192f88a37082c70744bf83664a9a1c9c10125550dfe39980c686633c148cb4023880a13e41f24015802a008c06d8023002a0cc428191572061057e07c841c80471edc11d823906623abc011823502be24142f98cf682bf00540e3823b04720cc475782350bea1dfc16f4023802a0cc477b8022804f057c9864023804e0054198837f00461e044cf402386fe008c00a823b04720cc4757839311d223ec1b0867b262a23821bfc023047608e41988eaf21ba0e4c47b837f11d10e4e11a823718350dfe00a836106fe160429688e086ff08ec11c8d09069a33d2011c23b066208d4011867b0649008e11d8235064a009c32e837f0f5215fc011437f802a08ec11a851a80471ac4011402790ea10a44b34023a016221a00ac015066217fc7478015802a08ec11c83311d5e19044838331047608d419284bf06450056013823b04720cc475784ab053a230411a8023002a0db415e82c312923e2c0738c18804f0cc40118015072614a439f8f8b06fe148c07388b50662009c11c8015184e074c0e68cf318aa13f40b64529872608ec11c83311d5e148c32089068a47148c1984393847608e41988eaf0a5216941c989488b4b0aec11d823906623abc01180150b4a039c3658c268a530d9c29445a59f160cc2294c52906620d847c588c48a530aec11c8331046a008c00a80e7182e0d9c433842911ae17cc11a8239185a32621c9c2bb047608e41988eaf0c810cc61c98331057614a411d823906de0dcc302882511890e4e1988529047608e44b6836106da256441288dc8663174c1c989190e5a1a64255823b046e43742bf870b112208543c987990b4a240c489860725d620bc66e8d050f721b9c19888108f270e4c48c85d3047608d4191832506e24e2c0b488b48e171a6411b823510850e4e2e98699046a08dc14780990e16437411a823905b64b0429487810a5a45541c98371047608e41ab820306b21c841f885a7083a235c21188c88e1714a43858792872708d44a288ad134a0854399837907261eea3c0c5a921b9174e2948907258214a43c085290f2608d411c82db258208ec1ac835707e21c8410185f7083a174c4b347b7847608e49e847a9843a085c44d477d81b6037445a46998efa14a43d489070d3224623d4c77d0a521e4e29691548eff0394460477d8efa23f43858945095608dc9ce477d847608e41ab81b70e1614a425582370efa4e743bf478181ba21d23bfc93506e222f23bec8eb06e222c2386c23b046e1e62385c23b046e08e41ac83570e3e46ea294c23504760c94191852908fe4e2a378c1750e561a448cf8fff0dda3bba367c23b046e3aaa365c8c1017a21c2294d345047608d488f8323064a19fc9b644ab89561ad43658529084a1b3c44145298a5208dc11c8ded12f11b3e11b82391bd91b361d183fe8d9712ac2948429084621e2356c6ad11a6136c46646ad89be13a44c3469986ca2412320c641116a0d8c482464186c20db44604605920e25b41b489488ba7109c4ae45298206187c99444ab8a522404255892106c20dbc48f8465125d064e03c81928b1b0e8c20245318b4638ea296c0e5258114a625589210a4624bc1b883651172247c11d82391049148e11a82390bfe0b6a28dc15d064512ae255891f047608d41928323097e24bc1b588b9268a05a49c544bf8d0a3bdc7b6936c895708ec11c90b4803f070c00f4465847608e475744118e3e1c6ca46835a872b1cc406340d9801a03621c9c69302e61dd43d6883d032246e4357813f20390e462b8828b1ced0e3e1ad83570b8e44421c2d341223646d212bc6b90d7e1c92119c50d2229084e34c857c8147003436d86df0b1900a63a09384804b4b0c75f401f847608e4370835e802f29bc57583711601003600f8429002e00344358e0d0846242a006c025095600342538257004a12ac1c78393220213644554017803e003411984110e6a12fc25380a30956005c47988f1268a05d48f688b2802f08cc05185311d8e12ac00684a7042610440c682bb1d92007c014838f002e)) (q (ReplayFast.packedGroup 6 0x1476295851d0c0139669aa8e669ca30f7420e47998e321e62727c3cf074612ba724cc1304e1389e11081e69c3f39d49ad4e1da0d20f3a707c1ff1c1d38568db84449c1f477428f935a9c1b340c3924dfd8cfa1b126fbc2f705f201ac6e74def80d609da532c01914c937ae34e84b69bb31cec9ae4dd18c2a0b8c255874111061c926e7ce7504ed36be8ce82769b373e9480f4d8f9126056497a4d8d85c612ac135918f1195362e22f89269b13249c2318e989b0f1b6c2994a65801e29926c1cf810d4614ca6c0c9cd14220dc45144d7f876e15f26bbc65b087710ec22084ae9ae7125410348d391a6136c26e8a289ae3085c4d94d6f8cee471a6b6c6df0a6535ae36e92329ad3149c49a4d67898212126b2cfaf1ccd355694d84ae9a9f39bc1fd4d4ba01a1212684c21f03cd340e35286a10a65340636e8cff911a135267ec4971d1517162e2872499f70acc17b4c998b7e14ca645c13d0ba5322623c83fc990f4fcc28b8e28990b07fc1028939034d186630c884d1b320ada641c487242d3206057810498ff2a8c1b38b729037087c0f245d58baa206a63ec8830d8931ee0cd81a1040d31e61bd837d03fe3dc263bc15510b931d6793916898e70d7436f8900968f2d1c38f84b698e302ac634c38f0561316605480e6909321248814c57802a1cf443e87029897155487e4c4987460f3a616d05b20ba0c9a613c98b0c01307e22f88ea982f3df419d94270a6530360268b85812e03341f883f7079e41a443687230d4e2e060af8e8a96db404c0154b478cf62ce639d870295d70ab4480c015049a2402532c01b1111294e2a087e3101528d610181ff03d128ce38f87190d89288e0f081db040d269e00a80f7134e226a4e7c49f1fd126964d2836f06da2ada4d3c6151dae3ecc7bf8ee2934b2e541b98a9e93470fc464b8fb3243a033406b83cf00e63a2c0158491061604f24cbc0ab132e3f424d0c615228e010c44480151dc63e3c0dd880f02660e441ad87190c6d267e05585c91cb622841f2499d83fe51024cdd16506da0dbc53b49998386387445c49978156371c0ee806f109d26560c58206932719d41964991862e14ca4c7c0d707ee210c4c6cdab079d262e44187a493130c3419249878df24d3a4c2c56512fd25d600a897492ff14ec86c497da0d220624bdc05d0ace42324bcd22f10c1164631585908623010c033831092ef06740d2820686234444055851f06220ac24bac84906b925ce33e91c68b2300542c8854b0c5a3dfc2994311802a00ac13c81bb06220e3a4b7c887040d122e097802a891348ac2a791d083e7201440087f10fea1224245871103e525b636480eb100a20043f887f5091607ce0f984bc92d7212c7d292d092d31b744a34967861649e4015496586220abc0154961830e12724aec88d09a5256e00d844c92b321744abc0b90055133e36e84ce92a71c6c391863492a304cc0c5494f8a8e457a4a6c2031b89252e066802a929338741f2475fa0e23f0c3af49478b8a0f9247ac6ef0bb51e9e2d887a68ed71b7426a414d8a7e1ba44b287ea8147028c3924127824e073c01b88f50ed605324a2c3e109a10e362d8838c928706fc4a0c1bb005524fe0c0813c927b07fc7a9493ba1be4ad249cc15302c2174a49bc22501ee081a208c305082124d673785bf07fd24ce15581bf1ece0be2498c471263d239e01a88e6925f019404180631b8d24b62318f5692573d542244929808e4f82493c9271252322422e8c78925311442298c7c924f31ec64549258cea2262490c1031d9d247e39880c71b9e509248ec0b3040d246e178928a922f152c40a93129227150c12041578442055a488c2370de61be42f38e750a651946328834487ab14341ea490f8c4e37ba486c03b1cd9242e0ba8f5d1095242610b869121ed241628c85aa9207042c29149019b7e14ca47fc12511d523f60e688ea91f313fc25748f7859a413a47ac7d10fca4252479c11f060123c616090ac91df15c44b04005807e0012476c12711d700fc82a48e98072412a473c10b1bf923960ac802a91c7275426e89ce91bf165c29948dd8ce614ca46dc425170d2366043802a91af235459f84dd1671235627384db168d234e51184e7145523460b4943c919f196c29948cd898e50aa387ca5314660d9451a46958d2a472a208c41124ce0d1438c870e9197178c2f785328e03121c33d873b0daa1c0439288c98bce17e4441486f80863eda33ec67d0cde14ca2fac73d0bea21bc31a48c7842a1ccc6e848318c7e14fc37585b10cd220c46d9811f21651d3e2a2845d0dd21d3c1d048c58daa4632461c3d9080122be27c81b9115d23062a58600917f13e406883e107f901b6038806c917b16742c985329177070c37092109173070c370902908920d6a45bc73f23d522ce44381e6916302dc2e482b4915f088477d48ad843e3a1c0f248ab820200aa21ccfdb087117a62f482a9218214ca454c0db22d1229e8d18e68914714942b8856f00ea00aa450d02907de3d3a44fc6c909ba20442c5c80101d5162606681168a13162c28485888ae715cc99847d78fae435244ec099268d003600692e891370034a0d40c9801a032244cc00d286119de0068676912f0034a1045e9801a17a244ac00d1fcd224e0069360912300349d8488f801a4d9236ec00d0db91a7e006869e911b00349c1488b801a) (q (ReplayFast.packedGroup 6 0x369c9f8879900ee22a41fe88b106ba07aa454c3ed108e0cb464492651b1e05b20f5d28f0f3207ac454849f11732c84421c8d5148e210c59748a9a4ca4a743d441eb865a4e6424f81ea90871bc459441eb804a235453e4157a2ae020c11081eb1152055c27c8e8125f91ebe00a86370f3218cc051827b01161ebc7978ed725be3c8c4218ee304f63cbc76b863301461e6404592df1e46210c88180211cb6005404180f70192190c9f891d111360f2c6d383fd078e11cc423c47728324bf2239c309065a196c239816c8f5f18cc045808327e2028c8e887af022604440668fc28f5f48848ab93cd1e8e0d242998847060e16f44ac46438e82168c31b86130c6609ec251864302323a241fb91b117bd190e72a85a30e8218dc13d8c2b2025028e7c987af0146190c1888a4716262cb42bf827b0b3648ac64f891f04fa45023d7cf930146190c13d8311148e2c4c59688b920262cbc12a900b202229f43d788090a35028e2d1827b0146404a321c64311721cf413d859b079a48ac91193d7277922e639e827b1b2e4ef480946518be606c2321c65106ee4a3c18888b90e5a190c75e825506220de43dd87951d9215fc1e48dad05093b2613d83110912327c80c83cb1b5b418468646438ca20ddc947831111721cb413d83790f7e1ee440487a11b5a4564321844f09120e8c64f90b71a1936b613d8dab078a404a051c741046e4ef476b86151e064b7c77a8dad01463b2245cc65106220ddc25384a31171404e13d863318361554915500b84423aa49ea82708ca300543284b1986d62c627fdc757079d38661b190a49173087439c91011c2e386445c4b4d8dae3cda431c6d50e49190e7fd86428ca3440426c80db10c5112e95a865108952d0e54183711685293e0aa816500551cb6399872d169929165228a3091ab293c70b87bb0eea440439c93b511aa3ffa527ca4f06e228c246ac17503a22a0a45cc4d911aa22e464d8ffb9d46470c5454643961e2cc498386429fd72a845974fe7965a2a241b88b4c977b05840a9802a970b150427d85d88baf175c12349a7a086263e1e3857c92e7183c308897292eb39d413948d5a012235459f490996522cb44848a4686230aec5c28489062110ae5b88367153d0c4621585f30856263c1888fb30c5a152c1648f930b1e269c7fe89751fd50c464c78311059210ac0218f93002a020c2c780db019a232c5de8a90931f3f9c164842b170a0aec3cc8fb31ff616fc7fe912301563af44c7835a9ff73f9c7d9879905923e4c1ae8feb81b62a427f3cfe706230b24089842b05763ff41888ebc9fcf020c16487990226010c7c980db002a2a441ae83590402259a421c35b0556210a0f5c01503d607b4022888689a32234268412788aa049a7f2d01b14dd0e6e10080b9101d02fe01d80bf07350e3e182838e9f9f1544344435386a604dc18c4fa58dc23e927e1c80f0056081c09b83489f7b1a74a138dfc82cf0ecc8ac411781b608848be8f27022e44bc0b34e2781b63c9c7134c5398a6337c6708ce89ddb36dc0b649959dda26527dcc4e909ce29da7d6c57b079d3e9e43b917c8d471a8c2be4d7f8d4635fa7d2c4d509ae11a47334f9d8c2a30aa7cdcc311a2e343460d93fd19b92a9e66e8d17193e2a9c68640a39106028a7cac307127d3e466768cdd1a2216dc687442b885618ca7c7c0150cee1c0a55dc4db15753e26018897a9f0314f48164d35846a3d02696c00f00323e9c1294aa78082159c5534b77a2c215948724aa784fe25fa4bdc28112f52a6e28a85210d1126661f284c908091f8e05a888d07c910ae2d1842a8fc31f8c71e442b878a2a6c696915907922a6c15d8b851ee235b4656859b0b1e188c0838d2721621f1c3f0842b081234d45538ed71cb639bc4cf848507de10f44cc4aa785762e147b88d6d116233da54dc3c516ee0f2415d8f7122b2166c2c78aa705763dc41658b851ada188c0838a9b079a2f62799ce9b06012dde5c282bb1ee235b467b4937926e3bca553c8b1133e121472d8e6f01ee492c21e8f33095d2a6e6508ca31f0232922dbc5b7014a10248439108810315140404a9196ee2a6c5488369154d3e062048a528fbb102486287dd08553dc61e681189ecf327c7aec2cb1a313d4e67682c51a313d4661882cf1a313d2e0078f2c9e8f0c141a44f41844a3a3c7584f2381660adc15a81bb0c2a22225c2cf231e72025c7d98f3b0bc6169c3cc8b8506ba24047fe82611d792e1604b8f391e76169c791804d046a3b8c76b8b85052d25b626e896c95370d841b78a9a947b1c3c51e4b7786da0dcc1b38b769e6f1cf4381481990320462791c0971343169c14c431193420c4278dcc9f057a33b278ac65706490b2661882c9193d3c2e2f085ed1026383277fc5b727553bf664f8efba0a234320d8c73d03613be601f8c4c9de30f241fe4eef8b7a1072770cd0306893b766818ec29da305cc82f90109d9722c41fe4ec9856e4d642b893569d8f0f341474ebf8b9614ca756c0b3056d3aae2a58e6c9d53020c7a34e939dba03d40798e8f127935b62a78e288d671cbc359435f86be1b6c6b64e918ae24d6a747c16110d539fe178828e82cf03cc0b34bbd9e8a00aa55ccbbd09d6137455c4e138d4e21b218bc3170055361e3928e131b0d2a862758aa09cdb509c3004e5da0b61202318c73d0c6114ae2fc85e71a05) (ReplayFast.packedGroup 6 0x25240f081eb1fee0bbc881815b1d3a4ccc0e19029087a09ac0f6822b1ae6265221ed33307da178c2f780150936235421e432b8126019c04d8049079a1e649f88f9d0e4a1c9c4a481e124ba07ac7fb82ef2206056c74e82551b4e0ff420e84d9078e0cac13b855f0b6516d60fe81e48b67327c6188d0d1a22343c85880a108121f146a6874b0b6616d41d5871722022d92195c741108e09ac24d83130655259611c8964925f006449749118bf22442487c537121d1ff607987fc96531ca4926489b802a226a44cc0151131222e00a888a96470bbc7074b218126320a4bcc62b12f123c62a188f08c171ccc305458981e61622589c733287d225681f8894858f00ec16348738d4e21ca429c01510a5209600a882481471b6c0514adf85a249224a2c2111c2124ce1688c8691970b4c62541c18382251236cc0fb1265195e3988ea28937005446543538cae0d4a038c0710935110e36c844294ef02440448a6d802a00aa2f6c5ed0bc221e600a85328fab06ec3ea4851859a4e7a3f4d20b10a10e3e00a887883d7024c1e68f9d02b63a7492e85f30f3207846d387e907da07ac78287571d9e080c0ff81e706ba10cc0128a8b071e29f20f5d25d0fd20fb4049806701360e9c1e68f9d0c6e1d040ad8e9d0be607846d3894900ee4ccc8ec87990866263c0f58f0704061ea4523c46d20b907ae13a85210d12127c2369029227e07aa4c7cc5b1a1a327c8cc8d1a887b10f42574969992e1d5a3f4c09300ce026c1d383c724ba07846d3898e857f30a48288c23057e1fa2437c3ed12d21ea20f0c5f724b9076e0f081db10dd2916416857c933331bc257499186120c8a4c7cc9f186234346878ced1a22027c77f49599bc609ac7eb4949802239f235ac1bb0d691e066188d0d1a1e34643c08d10927f328c6528c8d0b6e324249bcd231a52349c0a68d2086ff00541bf491fa0de0ffa484c99907fd241e1ff83e5118f13c420246518c9e194245cc3452416203a454cee1046e0d0243fc02b10ba1ff23a4c749222d21de22a8d8b1ae92196189906e9087482c43f46b5802a1ad41ae40a3861a0d62049c0a301251ebe8648f831be51eae16c87ab20fd1d7e094875e81470f3405146c58e821b123d5c35106451dde3bb8adf06e20d8c574477794ee4bbc536472d86160d5a35ac2a913220d6a330d06f1b7e39ba1bfc82d1d7d0c4605982b883633a646c48eb9124d03560c3849100e9024e940809281473d24049c0a301aa024c0b3d235044a3a4a051c0a30622238406a8225012a3a4a06ac6b50b4e028c18880d51586238435a81b102cd035618880a3147e19845698f93158e085435a857f02ce05cc463837f00ee210441d87770f5606448dc813f05fe0c9c19186851ada2b2c63a80d514d11ad690f81668cc333640b3c16727aa3e4c051831122c6169c18880a302ce19849ea8f9322c618cc75e826101ee1ad48e8889b27e21e6412f86151dae025c79c82991f66451c771939b10e20c346bb46619caa059e0b385a70622028c7c9916301b63dc20b3c6330cc208dc0b380970532303408c41678cc21d5c0b3831101463e4c39693f10cc208dc045806710a203cc8e291628e5b1984834872d012e059a396d0692086059a330d20d0f5e3e4c0518311158e28fc56a8ad30e5a0c447c980a3158e08549f88623020e33741bc8d170f761dd441e8843068e1984561484382de495490e4661842a05cc3058195032219847c447af81460c442d187410c6e25cc86e88e08913360c39241b1890e1cf42c78f0b03610e3e1b8836514f5028e13d80a3071e3b24244857118221eba244c38f04f6028c764848924451ebe1128fb3126d1c1e39e87068ca3193409e46438c2a4c02244cd6d1c6645f40288eb0871f02540514157962a4e7458740a38ca2055c90081570c2a0e3c08c921d1f660c4432180a304f6372411b912b01b61d5c0078019003612240b3857f0c560f248ec882d06121ebc24f900502da40e23d7c7210c2a48241ae86130c2212bc483886507f51df62cd8532871f055c38e8e3f01460c441c792210efa21da1c7c1570c2a09ec615872301464f341a4823b23b220b20abcf9302ae0f2442193090146190c0ab87af04f6122408c80cd01ae0c443be88b90b1e166c06d8fb3071e3b5c134802b11520fec1e28909123311dc9734909895e141421f900488e711a423c893e871f210c051864302ae1ebc13d84890232033406b83110efa22e42c7859b01b63ecc2bf87571e5a456400d827b0eae4c2431a895312120e3c257876d120e172c1fd853308ee11ca483c3ef120d242624f900502da505c1964907895e23541ef890720122c8c5974907a202242246ac9490a65210e051864302ae1ebc13d848902320c443be858f0b36036c7d9857f0c5a232c1fc83f10d424d3c9aa83c50ed6361c802832d027e23544218fea91ab210c48448b98b1e046406b80cd243a4f341e29289119600ac4a9830706911df6483891906e21df2454ce5b23de39ba421cb21148a47f45a147af879a055a0f5d28f1171059e8a283ce82af09ec0ab863302323a2480c41578f5e0c440ad80150c6e4fc403b86430146020c045898f0af6055c089811101b621dc0668207005604e4802928f10863f9a0abc57b014609ac0b3808b0106148428a8311002a190c910915702ae0f2c00a827b0c66)))) (q (q (ReplayFast.packedGroup 6 0xf2c1e38b31020e1e023f0c4af1bc64f9c80247819a3230c46868d170f02343c01d8e3d0a82189c2b287c70f921f843a68821080e160c487873119da172424280b7080a008c48384f709b2505449a910123812cc602483c707960f3468c8c311a1a345c3c08d0f10aa00ec71e8565008e3a143e287c9013633743a5882100b2382c1d6890f0906101c6768485118e12ba55bc6ef03a64cd248fc91f05b91986128866094cf346451dc6271a2d265673782dc93270c6c42382dc926b28ec5338a5a921b10a459d4847908e41ba482c9d710ff10a45684847a72212123feccad20c2349a371c5270a3e24d221ecc3d20ca34ca15fc3ff1ace101213fc5211209046e68d8c5b08c63432045c53d20a501261e383cd108e01249e582bb04fe041c041808b22ae046c35c867b0d7e509c15f801501b219f41098721087a0b4c5b2443d802a306c16c8777054e2db215fc847023619ec13f86b90d7e509c2a8808b01060f2c02482bf05a630aa15fc2370dc6216208dc27f0116020c1e383cb079a211c25380490d5628cc8e3811b046a0b4c06c82bf04262cc434b843d06364b5221ec63b064e0c3c43f83ed08790afe42383cd1466012408d82d304fe455c1ae823501b2488404580830796128c25393cb10b21a746f587e9274a1ff4932844907da31b401289a6823709fc1e383cd108e471c9b79157020e0f2c253804927960aec35581eb121a306c1098af50bfe046c11c80d9112e36fc3bb411b9b12046c61182bf08ba264a486c27f0116211c2538049046e03647ad427f878e0f2c1e688470946129c02493cb03d600544b9890d0aa219bc733827f1d0a0c84625821310ce23b63d584599a1a316c22c8d128f57343462d8d1313220744476427f908e243435f866f0aa200541e383cd009207ac13f85bf0cfa1eac60d821310ce2bda3d5c9491d3a265473a826b0f5524361e383cd108e471c4868c8904263a1474e832c921b211c4a48015078e0f2c25380490d5618ec29385191aee011c1698e8528022adc596806500c6362c73d832718a619646368f9107da24326c5c63b1b16368421e4d8b83da0fb47c84d778c760f3442391c712e625241e584a700920aec35588e91aee011473d88891b3241fa6bbc3290cb231b2644c015112e01223fec8590ffa1fa2625c66f112d2cc611a8896956f011c1698c4a951f08e409d905b054e00aa486c025151e29ba474c8e9183232bc4868ca091d3418461988e91a51269e54a8ab706ca2a7a4c8d0d3085214b68808a1084ff0b64024c3cd0091046e6198ca119de09fc29640c98a321802024cda7108e012433d873b07962cc411c85bf0bf231f2024cda7108e07ac28e931900924884041808b094e0e0c0648c1b191216fc33e91c7023503266d38e7704ea4e9496f80f7060e19f4064816d0659046e8c888b123ba057c08d82211336324a024c1eb263214746d38847129225cc0248c1b132216fc7fb867d065a471c02288889323369c35583cb03d635dc57b8407078e0afc6518c8d1942018440b904c809325240f593190a3a369c42380671cee3ef404d869d0e3201245989267220509fe13f8d24908f211c80b899093270fb465448479322362c1bd81fd03f60df438c871b1cae474c4a481eb108e011c2aa8e852802232c421806906ba0f344c98e7b185a4bd221ecc311a36343421e8d149327362c423940100d226441be871d1d0a1c6c2be894903d6474c465855506f607fc0fd8015083e17ac7c883ed11a9211e4c88e5723a6211c73d832d27ea0c8a423c3cd1b16264416c837d0e3a1c6c4b98949002a363c19683231326225c423907f293a269a423cf6918f2211c18c4d8f9b1626441bd81fb06fa1c7438d8973129200540228e9d01362254034907f0afa36fc44b4d8b9322362c644cda71911362e6d389491fee440c63c8411132936266578cf918824f6c6944d8788ee19d46c1d36907f935de61e8cab253e3032555caab084a27426baca7316160dac5724af7a32a35d457b40bf839a02fa6bac429232935ce433841e99b3213417d4037986600dc62e499199b2369c15d80471f9a26440838b6598622d9467646e3a44235cc9d9919d1152340c18283070fd21c9443f83e10dc535ce8b88f1110b246744264b6587960f346868b651a2d321e15d8c8699bf3fbc42f4cd98592321a644c433190f0f2c54c4c8388ae329a637ce471ce9312e7428eea93230f1c1e583cd1322011c7e68e851a2e34346188ced1f2214ec8b0803b07da1f3c68a87651f7d30ae15d8a9893230f2c1e6929113222652611c93f20c2347468f8cdf0b6e33ba13fccdf04fe3282606cd2520c232aa423c26b108d2d9629d910a90b3019c82180f710b12d0e1358532966310cc54c4b2d9a06210a54ccd0d20c2327a4cac97303d63a748218e7706460cb428a851f0a420c64488945b0c0126464a4801503d63a74196899106461544488830506761d1ca1385330c0209ac83f4973802639e244cc5811531211e177889886631d5c2bd83308e2f27cc2128b308b671d0431b801512e510f601d91f6857f0afc68e8d2519be30cc2b2827f1ee90cae182835883d70f2c0f5925d03c2369c1e686231f350afe15f906083d749740f08093129207ac7fb82ef06560f1c767432ba4ba0cac1f6809300ce026c00983cd0f324fc47ce87250e82) (ReplayFast.packedGroup 6 0xcb272ac4cf1ca93b9e03988429b6f038c02b4abf87b2141252bd2b5064d28f60828db68e1f1c3c51e8a5d06c6295a42ccabf10b13b8602893049daf006c72a4ec98c26024c9b18fd09d7f0ee403a4a499492293275ec41f02023cb275cc2391ac13ac68a585329d33340c1a34071868601c41a042fd8c3e040c17e4e939eae2f6273ec57127bd39e639285730d51395600c81c51825382e68183429ac31af43378d611baa452c2e1867c9ac308e42e388bc99c3489c731407b806a01ea643c5591c5131fe29d85411ac12f3601a803f179930b62a686b70d7a19ec7364c0d98b6343468d8ed51a092eb62a685aa9743170c2e38dd4972b080c17e413382660c625bacdb723f125a64b48e8a96e33a241964b6d80a2094a472c16b11c928861d18a208c5f126c3174b2190ce057a55dc0f723b92a9623c938694cb219c20c4a5f8852279a517c35906b60aac4a049998eee4a1c4cc858110b1269e27484e71575216642c8b7506d62e82225d2a512820d5a0b8c18902e2127c22549479cb6325a263c40507fe131c4a340c98a4e03224b9c973134e2e541b58b70944313f42024a1d973e13745cc49998eee4a1c2c08abe92e7269c1b8836316fd252e94384292575236e46d8a108413082421184291441249e49390d292930c24426492788462872476c9a5167e2c9c1b88a8090b32afc55247ab8df21bcc70646478e8e509a2dac1ad097507861d9937c835f10945924123840216d2089cc971d15026e44684d6809326d42148a5e800b0f341e5809b0092037400240838c4e3502002c0490136044408980050086048c2538eed000a129c04d80490222044c04188590d56010c2519291046a24a412985191aca033401581331a1a316c6898d1b1a0a191c67041238246026e00293cb013505363138c648137053400284a70092010c4b9809b01ca05b204dc0490086026c002814d03c2128c25383cb00c601a44b98015035e09443d5866f210a35cc47647aba38e0c9c20f844918da1eaa0d7cc87029b0124021809b10b200141e5892f0092010c04d8065035e25247f68973252224a412991c7146614645328933029a37c418c48598092010c033809b01ba0014024804300ce026c0888113012608dc1e584a709460f1c493904310b239dc80680ab0a2a147c290802b056e359409981bb1142267c06d893707f639a428249379cd24fba493c0490086019c04d8111022608dc9d3894a800b0f2c00248d58c4e23d2444d3b7095d082651784251759001610480150092001408881130106010c6db894a90ef00fc77342098412405c00245dd830e0f1c24e413382664692104c0050092037400280830092024c0218123002a05341048d170bba3464066862700560c2c3fed20718fe49122eecd0d029a010c744832d193e15448288b211532306c78d90430156440c18588888413053400a804900860c1c4a541db8c4e34620b8c3c72009053619389290645048e06d8048800b00140248043013624bc0918e7b089e0aec23f846f08f205347448b6c829b0aec60681710ffa189c49b9061195232bc0a68ca6800b001402480431292395c073837d0e36026c03380690e3a15f438c837b03f64f1415d91d300c6005420f89271d122b7c128835d03b6491c68c8209089e23542d68d0d0a820e643e48b851042177437783898c4e34fa104c06700ca0d1c616899883b70124021809b00d2019c1f78f90832b0fec20f942c82e30fe40b84005800a0124021809b125e048c15d8e7b089e065418d8adf06423a246828ced1a3620c468c4195809230ac497417187e221da091c04303ae07747db40058712382c10480490086026c0338069129201dc7f681c703b6337462d8d171a1e343468a853b007e117c002839f11d61f1409181710e96065403087731c1f103c3a94e0b80920394115438987120124021809b00ce01a466e8c5b1a2e343c686803f0a760e743e2874b1c16120c2574389893e113c02480430136018c033806500d2016466e8c5b1a2e343c68682071dd214ec3e287c90e9620841c49109080e34441f8925d1a32249c3138e0f05760b4471fd09d19d9383e4a4804326d624a4129851912e6076c707492798362bda43bc2bb00ce01a492382d5184506c60d8892708c221da708c6d72295383e0dc8fe89b9341fc1a782d89b2f1544a1386f30c01363e62e845118bd0b1e1638cec90c71cfc4314d8ba45e4d3a2e2c5c10b8935de5598429139935a69ec83e49acf2bf421489e0982b13042234037806e00fc01d8c149a5b21349d94c89802a1e924dac9bb084626d2629c41b083240340ff82052541243648689f2943b10a450e4c4b8e7631f25bbc73b0e09255e4438956966350ec80641eb890e50d2024c3cb078e0f340f5804916ee011c625837d202e0dec16e871b0e3a25244b98e8503fe22245984c4b83d6405c5bb804703d63a1404d8c4b06fa0dec63c871903f634b41ae4c4b83d62ddc02389491d0a312c024897304a614644948e570632101419384791cf5312ea06884296ef012442a4b6d9a32345c68d8d131a2a189c0a64b65869e420c18c4b43854a2d0a49ac5c704ad07ae1e383cb079a07ac355804912692cc61ff85c90afa107c4848660926b34646188d0d1a2e343c2a0862716ed243e28f85171ad11e063528f2e83d701240f58077079a)) (q (ReplayFast.packedGroup 6 0x3f5610d91e49f8f43647e393431faa1c7c39185bf0b423832601c3c907960a62600cc01180543a60be90e59a0621d282cc2a320b11b6618c86d904f143761248325065a04bc7ad926523f2011416c83350532165c299830d12363df286ccfc704ba0a8c169828f068e02444074ec79f8e4d0c12e82d31d8d435e1e790690529435696392bb141a0d8c4ea50d386c62aca868c3b30c361062864c1b50171431632c813b217d1e7667987511a61112e1788f2c884336ac3ce842084df028c225826f0a6540c664b8757206142fe45590b990ce1072859c419083601ac93d4903987634fc6548bef120634aa685cbef021630ea22dcd3918c2116c6a145878b0e34fa660c2ef04e108c629c82308b0f2fbc65485871a5532f642f82788607342c69e8cf9060634da65cc6b520fd1b2e65c86cb198214e465e50a5a05e001284ec3fd090a0b6284dc203083e1f8a80ec2f705f60b5480e50959156107a849c5bf20f642e418c508d989a414462e5087911a3e92728c02b11563942841cd29216e32ba804d009142d41ee153830b14ed41e6455888f08353f9604b8095000929c65388fe4a0eb313485b8c5c9e8b20947a2905ea0e32f9c8278bd888d311a44d4506b840221ba6e2ca651b8a452a832d06f18a5274e3318926938b05940c38da088d3274c23489c49bff01e46ff4fb99f723f9282fc5d305e9416612f802aa0ab0ed41d883dd11ca12ba829c7310d5d3f067e09152a09b348469484531a45044e08983cea0974c5c821c45526352f2601a803f179107ae0f586fd1f7d41066cc8fa90a0940fe8308d28a07336847f35037933234ea5c0cb81079d40c620d8419020244aa816c491089140ae2488e8aa04f31b44c84c8b85ea080c1028c8aa03b080c0ff81e4a0370bdc41282f50e461c842e9812f259540562e982f8a02732a48278d22a01732a469f828317dd40262118429141d10863ab8271260201ac2104fef893e3a2a013c4ff004d371600a83d91ae637147234f9b86ae08047cd409f8a8a027a310c6210e4922ae07e88aa9fd701ac20f49cb86263aba111c71b04451a8e21189ca877b0ef435146219cea188266ac1d902ca081c664c0b9030d331666284571991333e8a58ed89997204c3824cb98d96151c29e8d7a813f027c4734c6f98de09d2602cc05199e32e265dd251236932e665c8cc0980b33546658cba98034904600845318093fa638d8fbe8cab437c95a835906ae19548d14b95802a028c1ab884d17293f9e0079366999f11742288cce9f8700ec83a4fbf8e3e1c8c24442fda01a36ac17e493b9276416a7dec5730a650cae36f832a9f6f2cd45928365163522266f1849f111139c60a88e709887310c2ec40cf819e22b27d2c6dd09ad3cbe14b8e8891ef0064881456783864e441858fa480f701ec47b85669b8b080c1ab4aa7943613ac4e448f791ee01ec14b8e89154d23de03d86328fb7365489c85328ec334646868c9f11ee30c23accfb71f25198682d86e1256917d6409870280f7169c03d45c988f210121c7c73d071e18d212cc58f093501ee7978eff00f617dc79782591f2617246428dc48b933bfc797807b04b219840b182dd063600542fa930907fe101405b85c920de49fc0e185048cc34c2412c893d1d0e005416e83ff049e198405b800d0ade05ec03a407b9c96153c12c818d04a62db4008802d127a37146868be519ba30c402e87db00f634643ac935f0ec233b416190709e5f3bfc6b68e891e5d3ede0ae80ce86230c4426b4f9d9cb23d3a7cdd0bd06ae080c4514f9382ba22b206fd1850bb5033e06f80cf1f1305ec738491d89d24402057c0af12393e0e0099176957f101455f83fe9eff0384068817a9eeb066c7b8d2791fa12dfe24b8e78853b2d8414e8b7e9e2b343464f8cf7209d132e24984ca954f188c553425984b23c542d94f4993d227741b289da9e47270c2128a7e9e2b168c12c4dcd843603aa6e0cf151dd125364e089e906d6276a159cc31058633b212cc2590c460acc14b92fb0ace3a246868be519ba345c64f803327f5159e97d8623188e159a3ebd051193d0ace12c862b0c5a163c24d83c505651d7e1f88f90856717dc3eb82b3186233b4161875e85670acc7bf8203037e37147fb47d78bee0fc47c882b31ffa25347bf425984b218ca234c69321f109667a48f2305c2153c16e858f078a254c984840507fe02dc2e48e6f04b21f5c257890708ee11a47f1865b061a0ae23ebcdc10fad096639e825909ee373489b47d7893e0ffc2e480b7080a00543eb8f59266e3b3c1ec802b057207fc28280511db51f5e1ff80b7002a0afc24e824f030d01863eb80609e933c8c797c2bb0c460f147974f4793ba27041b889e89e5f34345f28cdd1a32343c01a8e3d0f8a1f243a588212212176c68886ef07de3452791cf230afe024c7258f5113f626ac20284d921f21a4434989f51eaa27aa791c5a71ada3bfe9118efc988f343466e93fd1a2d159e2b38c469bcf16c484d4c439bce0e721cdc2050735309613d8e8917bd159e5e28c43006a30942b38efe9e173df49a783269dff311c4bf8c42959310945644071863a01c2119c39d046625fa2c6c0e50b193bd610d821113511d7e6868be519ba30c4676838726aa3df401a805d1c96344c3af8d049dd7150c8498246888b4d542224cdf8c2a337a774c32520f6) (q (ReplayFast.packedGroup 6 0x11a234fc43102e2155412483fd0b7a18041119003049606cc257808b045600549bc869f07720edc24c87e310de02c4103469f8aaa09241fe85bd0c02088c1258015093a08040c1816d226a06c472f82b3193510c60b8824b0aaa06cc257808b086212542498491242a1a7c1e7859705120c9c7aa84688d3f155412492a3064e4ad423484f7263110c604581b302e20fb426c824b0aaa12bc00a843107720ec41db8497210e1414466831b204d10c60d983ed09b212bc9bd8431132105c6601808b036605c4257801507fa16f419683251eb63f9c932804505320a3c2a58597078a1a7c439827908d2127499b906a8d471a8c5554889a59e13a426d94228c8f0bec67d82031cd111a649d85bf1fad05c604581b3119e1364257928f065a3d6c09f8fe7008a0a64147857f0a96165c1e282550c8e09e499b8e4b143e05c423489b50e62370c1b68a048c8f1a9c444887309ee191a467c0150bfe17ac2fe874721b923362f385f90dee233a132c6a7111244c413248539ca20efa0d9c8530496155412483a3093e022c115801516ca0ff42de86012006088c466846f0636056481490151abe165c0d94d5f8aaa09242de86010446357c70e8421802a0f1c74284209abf092c00a834310da3a141ee910f1c9d2336111824b07460c9c811813b1c6e3f5c46684cd07c2165c3828a7710e221b48128e1c96cb092c2aa8249093e022c1f6847909fa0c9c5b28d5e9ad70f147c84d5f8e8e032498c8cd58d5239b25b2c0c9002a0c1418390bf250e435454884271f6d214e1d1849f01164a3c1158015065a0c9448c813f08de05ac0ac83fd0b7a214c814843316ca152c2cb83cd078a2304299828f20060c2412a909502e12d9614c8291011229dc05a80b1040e0ce48d6485382b205ac16c80b711ca29dc147905904c62d9460945dd893e0c9c811813b1c6e19642b3831904c609961328d008843179c2fc9003044615f40d9c813119d022e72b808a82e32ccc21488528117022c0d984af002a05c48038421260a0cb40aa85dd07e203440eb81dd030e00ac66a8ff70772304c7c845dd8842022c0028171200e4c146cf85dd0aa60f041f490d908362bda2eec421011605c4803930508eb0b2454c442182e2401c04581b3095e005423a83f101a2061c6af85550842335419385dd0bce088c81e92b5093a0ee41db802b061e14ca2eec5550192232c4e2899d21e1108600a81b3095e05c4803847501a2384c1fb81871abe0fc47fe85dd064e055453b88711c3a0ee421045dd88ea3ff400a81b3095e05c480380d11c260fdc0c3808b1abe15541f8893b1ad6179c11186610bba38726b5d31901921d1c9898e6d1be2125c18c801b04f23e426afc32d03ae07740aa8833040e00ac035828e99ab00544408dc688eb09ec0d984af090611d41e583c107921f62429c9ab13d63b444fd47d99c9630c468b8d0f0fb22f9223ac17103da11d418d85551b3e022c42989c520063cc461782f8938b4c64064889a90a705c40f6831b0116071c429910905661b9a429c08b02e21554871447582e207b40aa8da3011606cc257832518060ff42de88530bf2088c3308299078e29dc24e88bf08e9214e60193190192230414c829101120f1c53b88bf11121b62330c597078a40820b8c08b036612bc1f985030e8e05c49e08005079e0ec424b8e6d0aaa09b680c8af682e3140c3a3808b01924c6427c83f907e60fb40d984af002a05c42aa824b1196485c88b826d02aa43c43308e1d078e3a147c84661878a10861448f9084db232c2aa93131be2005425787472632485c88b80c9064e0c64090912682e30054196832502aa077c0ec826d08420f340b8935b05211086147829926b6152c430911684db077c0aa90f711020c6466a82ab1389022e72b866101ca17f42f585ff057606cc25781c7002a1d1c7df8853261a401c6cf8da302aa022c169831b000a378c8968ef1219200ac1dc8075084208c4878826d1ad6392c4698d5f143e274e4e98208846309cc68293d11a36344468b8ced0abe18fc118512d87d21b9a045c1b3095e198400a8853261a05540728da31b3e401c00282d9225a3bc42fe90d901ca0aec0e38c9f1862345c725808aa25b0fa405b802b077201d472283cea1272f7c57b485381ca0aec1f9885305a63706002809e90a70fcc6154661836600542f585fd095e21cc12480e50bfe0c9472b87471b823efc6cf8da3213e127449d86590cc23f5c429909324de122284fc3c72259370695b824903b2077c0aa8165095e03942ff87471b82387e84f828e9b8317ac2fe88730492304c01582d920b20a9c6e08e1e8367127c90780e502d20fc427f9023002a06cc81e8e37064d06ce0b49319019206cc0fd9137865a0c9c2aa876b1c6d44d61fe90299cb602dc4589029266600ac1da900c83d316f446041b383d206cc0dc844ca25f04ac24e512d878a0a6270ece1d052d027e6868c3119da2f9404f8d1aa24f34346188d1b18b6073423188eaa2370e6c1a251179bc6305c7aa50d7a1ae044c14a5115950e442e21489c2a21316fc9128f648db31b641924ef5842e3bd2179c2f323b943de12e8f54a1e714843509226a1e3174c42682f89d2b424c16c40cf843e033c74a8ff11f87023c46c46e79a2a33b46188d1b1a1a3f0c3734ffb9ff62f7a876c0052031436680c8e9f2445) (ReplayFast.packedGroup 6 0xa64148909f05b2022420c82ef1b4246b419c832485df0bbc64045e58be217942d188830d891c3e387807921a90e4e1c98af694ab50141964a3d876635ca501c3cf0eae01ea4dacda31b3e255e03a8956934f499451e816c92af07b46cf815512ad2466443813c8e1b1c3448c4619847218624d1c6db06b526460968aa49063005466c42c5858a20c24bec1011f5525e60358cc0877b186c1de496784062c8a2e1cfe525010bce2e182f2891708ec24549598472326249fc3f7134524967f2897c81ab003c06a400d8472003248cc69d1bf9186630c9274919f08ec4b348cd95d631ca380c23b182d1bc600a89248bd313dc380446588ca17a2351c2170de10c4639d8f8e8287022c2ff902f0e8e0264254801507e6050c28283111d8e452435188970492110e16c828f0546246c7be83248623022c25485ff028614141f983ed205e1d1c04c85fd0bd6129400a824905b20a6484f828f05261b9c36e8443119a25e472c8f9d0621233662990b306264e420a1c143011521be4d38ab083cb07947f888ad036a3f0a42fc30d145d1f66532841b061e22aa393c0251aed1b9e2a588de8db3187c05fc0bf1ca11a8e2cb829704c23872149c597079e15ec149465381ca47e2054ce45079e15ec0548daa88430cb47ad804521ad02fe1da909481530c2444b408b8152474c05f85550152022c46584211d12194c30085bd07c20acc19e4653815202fc465808b08423a24329824f05760df41bd871b0e3207ec0fe8dc107460f041f484af09aa127490a8a568ca70aec00283f3013d108612484210bbb0cf423ac43106e60822234c37d281e0dea210c55504920f842de860087c30df41bd871d20690cf68e48b3282e30ff41e08418817f05c405f80050152474c19e93c104d90cf60b880bf0bfa001486c8af682e302a400a837d06f60cb438e81ff083a415420f40bf8152022c8e9837d06f61c740ff909f083e10c410483730152474c196832506fa1c9c38d871d06f607ec0fe81ff213e107c0458431041202fc064931918062ccc19e854b118243f47b7836b02e10cf61968325025e0f3c148808914ee0dac36c841102e102fe50f909f025e300c00a85eb0bfa21d419e857f0b2e0f3444b828f1b7e09541b583e11b8602fa1f0cb630852280a19ec3cf052202240488a77197a217c06985211d2907be4e38429152d05c621489ec82d711bc81640bf936a10a452a40a9815205c41e083c7067a05ac7448ee11a1a30c468d8e4b224e316c231800b017d05ae054833d02e20f141e383c10116005454c832d064a40640978af707620ed4257891908de23940b581ef26c6400c4cd433d82e20f1c1e080a905760cf4744835385a6027a19ec171078a0f1c0548015065a0c940979019067a038c069802b076a2bda19ec171078e0f1405483c10bfa17fc192901901160cf41fe801515ee1ddc18681e0867b05c41e383c50152406448c84af07622bda0b8c0a9011605c42aa8e89067a3b846058da7079e16ac97993c10ada50d41fe8025222a10c480688b105650cf605481711d12155404580150bfe17ac169824f0e8e0cf41d183f307d212bc7df83e1093a485419383530cc10f86100820519910d4e862937a867b02a40b882bd800a0b4c15d827d9d12027a132cc311a2a074c37342639a06446a0b8c0a9011600540b883f707e2098c75b83cf0a963a7c13f8a6504ca3f4c1964265927e308c15e8af719b609f45f0426387e20fdc15d85fd05aa00141e78e9f184505c604581711eb60e9c23a417182e20e8c196847908de05ac0ac81ef802a2a6489a843282e302a404580150bfe17ac2fe8747065a0c940978171095e05b49328e7b1f7e0e9c13183cf04fe480c77481ef285e4de4a0f4263a39e3d54802895920fd05c61968325025e17fc3a385fd0bd602a4045822b002a127c1d1891902d6098c1fe81710b5609fc901856d1dd242540f793af285a006405891ac84c717fc3a385fd0bd600541828309112e0ff40b88e9f199e2cb41f08e4682e300141e740a9811608ac00a817107f202a413182490aaa4dac12590ef1f061a7c7288265095e126493c4265878a0f1c24f910e84c7427c05441b386c22a52054c17107e20fe40458015036609242aa936b049602a4932826502e206cc124808b26d60fe41fb80a924ca06c462d8d1503a235da054c17103660924045936b07f2155434f8f8321de092c1158015093e098c054818b24f102a6237849f01520fc41fc9279064e44dc2ee833d0b2e15f2131c49f02e206cc124808b26d6029c05490ef07f208ac811831b235a05c40d9824901164dac0548adf06ae45341fc826305120d0c1118a911f6e108c943426381164dac0548adf06ae0fe48a683f7079e10845488fb7084a43520d9c171011606cc4678f8323f20cb20d9c1b308de0cb20d9c49f02e20fe4045902302d606cc7e880a718b243bc11583251ee246b419c8e1e836705641f8822b002a17fc2f580d30e8e0c944728a771c9e0cd42cb8c1304be098c44b83532166194c3104171836612bc0b883cb07820f24234469fa006485a132c4af064e4ad478c905b04ca3d52330c025086111a6241827b0fb110c655584290d4505c60b8824b0aaa09240d984af011610c41fe85bd10e6180480182230d3e1254248921508d2198419344698aaa0f3c74283271afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c2a88015015203c41f483f307ee0b6415082a3057a4c9c1a788970c9a193c267832302a624e40e28c7a869f12b454d42bd802e154402980b901520d3c07883f705b20a842fb85eb002a0af400290191c963d221a7d3cb0d122a6c892834f064503c61a984ad002a005c2a880a906a619bc42685f700a617ac15e93cb0172001480c8421063e03c41ab883111021dda210c3570172005400b85f700a617ac15e800520320d4c2a880a90cde21349e58825203a0e4e150877686af001400a80170bee014c2f582bd06a63eb433e43538152005400b85f700a617ac15e80b90aa21a2454d91250c960c8c739834f06a6463c0ae835718361dda1abce7713190d4e00b85510bee02e400290d900a602a43448a9b224a0c8c1a7864b1ce61ddc7a480e51c950d3e72b902f06f631e47f381fd1b5d02a600a80170bee014c2f582bd017215440b583e907e60fdc054867d21a20f2c13640a9874e00543448a9b20ba449432590f3099e0c8c1398c1b069e0d4c0ae8a7101520f2c6854353800a327c66e8d1717ca392c7c0434f9cae40bc9328cb902d90af615e82d38cde22f215eca9b1db105ae61580b98bd617dc00b801505ae0c8405c867d02d60fa41f990d104c707b4330416b817212b41248005017200542f580170cfa157c33788bd0d5605ac6868d1725f6394c5f2416b8172005c12480050cde00542f588bd063a0b4c14940b9802e0c84127824905ae0c7416985eb00a617dc2a880150d122a6c82e8ed9014605ac1f483f304c607b405c89991a2d02e600a837b08d242940fd81fd03fe09cc09e80b9005609f61e08074846340dc4b9416b85a6005c2a880530d12028c2fb824905ae0054118827d000a05ac0d8427d85a6005c2a880530bee092454d8ed920ba0c84127831d04fa322c149d3ed079d09f62a8868901462a6c76c905d21e609cc97d93d108b22b8a118c0170aa2014c34486490bee092454d8ed920ba0c74169902f06f611a425781fd21e609cc95e823080a7005c33a844f0bee154415d801508f611fc23b827d04f60924191909f00a64c3407183f10fb241d480981d10861014e124855105b216fc4ac86e705260ff4148907b016e014a13ec4a9002e19d433f85f70aa20054002827d05ae436444b83f121a22bda13ec4a9000a005c23b847f08f619fc2fb8551002a4afc6c3827d240615b415e8747069e232c19190d90e4a0d443bb434f8cfe1d1c2b792bf0cea005416c831d1b8a198215ec0170bee11ec23b92bf002a361c23f86750aa20dec0ff8a3d0cc109f600283cf0af60ecc118c0050bee4bec57b41e5824a19120ecca9b20ba3e9200bc5ff0bee005a0b5c21f02ba0792067c357217a2502054c9d913c227744f489e70d26087480040919bc63b742574017802e022c254801701520e9c1f480910bfa00541e583c1019e232c19290d903b1033e05483c107960f2400b808b07e60e9c1f483f7012217f42f580150eb2033c49e841b0cc1033e00a82d903420c6c76e82d9063600543ac902f0576033c4be892702d619540d8d287085243520b5c209143e198c18140cf82a60054747914d15ee4bec13b8575202a09c2054c0cf11960cb406788cb002e022c81780910bfa00540d0819b034643643ac832501521ddc15383931d1d033e00b808b094a02442fe801502d608c404783c7065a0c9c7448449019e09f40d8872684fb0c9c224801507da1f64132cc6d124d08c60b58091057609f4196416b81220aec0b582311d120992118c017011602440d18161002a066c2fe90d905b20c9406980a90726122a0b5c0170116068c1fc8352828734e422b8d428123092460192b7002e022c8178099053200542f586e70b2e129404882d502860ff43a3828f0342066c0b5823120de3a441a7832484630a84221416b8bfa17ac7e38d0310ca0d12048c28f0bfa0b641fc80e301ca034c1f892b7002a068419280a310d6054c2248e54802f129c00b405384c241fa00bc5ff00a64adc1968e89064e05ac9e584a3095a112400b81b10792014c196816b064e128c22493cb002a179495b8e89095a005c0d883e903da471c0b88660802f07b400b8025139a2abc54f8a3702ea4cfa029c0150bca05ac04886ab094612b4029859307921b0c44b82bd0c760f141e4800505760c9409784491efa0c3432982d91de223a405b906f180a300448d900d20c233ac57b4053802a17940b58091095a4f2c15d8a33238e014c02882d30aaa3a2418d842107d20f042f5826308320d64118894b041108c6002801502aa26d480a8230884300141a9c2bb013d014e00a85e502d602442568005064a4064615855307d20f0402981d98fb22bda048c0150b52092444e93471466471c251909f18060c94048812f08924b940729095227e42720b5c0150bca17ac0b583ed07f20aec0ec82d307f20fcc1e6809e83b3005445e82d90b521b0c1e683c5064a0c346298f7d22de488c57b416b87e60fe415d84ad02d6076400283530659076695b816b895a128c8e38a3307e60fb41fc81d9000a0f3c21092650a0a05ac028899124c505ae192816b09ae4dfc10191131b9110861f984ad03b200141fc82bb06a600542f284ad03b200148e3901902ca05540efc0bf15ed076625684a3238e0fcc1f681d924ca0924192934714ee0c1c21041d987da0fe412481df03b2) (ReplayFast.packedGroup 6 0x80419390e72072021406a430f8aaa3d14982889512b615547a285bf112a06ec73488cb0036005451785910f31025e2aa80151d12013418780971dc616fc05586d7087614049b583f90c32186a21dc25f04c2217c299430f809a3a242aa80150c06451c2e9809326d60fe42cc861b050e097c13088870056126c0aa830f1b323b8c17c8205190a10ec09e461b912a267417d45d38aaa180c8a3804d0c02271496f83f903fe174ca20936a8c07185490b409792c60fe42aa8015012e21343399002882b127c0894097809a451c17c9015133a4daa014c0971462007c014911484eb08a40a7c0f7165d025e0148a8704ea025c2148423138629fc0a780f91b52403a014c093012e22d40148f23074e053c7ac8e511f062cca13ac27523a629f213ac603151209d420a8093150e127c3128a828c07129c13ac275082912d64428dea882b270c04b8429150e4fe41e4802884eb2a040498a87012e108c53f814f01f2136c6d48a84812f025c3178a86812f442c0498a8704ea108c53f80f907623c5c96c8a85093e2a0426d809684eb486c54186030c262a1c39a84291386007c07c8a31082a09d45448a690d2216049a090f9070a210441d83a90fe6204496c901f096a2a1220ac415042e1c743178a870852108c4e18a7f0c36185c07c8487151626d48e18097100a4a5c78b87f107522a0c7a68a79078a1c32317c0930c263c8a20ac4a7150109d60498a87084629fc07c925b14fa09d4544862522022a0c1d8849f25b23084540427581262a1c2118a7f0c2e186c2d4871d0e4622d46fe4097803e09d404b800484eb0f6454283d10c262a1c39a801f1462085c28388010fea3fd453d861f1162105439087230c5e035c13a8487151509d61ec8a8507ba0f4445a86c904ea12e4541842d12c118be793835c829f053c1ec8a850c5e00a454387350852270c00f936f27ca28c41d48a83042e141c40281f30fe210bc8da8a81094e2a22317c3db116a0e9c1f480bf00360f041e4841f26de403484d91dd138610a454393f91c762a2c3a28a7d06ca1cb453d414f82be10644e18429150e0f04014c0931e46184c45a8029146212a4540814f09b2136c4da8a850be61c3c9ca414f895a2a242528a8309522a047ac86130126270c10d88b5109620043fa814f27f22a2c13a841d289e07fc10280fd078e3a3c0d3427587a20f6454286c91f31053e7ac85a70b1e0f141e6892104ea01ea014c0931e46184c4e1821b029e29a403c862f08320f441ec8a8500522a0c251849f15122a0426d884b220220144008a7d0eea1fd4a128ff514f2104453d402981263c8c0a78613138629a403c802915121cc46e9857f27f21a8c545462f94d2184c04989c3116a0ea41d883b3078a2a0c0ba8dff267e2a2453e87430c5e149c28c8b63a69e31f20a7c0931e462d8c1d8814f15052d8e30985a702b629f49fc841907b2403c880414f81263c8c30985a702b629f44e1814f15122ce69a58e169667136430988b516660f641fe8fd921a20e9436e4b33950a403c26d85f314422a02592c01f1e722c92597c01f000a0472306c2170c192cb600f8b25800a0462591c88516712c6e11591ac9633198c75291c295e70a24146807a848700e41214aed8066381a575c23902f60adc15a85d328712ba62998e11224524ae495893a9563140c0f64aaf87e61a7a556d0691fd609e2555d0511a492a968288d28820b018c08247d984061f62550cc1917860a0c61e4a95a2022bba549c8e5078a4a5251ec73114790d9e1b387fc94ef171c15a4a7188fa0f3a524c85b195928f639a8b48946f0fdc1fa870893ab036c63a44e189c2330a4adc0210616440a49cc6e925910d9e211893906ce2a4c1b08a9c86cf0d9c1b68b6e928f1dfc98c876a9103007c0498a488f0312546b246ad96322cba2b5c53f0a6e351a04ac95b077d007e04a801e8abb402c98b8420803f2eac00f452586821e04761415782ae2b2a291c30b0fa9007e04a801e844b11241944167928e0bf200fc4ad044a007c08e921d01e603d469a401fa02e059c1128093023a487407980f5003e4ea47a0401f803e089490e811d01e603d407c92730a4a3d0200fc16702320fd4112811d127a0f2425483f71f66388c90e804b01e603d424588811c92488c08383c11e82148c356801f0ad5148e2918ca917de157467149b589d2139c54545d58a6e189c2ea9090931b13141fd494b846e01cc0154523981e334c6c285231b2125065c38423172124e65928a7f06c62c6a48dc01510262dda48ccfe9093923a66c988e91af614fc6bc48e98a6e14e46be40a39b76028a44ec53f2131225e72e832691030d041a285791de521ae38f87191b2d028e051853290cb1dd43f88f2b21fe46d22bac21d0ae91f66102813d11551c9e15482da8e1f21f498846c5942a137450d46b58d6a2bb426e8af28d6b0d841b78ae88c8b2a845cd463b8e1e1dda310cd8908c630a22fed10d13f917c62f386e68bd72f8c84045e58b7a10622ddd00908522e222bac21b1ae115be00a802b1232039a210c4211a45110e7498be688433d5c65443578a062dda1a9d4271f790bde7838def05ed0d3e556842513a90af62dd8b7f284d05ae10290e481e3509c31040178bfe005a05cc0210d6a0ae2054c4af213e1272029c2610521005e00b80b9180605aa00bc0b900a6)) (q (ReplayFast.packedGroup 6 0x226c23f83cd078e17bc2f18fd1014e012c8778c5900da005419293c504562c6c7b88d0306120ce428746e3871a01ec2d3862b0b1e18b438082768cd7129c0b4847d08f23f4405683fb113618ee23f808a8abf061c48c450f8bde291424d438d94e201ec2bd83be869b3cb403d416385f231bc00c806f1b8d01b6025816300da3e0c44d816d094e058c0368fd1015a012c44d8f8302da11e423e8321069a0e340b1806d1fa202b4025889b1f0605b423e832100f63b2423e8479093e3a2c1fd89631c9d0e360b1806d1f06012c44d816d08f23f4405680a721de316418d8321002a3adc1439247049a127c04585e3278a382c58d43439d160d0a1a6c08b07f501b60b1832100da41241e485971a1a01fc68d406d83ae0774025801502aa03440158c13069a3cbc0eb81dd009600540aa80d10056304c0b1834d03c60e341f5806c871b0fec14b8c0a80db075c0ee804b002a0554068802b00da0d360eb815503ba00540688832860716ec104836f0679058e1248162858f341c1a68cf2858b078c384426f9d3e4eb470542659b7609bc4af416386360c8413282d105ae058c8e990b51a3634649e886eb170610a4506416381ca0c6c0b1832105a20b5c15d82c70e120fd41f791f1060633b468c8d051a1a344c22b82c4858f00140258be51a3633b468c8d05058a113c0b6812d0e5a18ea0b1c31b0642099416882d7058e153c0b184ad04fe16ac2af84a51cd64f441c642c7895a0c8416b82d1002a058c12882c70696028c32a855f071b341468d8ced1a32344c29f838c858f057416b82d104ca0c848178d1b27a233b468c8d170a7e1bac3d389991a220fbc384406d80da0f3a132c2d70c663cf4132831b05a20b5c02581530a1e15c44178f071e5a0064163450f84ca0f244b0807a84cb092418d82d105ae012c06982650c660b1e4a988b91cfa18547314265800a01ec1e4863284b70f341e4807a839332a461d82cd1a8104362e18016821307449f5407f8a9e08d41cb865d208a042403f809315e601ec71990491c523aec0078c5b064e30c41848f2d039a14cc13286e3058d01fe8228be5006a04248a887cf0eca1dc42a7807f2456412471485ab18b630c472584a7279616942964109a08a2f942a2845708c611746898c5b1a2a41240848e4b138904268f881e3113501fe8228be50512337402e827b006a15148a890810f8a1f3c3e581071c96043408487910ee21d74414807f031a28bc682831b18b607245188d190dd619ac40a907d0a1e096a518c09707e23ff46b54a2f8a8a197431f9047102a1aac375808b1a31271613d828922e6017466e49c38e3a1c8c3158eaa83bf00540ef4897802a3dfa407cdf30142415a3c9c04d06591aee20c82f3083514a636186bb1d55110e5dd842914510d6e00f85e0862f0a644b44117822e3f9418b849f003e129c27e900307460fc4727815f1d1646447fe8f1b101d0c5e2ff811709fa400c7f2855524560a5c1d183f1093e2e0208bc5ff1fca0464221871d07e2057c066873f1fca005408b873b01263ecc18b8e4523223fdc72f8366862f3f9490e8fb308861c7406b80cd002a179c1d1871909fa113c2cb86e70a520c5c144809726be397c5498896862f035c066852904f63ecc00a828f0f263ff4881825f062e0d6a3c9c1071e22065c13c4443888613f42f38793002a2c9438286d10dae1b9c6b68ee8902b151433447938bce152c7f28093243a205474c87932751205691a8e98888713f440a8704832f01647188443032e45cc650499da182340a4b1c54b002e2db42d385a90115258600f8017002a067c0cc8087177a49e405782dc92931ccc8c447f38cf61fcc5a3459f8b3e2d1a490c05d020e49f248bc46f1cd522d602281a32429226e0d0801f1ee922563b18dfa908308d4128824f05460c545a148258a82310a3cdce4d069a1e6c3da8374901f17847b14631909a4a2a2fad2050c61167e00a873b0b2a167c2fa47ffa78e29823f9c01516451e0e00b82e08e1b1bec37a867b229616aa317c62f01ca4c541908ab08d471bec37a934f1d6118be2ff947c8c3722a413b807a8c331e041034143a09a356c0a142c79a3230c41638d0c8c0700e40198bc28bc309ec87645d38866009401445b982ca015a2ccc73d0a9a1bcc2f0862b130e3ac22c8c49f27190d46068880e861f06b4759426581aa155400a8da716da094c0078265079e15ec6d5830f06a24fc43cc92671fbe0efc81593e32552126a1a8cdab0aaa00541a8831d27da16fc3d588ca86a336ac2bd83270612256444d8331127a128c045430f8e461c8430f884d0c0640ac3c142658aaa2db406a80151d7615c413289171db230b42ef8949064d099606a85550ae22db430a862d1e16126a06ac0d519f618542aa8603002a213433987210e3a1c1428184fd07e616e43918fe304ca014418d901b0cb63ab41798c7b2539099633983270cb20992155cd1518b630c46868d050ffe346a06ac0d500aa01440238555002a01ec1558b95064e43f4339884d0c8d0aae06a8055008e01ec028855505560c3c18e830d104a43f41a88b7701150c3e00a830f061a213441285bf21fa50d427e88c91fd212ba187cb95064e1bfc87e42ab927a3a1c6df883081ab155400a93051e8a0aac18787230e3a1c84426860305e619cc18687050cb639a4517939109fa) (q (ReplayFast.packedGroup 6 0x7c067834b0f2e49e4467936b00c63e8a067c02700d208fc13d92fb063600140d2804704a6145c0ce850102ae1464982829f002a033c79a8641133a041493c88d8820b09ec97d8005205e30fc0824157889e24ac636410584f64bec002801f080a243427f81b0819f09ec97d8005034a23a400f905b063204cc6368021020a0f1c2548157019e30fa11fc27b25f6001401381a30ced04de5138429177101a601392fb008e09ec002801f002a01a40368677010e08fc0d2819d24f2479c09b802a847f001474488e9003e01b41e380cf800a021c00a818d11ba048409d8c6d1a1a3a5c62d406984f64bec0028069003e005c48f4069a5f6011c013827b000a068c33b801f002a0c2c0438017054e00aa013c29f25f6011c13d80050ab24f84817823f00d2033c13d92fb000a007c2568689004e06c2067d2fb078e033a2bec1e121710d669e88898819f09ec97d8005003e011c9f0829f06421564817823f0d0a005c03484a5019e41bc16e827b25f6001400f801507de4bc47c2857d0a664e041ed931f08b2249a067c01514ca0fec2818a0c80d30d6497d827b063a011c9f090bd047e1564002801f002a1c7c39086df0a6615f403483b3019e005c49984c686b309ec97d8005002a011c35b939a847f09ec97d8005063a011c9f0902f06420a7c00a864b0c9a19bc33a867306b208fc6df86b7810e250a11fc005205e08c4043823e86b324cc1ac80e5046119de13d92fb000a0634606450b894a112214fd2fb008e09ec002801f0c66005c982423f843e222a001c7b30f6a36cc3c58241047e142c001829e8b2b152c35e86b70b2a509c33b8e6c90bb403445886ba8ebb184c8068ebc85731d747b990968173005429982b90db602e229ec2891d3d0bce592801685633f948a1414f90c2471a088c2891ad903ce079814f0576013407b823510ba3d4c1018c71060e259a079c2bb01ee03cc101811128123d4a088c14f009a03cc07a82bb063a03dc10281ff0222233c158837b01b63e441f78709152104460a78235009a217409d80f301ea122c15d831d022203e41e28297181638a4636851525f60efc049849f15e9053e15d811101ee03cc0498cf705e62aec53b814f12ca0a3c07b82bb19ee03cc29e820318d114f607b82bb19ee2aec0798967056203d429e49658a2e147c2ef85aa8a7b035c4b2414f857633dc55d851f01ee044407981ff040614f46568cab0c4e14dca04814f02222f6465580f501e6041c646897b01ae00c42458c4c8a7b14f40888a7905962fca29ec5430a7a351253cc2bb19ee2aec28f811103fe0b2c53c805d029e339a53cca7914f5053e14c814e94f70b2c6a24a79820e45ea3c1cfb12251069e1e581a68b4316843c14a718b622092535c0e523b529a637a86fb1ce929162b88ce08c8708dc416861521e6190a51fc491210917d62f985f4946322ac20d474981ba01b21c3c38700be1d22517c54102111ebe313810b0f5d209e313882721952826504842916f9083e10790a6941b10c4493891d0b7527163968f9a913329ac44c8a96936b396c45893911a9513ee27d90ac92c71d5c79683ce85db181c176495b80f24ed2422c521231e09da3aac05f0ea917562d785d48d9f20a4422414f829e3bca2cfc67b0b3d18c611c863089c71b3c874430f89c60c3a04bc2d7012d1cb60dd872c85df01ac17745899fca162204ac093012924fe10e928f003e3f520cac203032924de23d8d8691db09ec7fd42338a6e08ca46fc27b21b1217e00a885e91bb010c83c44cb8996396244fc72b113d08ee11d90c48acf3ea42b342cf859e2ada3d5c5510f551d06309874116c51fbe51f801f13ad1b9e1ec815e897b12f43f7901e86ff14cc1ef837e854f0a9c16e45a181260b8404a82d88a0302bc15a44418b42237a178c02112b639a48814095812a258c46e801f0b7e08e42ff8b250156025c7f2921d022e0bc470f909f0532097c2a585a90dce035c257802b08822462178c23912c602545928ee301560fdc7f28fb30dae23b406b850105e226d41e7893f00e6122c49b49b58bbe3912280c9630a020252476c5f9012b258c04a82d51fca386a04ac8cb0b7e230487e8553012a23b44ccc3f9164923b669f8d23195242c43e7878f1fca41b45f74095a1fa154c26c8095032f3b8c617409589b243f42a99319019216fc46088cb12c6266446e81071fca0f3c08c82991c4a0fc464b8f19012a050c4768969077e2f7c0cb48ed893e23b204ac491012926669ea89639ffa2c9246ecfe513321be437989630aa216fc11c88dc933315442e190fc91bb452c46e49638aa2258c87e8239133204647fe8ee31f6648b4426499992c6154487e867b0df21bcc00f85bf0472261c392848912b215dc727496385aa04624b0c0f71061257e0858bf0916700a44da84eb167d214627f8a34902b154400b86008f4f249c27382088f2300248b947719fca005a3aac0a1005e042c1c687548ebb14f43138db910a1100e20384028e03042c8c545d383da174a371c20303fe079a335d03511650f560f68028871b1f443a5805f08120f541d6435f8c9a1e020e0c205068a37ba0b1c16908fa11e47e880ad07f619ac2f785f31d9211bc0e080a721de012c31c8c59002a127c380838d00f61b8c2d3862b0b1e18b41af81628e0305a423e84791fa202b41fd849f0cd6) (ReplayFast.packedGroup 6 0x1e5439b91e10d66197438a868d0d1e18a42e685d10b9e44849f2822f084625c2117c513045a08bc14242d58b02087439b91e10d661c54348868d0d1e18a44c089830ba2173c28942618106072c8808ab50846121c3738ba6823b4c2c04140f381e604720e5c083012612ac0828b5d039603dc1bb91c52829072e049826116d6072c00f809314c2385c3dd883d0f5a1dd439c831909462ee480886932791072e00f809314c205cc70b87bb0fe21efc39c80f7042a2ebc88087831e9a0ea48068ba5081e07e48e281cb1565098600f82610d3a1a9c25742618126385c3df88090f761fc439c80f7220209845d291c5156622945d9848709b21b547ee809301ee47145598fe51f4e385c3dd87f10eea1ee400f8a611bb22ee416a8baf06f20e1406b8b2c870b00ac21f895c86f309a475f42d5842a05d430491b50396383a130c01f0126298430f9337201a2ebc1d483b3236a2ee43d2859d1bd5097e04184ab161e024c59d8737003e292c85587bb0fe203dc12f91c51166440212fc01f1496024c59d91d7266e2cdc12f86251679097e39d801f1496187c99b900d166e0ea40ba848f1e9a1a2c58a84b50e49041604182d5277e3f9412f9191020a18741bc425f9fca098412e825f070a23bc1e48c9f04f63d5c686438585320de607b91c51f6623340d943558d6e34520d9c37719360db40d942f59ade262a082c0f72322041417a42d585aa0cd67f2808301262d7439b801f14a2085425583790f761efc3ba880909462d643049101027e13647138a8d06e222945b085e916b50b56041809316ba1cdc00f8a51042a2d7c7f283790f7e2024312842316b22d5c07c8e3907624b64546891516b5020e255808305aa0e0c5a98093066a25041aa861f26de0ea40af83db0bd22e3c0498b910e6a03dc99b91c507662e3454f898b114a16744028deb0fe23d345b343559e26269219ac08305aa0e0c1aa4083a02e2d4c19a8b8d1fca024c5c8872f01ee007c52c894122da046430f900d192e0ea41f88da907de0e1464a808286ab170c5934335a66e024c4a042d5a02e2e4a169c9cd084a2aa20d7c1af13dd0ad624282dc8553150c78f42a18ce6244211cc45b0472317c2298c6684fb09841ea423988b611542308d3c8463369419e41bb9fca3a720dbc5e11df9067e0db939a8137026c32f80ab033e0a5c772893504720ad4130867c833f026c32f80ab04722a6c8519123056a0a64126824b12020d5421d829681370f240cf85a92712192c2a6905d224a428c0cf827b02f608e40dd82bb05a2295402580e525723f9c096809b09a60aa20ddc0ab224636fc6cc81fb040606ec5ba8a5510e23aa456f419f8a9a02ac0cf86770d820f2454d90a3271216ac82e9123056a192c3248ddd078a40344cf88a12561067e1e482311d721534715817b0156428c9c4819f1b3241ca118c0e5054a1534715817b0156067c11c82d2833f153454d8a55271216ac0258fe7062a4d4403d417b8cba08e400f855d205e1ab4118804b033e054c0bd82a10db209f42bf90d510b210949928b8a84fb08e405582310aba0b443568bbd05aa05ec1508087205e40643bb417b85aa08c411c80ab033e2ef485186ad0aba0b44839808700960c7c9c88bbd02f62a6c15d85050d6e0cd41398393074a1a244d1820304f90e4e9119012866b428c8ce8edd2712155c80c901285ab08c411c80ab033e2ef485186ad063e157416882bb04f60214941833504be41cc9c883c90a0a0aa635b9012833f1574168819f23d208e45d0866f1121067e118831f04723584055823104722ef41c980ab0aba0b44118804b033e0b5435586ad205e0aec11c877705524e4433e85051f720eec2c343938462021c055823917790b56013901900ce09c42458ec4833f1ab4118855d05a20a8418f8ec505aa009c80c897900ce067c42742d5a05e1dda118c4ad0461026e28283ef013508c6356855d05a2428c52a85570a9a0e4c04c855d0d5a428c1688a550aae15340718393064640bc05582d5047218cc043802b061604ec118439385a2295481782bb232640647dc839320e6404c28283ef094a159a356c0e50abb007c055919b095a007c3568adf0aba295235bc86f09be13a42758bb68abb007c05586ad1fda2b7c93b84ad21460ad42a682990a9a007c8778f83153640642528fb9210a15741f78c9724e51ab625690a3224602ac0708aeb1b320c2c3448559064519de36093890a4e3664891464185fe1974280c13f064d0f569a98830854f2a44153434b850e035218cc2151f190a9e014829f9c321ab2132c2d1049e094411a830504c908fe53d8caa8363082c8d94199a372182c17f865d064d055e17f91b8820b3f9473f40cf8ce61a0c29940b3802e0b6a057c21f12dd01a641c802507a9009e60d827b25f6001425692fb04f600140238027010e01a47f1801f015e15649f0831d002e02cc25484a50c66249c22c8d0d18fe341462d905d263e049408484f71a2902ce1e592fa815f4bec1e592fb008e09ec0028027010e01a433b8fe3003e02bc6f681570952249a057d2fb008e09ec0028027010e01a433b8fe3003e00547e680af005604ec25484590c66249a057c005016603ec4bb4069802a06640cf8153177a02bc82f4027a5f60f2c0138069047e09ec97d831b000a069402382530a2e06742808157260a)))) (q (q (ReplayFast.packedGroup 6 0x179c87240538de61be400a83490bce452c43083108007099c023825f00a6071c18f800281f7011c05486ff002a09f407d80ff149e28d213ec26700a6011c0548551002a09f417c4267808e02a437f81ed04ce0c7c12f81c7000709ec37293d119da327c001837486930a4414c806724e1099e02380a90dfe099c0f6425f808e02a437f825f03da10cc133c31f0152011c2a886f30df218bc00a8f312212099c392827d8ce62132133c5bf0aa21c8c324827d12b1097e78d8053808e02a42a886f90c5e00547fe8ee30b7e3cc4327895915d2014a054c0470d0a140c00a8f8506ae02a489883490c5e140c7c292691fe63f243b680470d060054a2988750da6172c05680e110d902a6023867b071218bc12f839306f20d5c2818f850d0619cc0e380a906420c7451a80d107aa099c0908c5b1a1a307c68a4267863a0c8400a81c710e2099c2998d9518b6343468a8d0519ae410c47f43d5a29e0ece9e88c5b1a1a345422f8b1c8153005405481dd03ae05540688a4f1066304c14740a9a8a60c8c82d80a887270e241bc804704f61b5c0cf8f6287130de40238389063a3d9a1c4c5030c5e3cc47cf8f5286f30d5c13d83eb0dca0f241e08d191a22345c2ea8d0e86af140c0238923180610121a8c6730d06219a162c2c51df23282162c041007a317212fc50310d1011e28180470e11079e24588b8808f08bc0f3804710d2088c00a808b096e22145bb41e7808e1cf42d3922921d5021610f81e72276080c0428e868467189c01a8232836b304c13b418592ea15e413b88f71bed011e3178185002a097c0ae821f103622b41968ff1036a011c46c425f858a17d4162822f002a4ee412f808a858b06141a88005058a2ac439e904907920c9403d857118ae18ac7be85ec858b0b149dc435182ba22b4822832c858b0614162834b82ba2ac2162c22f0a96022c2c98503123506160c2822f069601b40f18155058a05741928ecd16ee1c1439e808a86970cb474493b8830b00540c2820303fe038487d80a703c6293c111806b108506160c2804b0f25061600a8185110e0d4451182070e1207745b8434981a2293a0c2c22f0032061451187091d120cb40728dc6866f412c6c79316863331b424a844683330e246ae41918696369a0b4c61521e64c0403d405d8e6226ac10b817300ba05a4402884b09b206444fe8ef7005247b426f89f313ee1b5445b4191909613643499001128a13744f9802913ee06e446841698d2605cc39887750f5a20f47ff8337018e4f2403b82550afe0a5c4eb405d8d2605cc398821713de05a40cc83490eea1eb441e8319032246e419b860b018e4f2402e80310c7e118429c8669234220d21a4c9ef0f76385a0ccc1731d821834402813f033105a6349821720020dc44f9802902d20d244fb84dd1d8220140ccc7ad107a06621a4c3710052085c349900113e606e427a835709a610dc1a4842d13ea366c76043578dc20d944f6434986e200a427a81b909a610dc21689f50dda2c4a0bbc177100a20043f8875323be1a520a4c1490d8216ca0a4c5a3238e052219ac1c105f22912188c54d269e14ca17ec46d147d0b562a886f90bce3ef2142c86b242e095c8504261898a186212fc8c9096d08662a686c10b55072e11184b682df20e47258d1917ca327c3b085430786382402f8d0e82cf092416d408d84322522042c015011a02140574105810628040b3810516a61d0c2148b5d02de005c2f98b0f16c20dcc7698a8c82df059c0418a01085210945ae853116ad04160b38105161e0dbc1b6836116c22a345a8867b0dae0d5a082c10502ce020c50080170a6209820b3c0831402086c0e58b53020a05bc0b341cf878a0f243ae83cd00f505be866810503962d4c3a280831402097c402877502de01e40e74261884a2d5a12fcb5f020a020c50084ab084a212c5ab84d90c260ec420c83d916b613745b085f3043b1c3c383416f820a072c5a98745010628040b781cf884a2b5c71a8b5682df09ec0c6810503962d4c3a2808314023ffca12842502de2d3c5ab86a70c260ec49bc944f099604ec1a4875d02b5072e08281cf0b4e072c5288b5f010628042128b570c264fe459c910116c22d6426e83b116b60f64a2741cf839629445af87330106280410c810515ae385c59c9101267e01e44ad87bf084a2d6426c81f7027e1da45ab810f076202ec0e78ecf0dc62a320e5c0831c2e1efc4048a01043204145af842516ae184c2528b590d22212c4a484d90afe18dc9fc8fdb16c213745ad4167a0762942082cb5d010610a450040f78afe009a041c5c3020a020c12f80f706de2c041b6836114de3984571411d81762cb207bc11d003e020c12f81cb043a1cdc14287bf101203dc0b38261128a2d820b3c083039603dc12f801f023a0a143df8809084625145d440f7823a020c12f81cb05aa0bf407b816685fb0dbc5b042d5823a072c7f2825f010603e416a916b15190b5600f8285043a1cdc13042858e6e42ac1b78a6284c31efc404850701ee471478e86b682cf108c8e28aa8823b059c08e84ab110a121c2ef4167845e047404184ab020a072c10e8423066a1cdc2f48deb25d61efc4048167155222945d14167a01a325c17e816707660f6c04a86d7062108be7f28baa823b3f945d5808304be072c372821d1c2e1eec41e87bd1056098416a8581023a) (ReplayFast.packedGroup 6 0xf341e2814f090e005c1f680cb0d7648bc57b916f01aa488a065c3f9013b0acc04f407f8cf2072a037c1d11a2900ce00d88ef26a209ec1e48266805b01bc01688ef013a04a2016c09d005a0ce40198289065100ce19c814b006601fc065809d005a15c42d5854f0651032e03785710b4e09dc0c484ae80ff0274016806f0ae216a40bc82768067027403f802d00de15c4019827703020ce42b882771e5a0ca42a7824f19be129c2d54033813a00b40a5806f051200cc12e8329093e2542019c289013a00b40fe82010ae200cc9ad409d879201fc016806f03fa080411b809d0312060c9a888ef07223a44065816f01a636dc0c3409d80de02749a8814b031604d413d88ef005a045204ec54d00de08042b8823703020ce404e817f02560a247968643008619bc29e412b8a9a1b0419c802d0256190c74f417f8c9a4214238844d0a6617043b5409d813a05fc2a686bd030201fc0a5806f040a0a2429e8f2d0c5a337c78384af0022013415281cf120d027619f87250ae208dc18885c70b8a060403f806f013a00ac069839a813b0cfc3928571046e0c442e3807f005a0274116828b1b6d08b611b8571067e1c9418885c700de081417c409d80de081414482f880ff00b4037820503fa15c404e85a704ee062419c822d0222316c68281250b4e302c6868c3118b601fc68d838b08b223f2116c57100de02742d3827702ff0ce40c4832f005a08140fe8c9f1a0a0f246868329071642c47998d12813b15c404e854b02fe1b045d683c90a7a06ee13d8efc82ff00b4037812911de05e619c8326825709ec08a409d879a00b4037809d0a9e23bc29e83390d820c9a094c02d065902767b3809d078a217490e833c813b00b404e86c119ee0f244c7409d8792027413d8f14813b15c4016806f04ee2eb4019c339065100b603782050ae205e47968277005a3c1c0198841209100ce2b8806f02f23cb40a5802d078a08140fe8f07109e0f2413b81bb0066027415285f707fe3c0c3ae8405120e1f8204ec57100de3cb41028f0704ee0cfc11b885510923772019c09d016e34445f28c9f1a1a343c0198549073a0e343e2402d82f204a403783c90ae209dc19c81890256012c028854b1072146448b8535005a0cbc0bf8cb3196a32c4799839c82ff091c83087851a9223cc6a8412b82f204a4025805100de04ac1e4857104ee0ce40c4832f046e09bc35586c1094e327c6828d0d1a36199c8308d130866112c255412980de052c0958179079215c413b8339031206ec796823700560f14094826f0d82129c0bf82a327ee0bcc16e417fa0920c92094c09d0a6a14642a6854f122e2f9464f8d051a1e343468d8d13006608b40948457070d05e61448c9f04f60f2477d414b833605e42b88c11051209ec0c68c5b02fe327c689814b1a3505fe2b88c1102f20a240bf84a9044905e62b88c11051205e40bf84a9210a066c13d83c9022b327c68684591ead032e065811482df09ec00b816e8957245c72c86c304fd10ae0208bc8807b00fc01e918080d30b84034436995f60da45704243859a090a0d9c1b30855125e43586f9269e0b5224ac54b27a5123e4cd916288c7109c5d442fb990a0bea22dcdbf1ede110222ad00d20c9111e76b8276887f1c6489f42b98df21c92157cfd711510a0e14182b8807700ec01a80411781090e0858543048638243c68009112906fe15381bf1b7e14cc1578f6e8877118c69243439bc60efc2bb8342886f005433a8687105910d69af80111f99103e0ba91be87ab1c4c1754393a20e37d21c4c5f90bce0bd21bcc0951e210dd600b82de80cb0e8c85040638346018c032903886af006477342f985f23cb2186c30d064d0d2e00a8e5080bb27ec02e89ea869300cc5e7427d807a09f2154c8e309d6137c515427d929e1e343b787850fca31ac21a84e51bb5099e6868c9f1a3624b462d425f8922133a10ec4cd131905460cd81a124f2005444d8dc700d605420f6c163036f3e0c8fc419f996e42dc6a941099a2a343468c8d051a26316c2a08129021104ce0558fec81530f6c532405380a6328469380330551014e01a904f1491011e00a882c80870b8c255884c8007005402380030cf604cc0c280a907ee010c02981b6830b1bcc37c8599199d04ce0018043000a02a402386830cf6014c11780150266078c025815525e2087446f81de8267000c02180530a0602a43728f67000a2f9468c8d15193e316c0188f9720ce34341f58d1081ff31341658c64808702a4023867300a6057419180ff0a06057410f8f8528a628d47f08e8324f204cc02187e900ce0d1a07fc05302ba0c8c10f80470d0619cc00180150dfe514c51a8fe11d0604cc69685e70f5502a61a580470d0a1a0c33d867300a6000c317822f002a001405486ff0df21bcc0f6831f1e6212bc6f182c901fe219c43d833c81ff07b40b28d9f1b461c942448185092e16fc2de89568153000c002804700a618bc37281c715620c7c79888391862327c68c8d0517ca00bc3cd8de519da1e3472d876320c63442029c0030c5e011c1908c871561000e02380a90dfe1bcc001832103da514c04b86730d0a067c18e83f1207a014c37f86f90de60fdc7fe801501f6335c00d927105aa3e4207dc3371a2a4f446888b7b1a25014e2a8801501fd000e07d804701521bfc00194530aa219cc00a805301ff)) (q (ReplayFast.packedGroup 6 0xd744eb87ef023a13f4565411d81262b4439a81ad1d46200c3bc811d25c50d7643f83570be61cf4014821111c213645648e3b0c2615fc298887d03161c943458ea70cba315a1abcacf0052084426c8ad50a0a0d5c79287f50b150d5e0148ad507460d5c1e8842915922b44818944f078e01ea1abc9d706e22b1c0498ad1020e1fbc13a8ac10c0e0d5c1c1818a86af085c44f8691093e2b321a5c8610bbd0a766a3843b18c5099673384490fa906fe132949c82b7007c0fd82011ee23a1a07dd35b052d025e07d834b009a024c319815b0f3218dc04b873d1ffa06fc62c835d054d06fe1a58633012e3a2413d93f1037e0134049806d002a188c068886d18b6343468b803f12fe4fec2b28cdd20d2343a0dfc34b247103ee1a592390c2a482430987210696024c03681bf000637c407d86330aaa011c19383f90cb24c0c24087171a3633b468a86ed053903ee0df861524121c841a5809300da156418e8047086e19343198df107e2431c1fc80fa837f184438e804d0126005407383570ab221ec1be81be86af024c92187210c2a48240268c5906ba1c741be82a68697169c6b64041806a01045ec4349806a0e7a09ac6f9026909f6229827c8677184c1a54151803e054217bc00f06ad0bc6020834885b3153c29e40b388da02ca03fc20500fd0af66c58532854300541bf429f8a76436a146c2d90ba5093629382bc83b34e2c0ec42258a9a1a8a109c17d0a49028e00a80a28323185417b412d8db6217a059c20506bd01fe0fe878080c7018c253847f0165018e3b88063008a068c03f800302da04b4178407f80c61dc41e3885d079a01fc05993cb0b660c0a059c0630ee20f1c42e83cd0b7e0f2c0d1808b0f320cec0c8831b0f3e3d9203fc3cb008609ec1908efc80c71dc40598391071a005402281a300860a7c1268191051a0c8403181eb0542022c9e591c7042608ac61385e5134d018e14f8043051a09340d1838d03da0e441e580631fce438c03f83210722089214fc37501670e441c680450346010c14380b303da0a847ad829f23a64f2c85042a1894e18ea14fc433005205b47ad872d05420a7a1c8c3cb008609ec1ce828707210e7602185a705220c8400a838d116a0c6c1e393f10f32196c287438d8796010c13d83cd071a188c1c8828700da311c61843919e363d8a1c6c015071a293c1e38e570006453400b8302871b022402143759c3e010a19dc0431c3e0bbc4cb804304f60b247b142258346022a021c7710086369c1e683cb000a068c25484a5031a08943658c5b1a1a0cce8e68d1280cf0f6481840438aa2019c0218771242e21ac06482570d120ba6254800480870f342ff800500ce010c00f802715ee0f1c0a54067800a068c2fb89290be60f340218551079612b452380270229010e3b8892900ce154400282370086068c25684a905d21be4379812b06460cec6e74237846e14841998276867f032498c8d828667149c3278edc85d32114344429b883a1c84794418b83162c3419f8a7505360dcc569429b867e29d40c58b0d05360dac573429b867e062c5868a7505360dc4578429b8b86279c2148b091ef207ec47d801723b21f7c6df882c83170dd40c58a5f1611062e1c88ad31f162bc41ba8b09067e29d4108838d1c2e1ee43d087bb0fe2121c7a18ad90c0e0ba42438f4315b21eec3d687bf003e290c14d8e5f1d5e4bfc0d482ff15ba0ccc0b9818a85d3121c1748f7704aa2be488e936f27ca2b741d48f4d16090e6e93492ff0d4a1a84232439186ea2c2452f833f14ea0db47c58af0871b0dd45848a5f15ce0cfc53a8f8b06c62bc21c5c4fd08710e1e36a84f3116d0dd604989e71e1a109457c433f867e395c578837506de2b4a1bac003161a0dd452f8b091ef6005c2c68af1081a2bfa1bac0931612108c7898af8867f000c58640f381e6046217cc73f21863e843814043808644aa179cc37178630f461a8c41154214e4844881721150b968188026857302ac93b42b3880a11e43f083fe854b163c3be423186ea08c2151c07304590a2e00a8a30807700ec5e38bdd005e3072137c3fd07fe020428242678c9a3852127c6b90d7e39b2103c2bb20c102d681980b5040d08b625183be83d70f1c14b41cb867a40c4013890483671d5c980841e83170b940fc418994ca106c326864f0fb1060e2188145009106060d98c9a80c711e4031417f94d22a6a0bcc6ff0b2a11dc850416f889e4c0c7408142829719cc42e86f90de61bfc2fc85e7002a219c532848907d20fc41ec8685088a34541598d0d1a2611444864135a69e2442095c6f30571044e1e7811320d1032e95a88a6810317fc37f86fd0102179c00a85f918fa17cc065808b1eda140c1f983f907da04ac094841d192e10648ee83c7013904ae37f86fd0102179c00a85f918fa17cc065808b1eda140c1f983f907da34346888d1b1862358c8b087c50f9e1f443c7870b193e04a42038c9712fa219c3f38ced086a44247b280991b3a0a5a094c431067a03561b685ba81971bfc37e80810bce00542fc8c7d09fa007c0f584ae810317cc37e86f72296005437f80cb1db20f1404094351332005c2f383ed0a5611047be80d51d760c9206ac0170c8e44247c84081879a0fcc37e86f72296032c76c827b0dfe121c04583f9031a2f947258d0d0102346a065c5a9002a1bdc37f85df07e6) (q (ReplayFast.packedGroup 6 0x747f281810aa6155404e809302564284064816fa6e205ba0c0c12b0126027428e80c9263218042de82b103ee48ac0c041f7803a3f941e781f704be46da0fbc01d1fca007c1fc8f271aaa3e920c0c01d1fca0ac4049809d0c0216f409590a1019247d40b7cfe507fa036c0b7808305c623b40fb412b813a024c0958fe503020464744822f1fca007c08c80d71eb506067f284951fca007440c8093013a147406486010b7a2c847f2801d0946443a095c551049d027604e80150e76179c2fc801d1fca024c62582f510d615cc40c409d80063e2c111809d002a266400f84af0bce17e404a8de30256085c1e083b7028614cc4e58180825700747f2801f1aaa04ac95a4223803a3f9400f822322863552111c999003e12bc04e900327ca005400e8fe50126085c1e0814301060b8c8348119184a0a5c57a42178bce17e400e8fe5079e24641fb9220813b179c2fc8015012621ac37c809c84174c6471041f794de2c041b98aca8257024c2a983f707d20fcc7938946813b007c2438685091212ba00ec01d090e152c04e85930bbe1c7c644409d803a024c04e871b0e3e333c0958673002a17c2095c01d013a2664111409d83ee00742438fe5003e04ac04e859706f2082c14482790006046408b8fe70659082e592809d003a121c09581f7012a045c7f2801f078a12bc00f8003243a0a3c24e824b12764a74193409d803a121c0958fe5012a024c1e48e45078a1d7c04e41f7803a3f9404981f7275239147d3852b068d07de00e854b1fca07dc38d920b0bce3e9c43a41f78b2e07dc00e89990a96005466541f7803a121c09580150a55007659280930a96170c98980c90a3a4c647f2801f01b6035c066820b03ee0cb41928f5b091603d41e2834b093e3b647fc801d0e8e33520fbc0930b86036c28e8fe5012a07dc744420b8126170c98c86c11db2036c28e8fe5012a07de7d9901708b60a9a0c9c6c115360862063c6f90d0219c4379801506a501860c98a4d018e2d040fb869104162d2c0308b3b29464cec363880516562c5c3f88411203e103c58f842d168a0dac0148ed309f210fa030c20b169607dc0638b410326293410b835f16560c3c26c84ff09e2212c0148b45100a200436481ad097a1dd43f887ad107a1fd48da8f2500c22c5c208839080c306b436487310d22085c935942520220e5444f841305020b9c030430f86be2cac1878e5700510c3e1058b4b09d63452105c20b16760d7c595830f168a07dc0c98a4d018e2d041c0857f07461cc410b8865100a229400180288703082c59d835f16560c3c5a281f7018e2d043488193149a43e426f8ef700510d7e0fb87310326293410b80c71682385c3dd83a3107a21942bf9340861f082c1c38b3a841707dc3558193018e113c25741f796924f2c595910103ee000c5a584e7041507de01481f709d2082e2538b3a83ef4404595419389522cec00f89f9018e2d0410d830f1696470c40087f503ee00a41058b1f1d6a0d945a28b2b09f2064a105c1f7005212a459d801f13f2086c0638b41061e2d2c8e188010fea20143f8833d095a2d24348820b1ebe2d120fbc4a9003e031c1878b4b067a07dc5a283d906d64e3c58f430f803e0cf400a8003005207dc5a284f707b23c844be888d011e0e9c0adc15b07f907de2548b3b003e0cf44fc842504360d7c0d680c7168210bc27486570d22215c4b5880510020ea43f887a10fea403424684bb061e2c440fb875107a9082e21784e70815064e88f8b4902ba12a459d80c716825174a258b1f0372215c5a240f18afa35ca063c0c7094a2932063c0c7042e128c5a480f1067a127c59d8193109620343e08e171cae2caa0c9c4e709b62d2c7b08b4481e308bc063c0f1169600a406383711655031e0788b4b0052064c59d84a11692146c402883d0f5a1dd4395820b162e40440638693284a09542bf807727920a5c568420b873a378a0c9c02901e22d2c1b58b1f005205140788b4b0416104458b8b2909462d22078c02901e2064c8e98b2a832724742508b3a81e32d241c68029083e113c27481450cae20144008803101a1dd43fa87790f82385c595873f03622c5c2088f551f160e0458f89f903f606ac0c992e315a210cc6e58b450daa13dc79080f11c8510ce05d84b108224e3458f8ff507a20f04137441f893e2cea1c6c6a7162e1a6c38f871b005205cc51e91ed16761a141c6439d860a0e461b58b1e871b1c0c1c1c0810e090d7e2568b48851b0d742de801706be23041e7806305190dfe22184dd17650a3600b835d0b7a0fb41f886010aaa217414643758276408a1afc3e906bb106400b835d0aa62aba1aec017002a0d740a7886101160f3c04c804286bb146406480810d3d0d5e2aa8e6c86174c64064855519a903e6605807b14063d2c719402b8c460e8c00b8af7023a00ac21489e28057188c07c8af7002e163421489c103aa27a4015830b0d9900ae00b858d138207544f4801501a6038c4a68f6900560c2e1e88f250fea20044a2402b92fa434401588e512861cb41858fbb01721a1c19340f98852075407c411d89e24e4a07cc0170b1a3d1a075c4d9023a13c427b8ad50052084407c89d708522b2456883d9289e0ea41d88acd01d620143f88f4d06d60dc45618ac508222b1a07cc093003e324c1ec80f91e2e12bc1c1848e823b00a426c8acf06ae) (ReplayFast.packedGroup 6 0x2bca098ab281b302bc1078ab2815f020c0018bbb03522e4449380af14c203645d7910109b2056a057c1a91722000c5dd821f02ba02bc76d822681b3020c49381a91722000c5dd817501b2182409f910109b2137451a81ad176503660418a250ee61dd43f6880501b2043a113c36516f906c60d48b90815f000c5dd80e500c202bc1b78b90835306a49e58bb883531aac8e9902f1776395c55981a90cba29845dc836b0a362df440284110eea2dac3d881b105fe14020d4cbb914c20dac28d8b7d100a104441e8b6b0d26414a0adc4dd272e2eca087c24d176503d608780031566056c26f80f482b73db45c88bb51eda385c5c8410f9eda4c2c5c840af821e2acc0ae8083124e089c00a8ed30e3a02bc7f88f93011e02fa07ac0f51765043e03083731eda2eea00bc083002a249c00b810f17660f644be90d107f6100402783a51a01043e0418a25049a24541348bba81eb020c4938bb901ea12941ec8fcb0fe22ebc96990ce81eb020c51280f507b210945d240f589ee020c512821b021e29844938c97272e04145d780ed02ea03d2087c77f09ee433c36a91d50106289400a8425174a12947ed897d04ce33fc46283a7011e17fc0ad40f58efe06a43bd40d9900a020c512821b1e3a0f6408280ed0ef606a47908bbb128a373455984d905364e5c7e58a0b175d02be0418a250436034407080bb002a3dfc7c484ad00ee021c04c83cd177202bc0af80e9124e043c3b38003100e009c425806706fd020e114801f14c22e4410a8083176603645dd873900062acc45290a9101903665c880f506e22acc00a80d8835b0f6414d40f580c22e4411781ac810703d47f29259010503d600e8fe5045203d459d80dd1e4e10043bf84f9282903d611480f509f213dc4d240f5857608a400a80f51e321ff2114c229003a3f9407985c31675020e00a80f504e22acc041941484e3005407a8ab3003a09c45dd85c306e60182138c6d51c8503d611091c5115e162407a8a4e8107020c171801d04e22df49c88f0f0e120c7c06e802484e30d8c5c8426f944a01e40c6827b000a2f92134c003156506ae0d58268849f1cec33d859f049e0e0a0d5c003156606ac5be836d07362cea134d1d3172106b61b68ab28357000c86940ef944a03b408280ef174a3f145be81ab156606b45c891d306d62eea0d6ca2501da04140778ba51f8a2df486981ab8006395c5dd83651721055e0d581ad16fa2ecc45d939102ae2daa12fc97d0cd5093e36986d1112228ca0d9cb3104e201ac0d9422395da045a0fbccf3058630ea0ecc1fb03b1060600a82a482f310241e9416f8b2e05e400a816e82f30f342d383c50b52007400b81f7030200540bc854d04f6205406490a1148e02a423f833d08ea401c068885128a6082c18e811484170c8c2b7811100e907de0c085a7003a005400b81790b2e007400a8017067e438406741818b4e007400a80170b2e16a4032816f8bce033a0afc16f02be2bbc0c0840d15f9057e111816f02be29040c08afd06e20dac5778ae508222b6c0dfd24f2796062a0b7c16f15de2c2c001820b14e505be8e98b0a82bf060457e81f714e6093c58384db02be279410d821f02ba40bc577816f161612b40c5884b06ca198c4028ae522ce20f476d8ad10c1606fc56d416f83ee05ba127c1f714e606e427c944a83ef07dc5858f6d15de082e0c0891d15f907de817820a8303093c0c0902f148106060c08b0b03ee2514402883d0eea093c253818b0e560dac572841115b61a4c3d881b10c821aba127c1f703022c2c105c37115dd07de105822315de129c0c5815f03ee2792126c4dd1b99088e72b8a72823b0e8c08e421789fe039495f4181894e0604105c4a9148107de24f8b39160506060c5815f13ca127c5818b3923a62bba0afc15f202e2bba0b7c00314e5057e0b78a7302be0dc4585415f8302057c57e8685003a1c220c0c37709b22a520b7c15f0f6e2bf20afd10109d208bc539412b842a32ec8534117a5ee2fc206dc6970cb5035e007801904d2210a063c5170a4e16f453240c588ee15343868192813b20fc067400ba8061f3c3b281cd018a002c43b40958952142a00ec5c3013a04ac00e84a70126031c3a38b2501b60fc41d18fe5093e02541858113184a0a542474095812a024c063851d164a033406b83f9003a3f9404e83a3079e3e9c08b8723068e0d1417b894b09160dd208bc093018e14747f28fa7164a036c1f8812b003a02741d183cf093e057c7458341060a0a9a04ac09d025600742538093018e1d1c59280db1fca0e8c1e780950aa2180490b824d06560a9a063cb25003a3f9404e83a3079e129c049811710d61be40638671002a1c8c2958b7e825700747f2809d07460f3c24f80931f16082a04ec01d1fca02740498b2507ee0f3c06680d707e204ac28e80c90532155490b8b2106f20a5c4928e131d1504ae04e8093003a3f940c0871f0e321c8498983570aa604ac1f683f90a5e05bc27c86e103ee09d415341f791da03ac6ba842306d105be117826e8257024c04e81812626154c38f871906ae3f9409590a1019200740b7801d1fca024c04e81812626154c1e7812b003e12bc1dc8d550a3a4dc41fe80d709a106067f2812b0126027428e80c9003a06042a983cf133207dc10b83f101ae46dc1dc8cfe842f00747f2801f1e4e355426941f79332))))) (q (q (q (ReplayFast.packedGroup 6 0x30245e9827d180d032e1fb80c517b603041f983e908d62fac5fe8bcb01422efc2a382450f1a1d8c3b787850fa2169419492b5096210941e940c597b60f0423e83c901820fcc1f4803917ee2ffc5fe8bf90aca028420487c30f0a1d2c3e883ab07a6120c25884b321ce2fea060c3f71789027600a8351092e052a03fc3c510b9014e07793188017150400540478a86175a006c0470a9a005400683c500a601fc33a8673079a0f240b7809d0182057455f889b01360b6a060c09d0a9a005400683c500a601fc33a86730d82032c062400980120302065d14d02ca055a062c09d008e153406e8015001a0f14029807f0cea19cc1e683c902de0314065809b0b41032e06e800d02de0f141e480530a9a005403f86730cea011c04e82db018b07b455f409d808e1b042a68015001a0f14029807f0cea19cc52a40478a9a037400a800d078a014c03f86750ce6193c8a683cd008e0f240b786c10492092c19087d90312027410580e707de514a04ed14d157e3e240ab407f81521102029c07f001a014c0b7816680ff01fc00685a701ba027472b85dc813b474c03fc3cd001a169c06e80150d8219742bf807f143e02740ae92b31efe048a04ec5bb0aea1ac203fc57f0cba1b0406e800d0b4e061a029c3c9001a05bc2d380dd0d8201fc23b809d00a622c41ff91112146140c094800d02de0f2404e805311620ffc03f84770d82444485186fb06f9014e03f8477079a00340b7805301363cfa029c2bb013a01fc0068597079a0f240b785a704f600542a686e50df60af412485ad00a641c204ec00d079a0f240b7809d07fe031406582d1051d032e03f800d02de0f2404e83ff08ee1b042a680cb0d12428c82091228197003406e807f0a06169c8e98128818b00340b783c9013a0ffc03f8477079a169c06e80150d820b648b7825d0136000c37d8225269e469c1568fd31f0650a204ec07f001a165c1e2854d1cde0fbc32789b50492168203fc3cd008e0f2400683c502de00542a680f5080a0fec293864b0c9e02ac084884707ca134c0718201040647ec3f1404787921534023864d001a05bc03f809d01ea059a04ec54d0c9a011c006816f07de165c4ca407f8a9a1b0452380470c5e1934236800d049201fc1e2816f01ba005453283ff07f61bec27b8931088212941be8cd7234e08ac00d813923cd00f601e8c4e808f193423686c10a9a291c00680dd002a011c1e4809d19ae4e04220409d80063e0a023c46d0a9a1b04523864d001a05bc00a8047263e124c1e483ff080a1bec2e28440808f00340b784f700470f24202400d801a1934360846d0a9a291c1e283c9013a00540118a6508aa0f6406540238a9a1b040068a4701ba00540c283c9013a19742bf82bf01560e3c0629203275a0fec7c281a8801b0f141e4809d01ba1b042a6865d0afe008c0628219240609fc9d6856d008e0fec20280b70212043c07181a907f6005480683d901e2115408081950dae0032087c023018a0f240238405013a0f141fd81091c5a0864360810f1535042642e899e808f1b049d68015030a04344604023802a1b042c78023030a04344e1862d0bc60c42011c58f01ba00540238527079a0f24327816906221cf4324807b148a1a640e7809d0a9a042471583ff016e0f9401193911c964352084c3c91a1a04247b390608213011c33a858f002a149c1e683c90c9e05a4188873d0c9201ec52281c1039e0f1404e86c10a9a0424197827726ae003c0ab817b121231ec52a4109879a193c64e8ca7195a01041808e9b1c79011e2c783c9013a15340238e6f07f611dc9cc8634813b027408483cd0d82153434491250326192c3248ddd02b5027600a86c1030a02742b689530431027600a809d033e037400a86c1030a153432e857f018a480c9d683fb080a02b40d483d901ba031400188891a2906a600183e510c6061e50f8431030e16ea0cfc0dd002a1b040c28109033e13dc1fd83d9124e00549c0858f019d067e00a819f013b163c04e419f8006037400a86c1030a0f14084854d018a480c9d683fb080a06540568e5f1412067c9b58cf71219067e00a86c1030a0b6c18e93d0830f0844358417398f6054c0e241098cea04220adc52100f605a40ad4109802a1b040848185021a09649e0415b92a60cd2084c47b02120c7467b8a98821f12a423b847b07f611fc22783cd01ba0aec5358be518b6067c0e8843107b22ae451c82a900f200aa084c47708f611b423f810881eb165c6a740dd81ba024c7f286c10a9a043c1e48e9f01ea38a477f410f821e3ce209fc01f0d0a12bc00a8186821f024c360854d1fca0f1406e816f0792165c08782d9027d055e52384af2146157a09fcf671531043e7d9921d246a033470f929506420c74438813d0ca2291c23688a712c214cc24388130eda172c1f78f530765037606e93bf01eb024c1e480c5003a1012077d3a90309036634e8e62815f3804123408389464e3a00bc01702be020c077902f01b22eec0578ab306e22e4206cc0d901ea005c0af808301df09bc53040d98106005c0af826f095a298200bc0af1566005c03081a906da2e4200bc1b101de2ee406c87bf1012020c51280af1566083442584d9002d03be25680ef17720054127810e81df02bc55980d90f761efc3d6941314c2020c51280af156608340ab81ab16d605cc07781f8821f) (ReplayFast.packedGroup 6 0x170c049836681ab03cc08383a300aa3f9406783c107d64a5c062832118b6042400e80d502d3026c7a940c581e6041c1e083eb252e0fd41d183c9003a01547f280cf202e28dc9968169018a1adc78c8a90818b170c0cc80c48213170c0848028820f3f9406a8299079203ce00e80d501e6041c1448d0d01aa09ec7f28cdd1a3224845f241079a1a035413d87d681e7299c2e1809300c2035480b827b1fca03ec079837306de088455140d58b86041c06a816b003a3d9a0b5c10707922a620b4c5c3012601842118b3482b7113c0a28b7518b5041e00e8093020e299c0af401f9fca007c7274107804e00741ad815b1a3228ec2e18c0b1fca041c1e780730af604646868be51ea601340558a5302a2101c745415b9a32024c2e18a3b00c1055e9d493ad1d3e3a620a8c2770d4e1fa209ac5af0f8a1f243e8882107ae456c258910481b30b6406c8a44825b016c0af41298c4e29c2091c50d211d044e00a800f0e1d021600a800f0e1e021479b410f81a208ac93c4109812622040a291d681f7343468b8d1904662f9206ac54f2455033e00a89d518ee45aa065c73d118902c60078f3a8143003c79d80048123003c7024085801a016a023ce03008e1e2c28886ce80c70f3402dc00f0c65015e00e8062806f00540674025803a003c06a401180860f3a007c5e30bee003c315862d002a0a940088f7d001a0c92008c5a720923c2a007c0850bee178c2f780150f32004404b80251b4e03e4129807b079e37440078dab0af63634299810f06120242012c5f70022025c04285e30bde005401284a5258a02641e7857b0a6600dc089906907da092c05840378bc617bc2714025806e02142f185ef00f60f3c2bd80730246009201bc5f70022025c0428093078e018c13d8623006e03ea008c0a1213e015c05093f1010a17dc021807b140615ec0398dab0022129493981a11d8638bc19891a91fbd00462f185ef002a0284042804300f615ec29987991406374430a8dab00e64064084805727e217dc087812d026a004402d82b70626024604881290685016e04280430212043c03d8dab0be6005478283311fde4ccc0658fb900b504d60f38021016e405202bc0a10f3202142f185ef002a04d40a8804300f6280c02b857b00e636ac30a8dd10a660c54010833b202a49cc05b810e82a304d40508109829202140218108826b427c05040fb9a1e345c4c28d0c814302141e781bb008502161e485b301f64f1405083cb010902861d183c907ee0fcc2fb85f30126302c0508fcf079640641e089030d6e235c6cc86b48143302c1f480a081f70fcc1f48f1907921e6479484d503f617dc2f98f79054d021601283f707e602142f980f507820fa413d80fa804b169c2fb89a1012e0094096c3f307da043c1e74025804a17dc4d080971c96169c3cc827b0be6024c907812d07d20f0479488d301f504b67258d151aaa44fc46940259342092c2fb80970b4e0a5c2f185ef002a00941e7857b00e614cc058827910e60c5494c802110a502c603983fd0b4e1e6400a812d1cb63f7c78387e3205602c43d440258b4e17dc4d0809704964f149f8827b0be6024c1f483c10746513c06e8e4b004a03ec6c084e7069d04a620b83dd07da00541d8807b0af601cc0948339026a280c37888e5055504d62f185ef002a01ec2bd853300e60c5412582988253178c2f7801500f615ec29985f7055e22a432783130902065c18d82990661048e1e280150a661d04116410f87fa13641e285e30bde005403d857b00e6016c24f83bf12d2044c0b5937280b7178c2f7801500f615ec2998073095e126409184af078a35542f185ef0126427c08793e91c963434689852d08ae016c22c410f80f621cc8344109878a17dc1f880970212043c25784990532178c2f7801500f615ec29980730247186c1848276821f025c1e2807b093e0c5a084c3c500f601cc2bd927302a224f49b940fb97fa355c6ac87551889028606a83c1289e0f2c1fb83c90c46268480c818b01420bcc08589df13c24c8c4f440d587460f2408780fb01aa0f2c14c826c81ab035408785e707e6043400a83cb1816400c93780ce81f704341f4809d07820d7206ac3a7021e179c08683e9002a154c09183cb1816035464b897d21a2107407e8533040607fc18a80fa81ab043c2f3810d024604241f983f7067a098c190808b00063db406a84308247043c08680150246125c09a814b0796049a091c1230649049e14a90928247005409183a7025e02fc086833d07ee0b22091c10f07e60fdc1f48123083a000c3304123821e0fcc1fb83e90aa61b8c1e585e7002a24f40918521130e0e240454123927a005429990d1124e060c62d410f821e0fdc1f9810d0aa6485c1f48171021a1772087c553021a43f43009217074e0e8c1fb83f307d20054087833d0f4e07da087c97d04be0f8c5274109846a155444184b70c0103d61d186b6808f0b2c375804681df37545d640e18ce20322061cfc1018503760b6929d225e12ba06bc89b03d9032e6ca9139054a1a9c06b8f5504d61f6c24d83a52622101445f80e1070903160498061157a0db45cf408582ba0212060cffd1d9502861e583c117ea03141f980a1179611845f740a187ee03145df8bdb0a8e09143c287d101820fcc1f480cb01ba02840778bd717aa2f44259817881df2ff40938bec81bb)) (q (ReplayFast.packedGroup 6 0x3754029401d8022003c25380138952022a008c10d003a02f4012800f263200442a583c5079a14a40f488c11db243f404082250b5a09ec1738d291cca34bc5fa8d3719f21d5405285b7188235346748111195d004604e810d003a02f4012800f01924c6402b8043002203041d883b50026245c770814320320fe41f6815f018e16e40ae81550116053c18740c78a0a3d3c21482b68027043400e802500ae004406083b1013a02f400780c918da11247338013260a0ca2060c10d003a009402b80110086027405e800f04b240640138ee1205631b202bc057021a0074007860121fa03042de8297078e3e4202bc10d003a02f42aa93d300ae0cb2060c27b013a043400e80bd004a003c87e80c1046a031c1e78057050e4c0c1fc86212119031e086801d017a00940079319078e01cc151927301150306086800f003a485c87e8601013a02f4012931901020ec41da819107c63c141e3909f03fe08145568107095e4e942248466813b043400e800f019202741e2826d018207840638104820f0bcc6da410584da0b9413a40c7803a027400780170852064c136810d018243f4782810503220814074860107c60ed41d882c1078a0f1c14b825505da1e8c404894506de09e40d082ad268a12ba060c09d078a0f1c007855527a6406413a409d803a027205ec00f0aa20a1204ec00f04da020614680c705ed00760408025003a000c086800f017a474c0a5826f021210a408c8361013a041c0a181b50caa4cdc06041098102000c007809d001e0424012930301ae015c725414b800602f40078278817b474c0868003017a035c0408025003a003c0c2836d2606052c1614185801e061205ed1d3001e043400e80bd030b005c0bcc42906da062a05ec081004a003c274836d187602f48e981870e6a108c751819f100202743fa83fd02860f441ec842d0b6a024a00ec10d039e07b400780610e6a000c0148ea310021fd421181a9004a020400e83fd01ae4c0c0a5c14b0335007627483d107b2061474685b502f210b425184a50762401400e41cf821a003c2148060836b050c98190e701ae3ed20cdc00f03350686214818a833702748504191801e180490b8eee80d701ac9b1825f0531052e007866d0de60b540a54173878e40320a6c14d18c500ce6df8fbb10f100661e483cd00f6169c2c784a502e609dc00c800f04e61a646f7800d00ba00cc016849f078a166c0b08953032212740cd82a71ad20fec51182be833708640da821d0a0a0d520b9c3c9079a01ec24f83c5001e166c2c781611bc616448028fd70cb208b430786350e8a0f7c15082a707f60af410c826082c3016c2d381ce80d74d8c113405d879a0f2403d805d00d6254c0cd406b8792058402e85a7079a01ec1e2858f0b4606840358173080901761e4816100ba169c1e6807b078a163c2d181a10b923f9a0d0c3c9056609da02ec3c900b9066e02585710b4e07740eb802d036a49e460981e682e700b46d041618952169c17883cd079201ec2b8815d001a054c0b0882f18f60c4c63d81a1033605741ff8405016a13240b9431383862d34a0542f18792057402ec0d705761d2454c403d88560bc401e401f858a328400f8cee802b00547e1401d803a0172087c01d021d0c4600e85fc824f0074093409d803a0272063c015018d035e00e80d6851b0074146402b803a00aa181c01d060508c600e8230839700740e5430f802a214a0c4c015031102a600a80a8861700541c542b9803a0ae20d7c01d035d052e00e814a8267007409941b7803a06da16ac01505a90c2600a8350860b007451642d3803a0b4a09bc01d026d0c0600a8f8881e30054078414f802a053a17fc015149d077e00e81de82c700740b1406d803a01b217bc01d10290bd600a855e85e700545de42ef803a1ffa173c01d13a50b8e00e85748593007436241ef803a07ba161c01d0b7502fe00a80be8583007448642bd803a0bba045c01d01150ade00e894c8563005484a42af802a22aa024c01d00910ab600a8e70855700747c142a9803a3bd2153c0150fb5078600a81e0854b0074553429b802a1d6214ac0150fc50a3e00e90ee8503007486a427d803a236a104c01d041109e600e8d7684eb00746b34271802a3832137c01d086109b600e892684d700742964269802a24da133c0150911098e00a8d0084bf00749b5425d803a2b7a12cc01d15ed093e00e8d80848b005445e4235803a0cf2119c015112508be00a888e845b005436e422b802a219a114c01510c1089e00e8fec844b007450f4221802a20ca10fc01d0c71039e00e80e684330074115420f803a26da106c01d1375082e00e89d6840300744ec41f9803a27020fbc01d13b907b600e89f2838b00744d541c1803a27ba0ddc01d140d06c600e89da835b00744d841ab803a27fa0d4c01d13e1067e00e8a0e832f00744df4195803a27820c9c01d1451062e00e8a10830f007450b4185803a27da0c1c01d135905e600e89f482df00744d7416d803a26f20b5c01d13d104fe00e8a04823300744e44109803a2742083c01d138d03ce00e89a881ab00744d940cf803a284a066c01d1431031600e8a1a815f00744dc4093803a285200fc2c1015e23c200ecfe5023203cc083801d07920e8c1e080551fca033c80b80cd07ea0fac94b80c5063a03543f98f850ce604fc00f849d114e) (q (ReplayFast.packedGroup 6 0xf141e4800d080a0ffc48780b7063600b425682450b2626440198455057e131c06d402d801e008c0288011079201b4202847900520b74487854f05b20ffc05b83c504924bcc13f90bb05ea12bc0a982fb0562022a014c011004601b41e483c5001a0c6c1ff89b5187e027a011c00f078a00b423c83c90022346401d802305760034384932d04120fec203802917b232846518035230638f402f850d1bf1008e0088022807711e40b18404805b003c1e280110792003401d802d01ae000c0f1804b19524cb46578ca10082117467b801703262174231402d857600ec1e280110792003401680419a322f646578ca11946039c01a8e3d00be216c3e287c90a1a16bc3a58821075a32942ed842707de1c24654845d032500ee0088d19078a0f24006804700762f646578ca1183238f43e787650ff63244170800f1942217415f8c8304d900b615d903f1a32150c15d802d0346001413d82410f0e1d341e390611a3a42441e68d24805308f41f780ad00960aec031812f00b200a432980410346016a014c23d089e00a48414063847a0c9402ccd190a8608f400680590bc209043c4882120a2404c46a8d2480bb08f408386271555016668c8543047a06340d182f32032041c02c822280b7050c01690828097012c11e80d701a207740eb805b01ae0bfc192892f001a299c083405b847a04bc245831f0442304c911802d1549011e02d804700b6346402e8063207e2fd41e482831a8d018e007823d001a406414c815f1a32090c08b405d801e346411e8c41001a2a8461e82990c4e057a02dc23d1071011e0238d190a7e180c12387870e9a1e24410802d079208f41f3805b0c4e1fac775900b0245016e016804707ce346429f8603048e1e343b183c917e234fc61e81d32195011e01683c9047a346402386270879011e00782e100c101060988653012a0c92016cd0d005a01040f1820701ad010611e883920c100e642e8484805b346429f802d08ba3d7411e8041048e1e343e6880b17dd00b668c82cb216d00a611e844f08fa11e423780291a1a010401690af02c500b611e8d190a7e0e7c85b87cb059a07244148939187100a6237847908fa113c68c853f0346001413d8f571a463484374863d18d619a401c883718661e3c0b182bb0481006665690511a4d003e02d83c9001e011c0b0802900ba0f3449e807b1e0e0afc048873d001a1294031802d0b4615fc00c8c6d011901ee05e800d00ba096c1e68063005a003c023840509b200a40588a45012a31b4725826a80c740ec014402d895200a6023800f00f61b340b083a3118e12140318a21005a006461f802880f7018c058800d0b46163c00c8047001e096c1e283c907fe101410c80df0fc20304065844680c7474c2d180df001e011c058802d0792101405c800d079a11e407c832c805b003c02383c907fe058401688c7090a101415d80a108ee027a016c5a30162037c39e81131ed600140078047080a0ffc058807b12ea1d5c3f0401980b60f2402d806300f604540238003001e101400c802d256623e2065c00f019504560b085a3235d011e0318046811b0c14169827d049e023434883711761039e65686eb195d02a61f78cf0808f0524023402980520c441b881ae812f00740734085801a0cb2023c00f1a3202a4686854117ca016c042844f0162188c2cd83490f92208402380971c560aec71f40478152016c6868be5010a113c01a800d193e003c68c8623008e346a054c3a3010b0214054805b01bf006425740a9810a02c408a814b1d0e05540a782bb02b201ec02d800d015202f452280df07de141404a84d681bf003c311930317ca343468c8c5b265a00c406f4159879248e20aac8972565053e147805b01620f241a6414b82ba035c0368085001e0b6c0bd814b0e4e26240c0805a8297057481d808501621ddc03682f1203104560428c851e0e05ec08a812d012e0cb2096c2d106590456178805a808b00341908045024d03761a18daa808b045406e804500090376190814a808b02241e3847f008a0454006801106420bfc14880dd04323bb415e8167025903769e5837d0e3603720a5c47f079604540089265117e03441ff8485046104b60db8230822b04541e5800d0642049e14c901904b10456190800d03460f3c09384a51d150446686810987962f92083c299203204b2082c6170b9503be08c80e1884a10a454e81611545004e0098092819339ac13240c780221fca02ec00f00b903060078b4c80a7145c02940bf82ba226a059c1fd016502f600789528173003c34c40a9801e4c2204ec011157d022e036899281032dfc392406b804202e2032c519046d015e2a6870c80a7149c054401d82ba0c02009c42f019d00460088053003a1a140078012803b0074008810d001e015c72b8065046a08241b9826e80cb003c064931901020f1484f81eb0aaa232c125921701e2078478280bf00d62ab4101830708e605c202bc00f00ae0434181405780220074254800f00a61d1c08680c9263202041d8805700ca1554125835701e202fc3548203040a0564a08846d011501960078081213e007202bc00f0102014c3a3801d021a1c8c1ab909e80a7129c008401d8022129c086801d001e0044070805300ae4c64032809d08fe12a423685e102290276744826880af0074342801080a7003c435822901de) (ReplayFast.packedGroup 6 0x36a02ec0df00220fec02e80ad2032013404b40d181be0fd41f783cf01ce25a4013408181be03441fa83ef079e039c2f0802700da321c3ab896920621054248808081cf037c02e40d181be004468c80e707d6302c083862719560b2c06840e781be00441e780e707f5037e13d80df0531039e056805d0bc2009c036804d190e01cc2bd87571b5605440a08fdf077d01760088d1901be035c313805d19550096013802481bf004453380df006211ec00d8c0b00c2039c001816881cf006c030825d1ea5037e6868d1914ce345c0368be518b62f3407d915312fe1f143e385630ac2047c3a685090e521bac68d86af063a20ec68281e51021009614b80d7004a3a245334025852e009460580d7002234643138d250a82039a012c29701ae006c01280df0c4e043468c40df8576035c692810d01bd00960128a6681eb14344bf40e797e230f43808ce481bf34642a08627022e30f44af879111cd0206636809080e3035c022c42903f100e637f86fb0dea0fbc07386730d060f9c33d8039008a0f3c2b981e1006e39bc2e085c505be020467e8070808b00e4339868307de1bfc4ca80390dfe1bec37a84fd07de039c1f384f70cf629a42b98045095e0ef415a40458a3e12940478087034a068c0ce80b507ca29b4806852320de0b7201cc6ff07de0f9c37d86f509fa039c28180df0ae60f3c27b8039187e29a433d802701d6026402283bd095d037e339868301bd039e33986830cf6452c065895501bf00dc73783db008b30fc045400f801e011206dc00f024d03660078156802f003c00b40d7801e057a030c00f00c1034600781ca8197003c5d640c1801e0bba05ec00f11bd02e600782c2816f003c1604049801e0122058c00f143902a60078208814b003c13c40a3801e09d2050c00f04dd0246007826c811b003c12c408b801e08d203dc00f0c0901d60078ea080df003c74f406b801e0832031c00f16a9017e007818680b7003c5514059801e2da202bc00f173901560078b7280a7003c5cc404b801e296a020c00f172d00ee0078b9e806b0a2c029900d21a201aa018cd1b074600d468b83c10062343c03683cb004a34643138c311c961f7468883e7059e3452018c0351a2e009468c856b18b6003c0128d190c4e005c1e084611a1e04241e5855b00aa009468c8031007609ec1298d150576006c1f38c310f5e344201dc031004a3464313881d1c960fd468a40359a2e009468c86270796041a00fc2c5003e216c2d88c9118aa3e5c679402985b6006e00d81d50051006e12482d71a32006c01482d100da0aec01a83c918b6346c2b586eb08d60fac01d882310523784689403ba15a36f4678403580360b5c68c8029089e0b4403682bb006a319c375804a806b006c16b8d190052113c16882bb006a00ec67c8d29007e379c1d087c50fa20fbc69b84230fcd00ee00782bb05ae0b44014801b006a3464375803b19de16c41f78db11a3e207c201820880770b5c68c801b0dd60aec1688029006a22742d885af015100d668c80350a2216c46778cf919e600fc3a74035a65a346422780351a52150401f8de9074100d668c889d1a19006e01482e9003500b601a8d14803700a41d182d705a200a407280d30036013418e8559089e00b201acc5b1a0a34340928a2e805b346415d8ced1a1a016c2d88b8501462714533401b809a19fc18e855900da4294234837b06fa07ec0fe81ff0e321c7401a83eb0076006c0168a6c8037003c00d81df00ea009c1dd8bac8077003c06c8292806b19d42e58879005a29b445183bb189100b6236813c805300b40208249063a0b4401a80c70006016401483ef001a003c68b806f06b100a600782bb05ae0b44016803b008209242ac8003018e00d418e8059009a01b402b83f5005207449e881ee80af003c33980031a320fec37a86fb00ae017c137814719da34345338a7080bf08ac0c4810504ce09c473c405980da316a020c02d05a2016402080e50a0a437c02d8559279607641bd405b801e4a1c214828080830164016831d00760b5c68c855905a2013403682bb0082039400780290dde03d410490d112fa098a014cd31005210241e08d2a8083010468a4059805a00ec16b8d1905a201b415d83eb07de003402080519a4633cc69f8c61007e04a2020cc5b08be343201dc2d71a3200b4020803b01ca0fbc007801704da189c1ec86b7001a34fa01dc00f008200ec16b8d1905a201b415d86e500060fbc13c804b03a2348c679803f22fd012e62e8c550a8213ea020c00f0076005c16b8d19005a0b4403682bb0c4e03941fd800d029a33d46998d25014a00fc09a83a08077003c00b802d0ab2013416b806d07d603941fa827904da06241e1814d03a2066201ac31d1d5d00b601a82d7005a00ec3849205001e01b41f7826d083a10641e3893c807700b407282d705a2010401d932c8083003c01680170852064a01ac0e5005a0b5c168803500824cb40c98a630492001476f8b0080830b5c168802d006a00ee1f7800f0a0a09b486f83e112e500d600780170e12481406383ef04f204dc1368419083a0bbc1d4820303fe397c72081a102560d8c1d88b78805b0b5c036802d0e120fd463684f714ad00b6007804d05ae01b4016855b07d60fd4193932d047208ec104402d80da046a014c2c70f39008e011806d0052004416e854f00a2)))) (q (q (ReplayFast.packedGroup 6 0x4f740144027842200640088049017210a478e811d00ce0f6401d8063002e009c25190d1238603b42ce8041045a20140bb877500b201349ee804a803300b4019805b00ae1cc402f821b003a018405c80110092006402580791f0e005c24f811d03aa0104058890a8033006425480168033007403080490cae201441e801900a600e402c8395036603da01cc4a5231e00e4020401980be086c0248067003200ec07b8b188073195c4008f0900a200ec2fd822a806700b402b80b9003a018410b801700be086c001803b2386201441e91870072016402083b1007e4e32016c049085203342c0801d038202e401682e3005200cc0d0821703aa0a9487c8691093e033a019cb19018a006404984db21f2212c38886910d26200400180cf027e1fd408c83b1200a10b43fb402d809210a40668581003a0704016813f0d260634214873500020a6c08c803321ea195a016c049085200740e080b90952062c0be918f00ba00b407880d902060404013800112c500b628a8251000240640658023005901761d280f103fe03f408082f3034d014621787ed0fea4b4474683a907a21062027c01b1c5101360ba8145031d012606b842903ed010e030801114cd00ce01484a9031500a6019802901aa010c0798371018e065a019c0290066065c024820f02da010c0798657101a1f040148e1701a900ce02180f306e20352014c01d038a00cc05791d3032e01ac02182a9009a06b47b48411030605bc30393cb005205b2026d1d3032e010c1b580f2809300740ea81c480670134008804f032e010c079804907b225f4868836b035a070c86f88bb27223d3c0198a8f074a038c1ff401989ee004400c404f89ee0044024801986163f6c00c40438006065c72b8042809b00740e240438092013402180d506ca06b41b781c51b320044078825105c1013606a836f01ca0712021c0d506de071407281ff01aa0d940d68edb097e05941578048807f13e49cb40398d2247fa01bd2e10ff100a6349889e803f20143f88f4d0752106c20c80e90e4205da00cc3d91e42231427b90cf037a4e5c842401580022f92007c02905b90006007800104f6010c1e58005034612a400c801f07fe006c0488015005b31b404a8328802b000413d8005095200641e6800f00860f2c00f83ff0122039405080d3002a491c25681a3004e05fc73b84590952129404a8139263e50743bf80b906e202a200fc019000209ec00281a5010e067404784a9095a12940d183cd004e003c15d8043079602d400a802d00ca024401b84050036039468c8cbf01420cdc7d782bd00a213b400f4037a0ee05fc01c8e7721460a547ca402d812231b401693028033000413d8005033a023c1e68027078e05cc01b81b2801f00740308011079a299a000c011079a000400e8a6700c1001e00881da80030f2c1e682bb021a017400d8077209e00640008627195500061e683cb078e013c04482bb021a0174069801b00ee413c00c8cbf0002003c66883ef09c2001c663400f8576413c00d800f07321f2441088f4801f117c2288c5104663332000c3cb0576043402e801b00ee413c00c804d007e313415d807700ba413c1e3801b19460f2c086805d00360064848881700ba034c027808904660aec03b83cb021a006c8278019009a00042b287d3075a0a7c203808107de003c6624081809e0174069808904660aec03b904f00360f2c0078c0480ef01dc088405d821a0b84124804f811a0f1c8a68005002a048425480a3034a067425281a301ae010c1e583cd1a3205341bd86271a4a34ec14e8a2f0c9a04e4064931f1a7e3c8427c8776809b03d4412403784264ecc18382b0806b0574684402d898241dc60a852722310086016801b004100b61e483eb009e0fdc01883cb0042155c1e080db006a0b6a010c3c90796017200ec0111ece00740088d1900da029200ec081009a007468d8c5b014e34346ef87cb10520aec19380111ea6346410f8de10dd6071c689813b0cb244cc68a84ef0962273c95a401d803a00dc15d8559063a004468c8f511ea60134643821f038e00841e583a30135008662d8d05024a343401688eb0042116200ec01101660aec7a88f53009a321c10f80ab01320072059c0a7002234640c68c5b1a36343429f8ed51a0a025419940ad879a008a010c4770166193452384a3210a130c06480210c62095a052c5cd1ea1025e2038a52806f0204008803700060aec15c8f52806f020405280370022346400182bb036e02b404b831d0059025e00182bb05560a3c01b8011012e08bc1fd4097815a000c15d80a5036e0aac01b80111a3202f419b800d210a0bf424182cb012d02f605686830cf602f400882bb000602940db80ff006e108405f81d1053229ba05fc00d015b004401b8708814f0f2401840a5802200dca3c409799520b146268ca117b232ac651845f075e0e8201bc003057613f427b8081055606dc1fa83ef014a012486880970182097c1f191d3006e0c6408740a581020aec00184fd0022025c12f80a723a602949b183092409029600182190122056c0504097810213f400880971a32005c3138003014a0aec67b823f0156003417c8178812f02041fa82bb000613f40db82ab09ee00446478cf718da04cc006805c810300447a8405d81be020425280bf01a2017401883eb074e0e941e08c0b0312) (ReplayFast.packedGroup 5 0x7400283c9000208f4007831f2032000c7c9801105c203ac0344023802e0212009c001047a0a64006800f847a009a001c001047a000c91190190a9a003c0374005803a36b2001c003000a395c03840038006004c011816a80270094011801301ae0014015819506d606c420881bf0401004e00e820a800b00940018013042a035c97587bf101210a406b801d02d6082ca51802b0329000e00180d7008a474c06b8013000a10a40ea891d0329009601280d6804f005c1964025885200a2011c42901ad007e2a7804e801f008c008801f001d008e056801d07920034253811b016d007e00e801f00fe022a00fceb9094e02b409683271d720f241e284a3121e11241228c6d061a11540484017804602b400f802300da005c00884048047000401380ad0532406400380d6803f0c84018401788f202b400e80111a32007c000806d0636009401380070a6e005c019839700460f3c3e387c900e61d3441085db0bb214342c185850cc609ec19080dd17ea4cbc04b4033986200040088d19003a00cc5f383c107ce2fa41c98bea8067004468c8537003a00bc3d7802d9a1a0f9c6884027815a345a011d1f310162f0a00fc001002202b40839019000e32ac02383f501cd0016002801d00c200440458a67004601fc00683c9013e35b44c74019803a010a009c019018e01ec013893f003e191428388010fea0064077802d0852031404992cd0946004c25381a0805b009c077807b127e007c322850710021fd400c803b00a64b3425184a700e9009e00f8019003a02e4013842900c200ec02980b1042e09343648017100a20043f887f50946010403a81f30cca3ad425c83a900b201541e892ad0831009e203807b00be070406280930592085c364818b004e06ac256860705c6141c40087a10fea128c06780131d6a12e4780875103ea0baa013c0930d92325c806933707a20ea4067801312da12e40f88036803f006400e8033006a007c01f81c1023213e407280271875007e00f8049018a01e40168a5c806b00e401a803f8032007c0248079085212b4025403586d606ec00c84a701720f640414033803e0064008801d017600bc68c8035038e00cc02f84a70172108c0ed809d07b2375c1e48d32807300ec21480c4806b004405d8033023213e446180b88067042c00f402d895a006200fc02d003e038400c802d006a004400e80330852018201ac429007500ce21284a70002039427c840117de0f642738b86805b007c00c801d0382031408c81b901ca13e401a800517de009e25384e70315007e01380c5128a02e4402877500be084400c801107b2047425180670342033c00f804d027e)) (q (ReplayFast.packedGroup 3 0x2f942a28cdd1a1e2f8c2f58ddf0ad21f143a584270759001e00c8005800a003400b8007000a006c08682bb0792316c68c8d0d1862046c00540078046001600b8003003630c468b8001002a0aec62d81cd000a343472580c2800b316c001801b18620aec0868d19002a07340178d17000a34543778826800b0e5c68c8d170a6e00b4533880e8007327c00880170006000411e8329001a406400380e70002004c11e80030652003480c80d71a320074489878d0eb61d8c01e8004800f004c001823d1a320004194800d20320074489878d0ec61d6c06b8021177e001600e8007022e30f4085800900f9000e00280210026) (q (ReplayFast.packedGroup 1 0x2400e800d0002002c0028003003e027a002c00500fd002e002808a8013001c002801718b600341e4801d00c209ec0018d1b1a1a046c0008289078a) (ReplayFast.packedGroup 0 0x70792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33933 : (runProg 6 (evenMask 217) (s33933,get4 s33933 0) p33933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h48 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6353 u24 24) u28 28) u88 88) u92 92)
  have u95 := (R (R (R (R Z6354 u24 24) u28 28) u88 88) u92 92)
  have u47 := (R (R (R (R Z6355 u24 24) u28 28) u88 88) u92 92)
  have u111 := (R (R (R (R Z6356 u24 24) u28 28) u88 88) u92 92)
  have u30 := (R (R (R (R (R Z7501 u24 24) u28 28) u88 88) u92 92) u94 94)
  have u40 := (R (R (R (R (R Z7505 u24 24) u28 28) u88 88) u92 92) u104 104)
  have good : Claims4 f s33933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4806,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6842,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2801⟩,⟨⟨(R Z167 u36 36),Z4032,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z980,Z5081,Z980,Z980⟩,⟨Z2187,Z7144,Z2187,Z2187⟩,Z3008⟩,⟨⟨(R u79 Z344 79),Z4254,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z5297,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2393,Z7484,Z2393,Z2393⟩,Z3224⟩,⟨⟨(R u79 Z550 79),Z4649,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),Z5705,(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨Z2665,Z7783,Z2665,Z2665⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4882,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2029 u111 111),Z6916,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z2855⟩,⟨⟨(R u1 Z201 1),Z4096,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1051,Z5143,Z1051,Z1051⟩,⟨(R u108 Z2271 108),(R (R Z7205 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3057 127)⟩,⟨⟨Z406,Z4326,Z406,Z406⟩,⟨(R u90 Z1334 90),Z5361,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2531 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u108 Z604 108),Z4724,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1737 u38 38),Z5752,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u100 Z2689 100),Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z886 u26 26),Z4934,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2125,(R (R Z6958 u24 24) u88 88),Z2125,Z2125⟩,(R u49 Z2926 49)⟩,⟨⟨(R Z270 u38 38),Z4142,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1083,Z5193,Z1083,Z1083⟩,⟨Z2326,Z7256,Z2326,Z2326⟩,(R u108 Z3111 108)⟩,⟨⟨Z460,Z4460,Z460,Z460⟩,⟨(R (R Z1388 u92 92) u95 95),Z5405,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7562 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6714,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2738 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3926,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z950,Z5039,Z950,Z950⟩,⟨Z2155,(R (R Z7091 u24 24) u88 88),Z2155,Z2155⟩,Z2976⟩,⟨⟨(R u102 Z291 102),Z4190,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5250,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2354,(R (R Z7311 u24 24) u88 88),Z2354,Z2354⟩,(R u127 Z3166 127)⟩,⟨⟨(R u90 Z499 90),Z4528,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u30 Z1502 30),Z5493,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u49 Z2595 49),(R (R Z7685 u28 28) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3375⟩,⟨⟨Z712,Z4777,Z712,Z712⟩,⟨(R u102 Z1906 102),(R (R Z6779 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2781,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,Z4842,Z758,Z758⟩,⟨(R u40 Z1978 40),Z6859,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z2821 63)⟩,⟨⟨(R u100 Z177 100),Z4044,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1000,Z5086,Z1000,Z1000⟩,⟨(R (R Z2210 u44 44) u47 47),Z7162,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3012⟩,⟨⟨(R u40 Z360 40),Z4272,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1265 90),Z5310,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2509 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u79 Z557 79),Z4656,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5729,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u36 36),Z7804,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4888,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6936,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R Z2881 u24 24)⟩,⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1058,Z5165,Z1058,Z1058⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z7211 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3068⟩,⟨⟨(R u1 Z426 1),Z4348,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5367,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2535 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,Z4733,Z618,Z618⟩,⟨Z1765,Z5822,Z1765,Z1765⟩,(R u100 Z2693 100),Z3561⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z901 90),Z4944,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2133,Z7010,Z2133,Z2133⟩,(R u113 Z2940 113)⟩,⟨⟨Z275,Z4158,Z275,Z275⟩,⟨(R u30 Z1093 30),Z5200,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2330,Z7271,Z2330,Z2330⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z482 u26 26),Z4470,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1393 u95 95),Z5415,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2551 49),(R (R Z7568 u28 28) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3317⟩,⟨⟨(R u30 Z677 30),Z4757,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6731,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u113 Z2745 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,Z5057,Z960,Z960⟩,⟨(R u108 Z2163 108),Z7101,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R Z2990 u26 26)⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨(R (R Z1151 u24 24) u31 31),Z5257,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u48 Z2361 48),(R (R Z7319 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3194⟩,⟨⟨(R u90 Z504 90),Z4544,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u30 Z1509 30),Z5605,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2610 49),Z7739,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3397⟩,⟨⟨(R Z720 u94 94),Z4783,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u102 Z1956 102),(R (R Z6797 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2788,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4852,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,Z6880,Z1989,Z1989⟩,(R u127 Z2837 127)⟩,⟨⟨(R u100 Z183 100),Z4058,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5127,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u108 Z2217 108),(R (R Z7188 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3024 63)⟩,⟨⟨Z380,Z4296,Z380,Z380⟩,⟨Z1273,Z5324,Z1273,Z1273⟩,⟨(R u49 Z2518 49),(R (R (R (R Z7504 u24 24) u28 28) u88 88) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4676,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5735,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,Z7849,Z2680,Z2680⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4905,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,(R (R (R (R Z6947 u24 24) u28 28) u88 88) u92 92),Z2089,Z2089⟩,(R Z2907 u88 88)⟩,⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1070,Z5173,Z1070,Z1070⟩,⟨Z2295,(R (R Z7215 u28 28) u92 92),Z2295,Z2295⟩,(R (R Z3095 u28 28) u44 44)⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5390,Z1356,Z1356⟩,⟨(R u113 Z2539 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z634 15),Z4739,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1796 100),Z5842,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u49 Z2707 49),Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),Z4959,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2141,Z7050,Z2141,Z2141⟩,(R u113 Z2952 113)⟩,⟨⟨(R u102 Z282 102),Z4168,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1108,Z5205,Z1108,Z1108⟩,⟨(R Z2343 u111 111),Z7287,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3151 127)⟩,⟨⟨Z486,Z4492,Z486,Z486⟩,⟨Z1491,Z5447,Z1491,Z1491⟩,⟨(R u113 Z2572 113),(R (R Z7646 u28 28) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3326⟩,⟨⟨(R u30 Z690 30),Z4765,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1871,Z6739,Z1871,Z1871⟩,Z2766,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z964,Z5068,Z964,Z964⟩,⟨Z2168,(R (R Z7114 u28 28) u92 92),Z2168,Z2168⟩,Z2997⟩,⟨⟨(R u15 Z320 15),Z4228,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z5266,Z1168,Z1168⟩,⟨(R u102 Z2379 102),(R (R Z7403 u24 24) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3198⟩,⟨⟨(R u15 Z513 15),Z4623,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u30 Z1516 30),Z5656,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2624 113),Z7747,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3420⟩,⟨⟨(R u15 Z727 15),Z4791,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1960 102),(R (R Z6803 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2792,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4857,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6903 u24 24) u88 88),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u127 Z2847 127)⟩,⟨⟨(R u100 Z187 100),Z4076,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1022 u88 88) u92 92),Z5136,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u108 Z2224 108),Z7200,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4310,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1287,Z5352,Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R (R (R (R Z7510 u24 24) u28 28) u88 88) u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z593,Z4700,Z593,Z593⟩,⟨(R (R Z1733 u36 36) u38 38),Z5744,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2684,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4916,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2115,(R (R Z6953 u24 24) u88 88),Z2115,Z2115⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨Z244,Z4130,Z244,Z244⟩,⟨Z1075,Z5184,Z1075,Z1075⟩,⟨(R Z2316 u47 47),Z7251,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z450 65),Z4440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5398,Z1381,Z1381⟩,⟨(R u49 Z2543 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z648 79),Z4746,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1800 100),Z5850,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2727 113),Z3614⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z940,Z5005,Z940,Z940⟩,⟨Z2145,Z7081,Z2145,Z2145⟩,(R u113 Z2958 113)⟩,⟨⟨Z287,Z4180,Z287,Z287⟩,⟨(R (R Z1123 u88 88) u94 94),Z5220,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2348,Z7291,Z2348,Z2348⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z495 90),Z4510,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5488,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2576 113),(R (R Z7663 u28 28) u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3353⟩,⟨⟨Z704,Z4771,Z704,Z704⟩,⟨(R u102 Z1899 102),(R (R Z6750 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2776 u38 38),Z3651⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,⟨Z969,Z5075,Z969,Z969⟩,⟨(R u108 Z2175 108),Z7131,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3003⟩,⟨⟨(R u79 Z335 79),Z4244,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5290,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u102 Z2383 102),(R (R Z7410 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3214⟩,⟨⟨(R u79 Z539 79),Z4638,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5687,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2635 113),Z7766,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3452⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4796,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u102 Z1970 102),(R (R Z6821 u28 28) u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u102 Z2796 102),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4826,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1975 102),Z6844,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2806⟩,⟨⟨(R u100 Z174 100),Z4038,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z986,Z5082,Z986,Z986⟩,⟨Z2189,Z7146,Z2189,Z2189⟩,(R u90 Z3009 90)⟩,⟨⟨(R u79 Z346 79),Z4262,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z5300,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2394 102),Z7485,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z551 79),Z4651,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),Z5706,(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R Z2668 u36 36),Z7786,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4884,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z6918 u24 24) u88 88),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,Z2859⟩,⟨⟨(R u1 Z207 1),Z4098,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1052,Z5145,Z1052,Z1052⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7206 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z411 1),Z4328,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5362,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u108 Z606 108),Z4728,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5818,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u100 Z2690 100),Z3542⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,Z4935,Z887,Z887⟩,⟨Z2128,(R (R Z6972 u28 28) u92 92),Z2128,Z2128⟩,(R u49 Z2929 49)⟩,⟨⟨(R Z271 u38 38),Z4144,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u30 Z1084 30),Z5195,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2327,Z7262,Z2327,Z2327⟩,(R u108 Z3114 108)⟩,⟨⟨Z470,Z4464,Z470,Z470⟩,⟨(R (R Z1389 u92 92) u95 95),Z5407,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2548 49),(R (R Z7563 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z660 79),Z4752,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1847 100),(R (R Z6717 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u113 Z2739 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3970,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z951,Z5041,Z951,Z951⟩,⟨Z2156,(R (R Z7092 u24 24) u88 88),Z2156,Z2156⟩,Z2977⟩,⟨⟨(R u102 Z292 102),Z4192,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨Z2355,(R (R Z7316 u24 24) u88 88),Z2355,Z2355⟩,Z3175⟩,⟨⟨(R u90 Z501 90),Z4532,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u30 Z1503 30),Z5595,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2596 49),(R (R Z7686 u28 28) u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3378⟩,⟨⟨Z715,Z4779,Z715,Z715⟩,⟨Z1913,Z6783,Z1913,Z1913⟩,(R u102 Z2782 102),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4847,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1980 40),Z6870,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u63 Z2823 63)⟩,⟨⟨(R u100 Z180 100),Z4048,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1006,Z5087,Z1006,Z1006⟩,⟨(R (R Z2211 u44 44) u47 47),Z7169,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3018⟩,⟨⟨(R u40 Z366 40),Z4284,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1267 90),Z5311,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2510 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R Z3229 u94 94)⟩,⟨⟨Z562,Z4664,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u36 36),Z7807,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z810 u112 112),Z4897,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6940,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,Z2886⟩,⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z5169,Z1063,Z1063⟩,⟨(R u108 Z2284 108),(R (R Z7212 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3071⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5370,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z621 15),Z4735,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u36 36),Z5835,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2695,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z904 90),Z4945,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2134,Z7026,Z2134,Z2134⟩,(R u113 Z2943 113)⟩,⟨⟨Z276,Z4160,Z276,Z276⟩,⟨(R u30 Z1094 30),Z5201,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2338,Z7279,Z2338,Z2338⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z483 u26 26),Z4472,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z7596,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3318⟩,⟨⟨Z678,Z4760,Z678,Z678⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6734 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2750,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,Z5061,Z961,Z961⟩,⟨(R u108 Z2164 108),Z7106,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z2991 u26 26)⟩,⟨⟨(R u15 Z305 15),Z4210,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5261,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u48 Z2364 48),(R (R Z7333 u28 28) u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u30 Z3195 30)⟩,⟨⟨(R u90 Z505 90),Z4548,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u30 Z1510 30),Z5635,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2621 113),Z7740,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩,⟨⟨(R Z721 u94 94),Z4786,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u102 Z1957 102),(R (R Z6798 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u102 Z2789 102),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,Z6884,Z1990,Z1990⟩,(R u127 Z2840 127)⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,⟨(R Z1019 u88 88),Z5130,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u108 Z2218 108),Z7192,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3025 63)⟩,⟨⟨Z390,Z4302,Z390,Z390⟩,⟨Z1274,Z5341,Z1274,Z1274⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7506 u24 24) u28 28) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4684,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2681 100),Z7852,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4909,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,(R (R Z6949 u24 24) u88 88),Z2107,Z2107⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1071,Z5175,Z1071,Z1071⟩,⟨Z2300,(R (R Z7228 u28 28) u92 92),Z2300,Z2300⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨(R u65 Z446 65),Z4424,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5394,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z645 79),Z4740,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1797 100),Z5844,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u49 Z2712 49),Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z913,Z4991,Z913,Z913⟩,⟨Z2142,(R (R Z7054 u24 24) u88 88),Z2142,Z2142⟩,(R u113 Z2953 113)⟩,⟨⟨(R u102 Z283 102),Z4170,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1109,Z5206,Z1109,Z1109⟩,⟨(R Z2344 u111 111),Z7288,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u90 Z488 90),Z4496,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1492,Z5457,Z1492,Z1492⟩,⟨(R u113 Z2573 113),(R (R Z7648 u28 28) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3327⟩,⟨⟨(R u30 Z691 30),Z4766,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1893 u38 38),Z6740,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2768,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z965,Z5070,Z965,Z965⟩,⟨Z2169,(R (R Z7117 u28 28) u92 92),Z2169,Z2169⟩,(R u90 Z2998 90)⟩,⟨⟨(R u79 Z328 79),Z4232,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,Z5267,Z1171,Z1171⟩,⟨Z2380,(R (R Z7407 u24 24) u88 88),Z2380,Z2380⟩,Z3208⟩,⟨⟨(R u15 Z518 15),Z4624,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u30 Z1520 30),Z5660,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2632 113),Z7755,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3432⟩,⟨⟨(R u15 Z731 15),Z4792,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1967 102),(R (R Z6804 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u102 Z2793 102),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4858,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z6905 u28 28) u92 92),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u127 Z2849 127)⟩,⟨⟨Z188,Z4078,Z188,Z188⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨Z2235,Z7201,Z2235,Z2235⟩,(R u127 Z3050 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4312,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5355,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7511 u24 24) u28 28) u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u108 Z595 108),Z4704,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5746,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u100 Z2685 100),Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4918,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2119,(R (R Z6955 u24 24) u88 88),Z2119,Z2119⟩,Z2912⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1076,Z5186,Z1076,Z1076⟩,⟨(R Z2317 u47 47),Z7253,(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z452 65),Z4444,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5400,Z1382,Z1382⟩,⟨(R u49 Z2544 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),Z4748,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1801 100),Z5851,(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2731 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z5009,Z941,Z941⟩,⟨Z2146,(R (R (R (R Z7083 u24 24) u28 28) u88 88) u92 92),Z2146,Z2146⟩,Z2961⟩,⟨⟨(R u102 Z288 102),Z4184,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5244,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u48 Z2349 48),(R (R Z7293 u24 24) u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3163 127)⟩,⟨⟨Z496,Z4512,Z496,Z496⟩,⟨(R (R Z1496 u94 94) u95 95),Z5489,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2577 113),(R (R Z7677 u28 28) u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3357⟩,⟨⟨Z706,Z4772,Z706,Z706⟩,⟨(R u102 Z1900 102),(R (R Z6752 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2777 u38 38),Z3661⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4020,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z970,Z5076,Z970,Z970⟩,⟨(R u108 Z2176 108),Z7133,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u90 Z3004 90)⟩,⟨⟨(R u79 Z340 79),Z4246,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5291,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2384,Z7452,Z2384,Z2384⟩,Z3215⟩,⟨⟨(R u79 Z543 79),Z4640,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95),Z5688,(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95),(R (R (R (R Z1653 u88 88) u92 92) u94 94) u95 95)⟩,⟨(R u113 Z2636 113),Z7767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3460⟩,⟨⟨(R u79 Z742 79),Z4797,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6823 u28 28) u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,Z2797,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),Z4827,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6847,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u63 Z2814 63)⟩,⟨⟨Z175,Z4040,Z175,Z175⟩,⟨(R (R Z992 u24 24) u28 28),Z5083,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2203,Z7151,Z2203,Z2203⟩,(R u90 Z3010 90)⟩,⟨⟨Z349,Z4266,Z349,Z349⟩,⟨(R u90 Z1262 90),Z5301,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2397 u112 112),(R (R (R (R Z7489 u24 24) u28 28) u88 88) u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z555 79),Z4652,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z5707,Z1659,Z1659⟩,⟨(R Z2670 u36 36),Z7792,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z4886,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z6920 u28 28) u92 92),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,(R u40 Z2865 40)⟩,⟨⟨(R u1 Z213 1),Z4100,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1053,Z5146,Z1053,Z1053⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7207 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z414 1),Z4340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5365,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u108 Z609 108),Z4730,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5820,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,Z2691,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u26 26),Z4940,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2130,(R (R Z6978 u28 28) u92 92),Z2130,Z2130⟩,(R u49 Z2930 49)⟩,⟨⟨(R Z272 u38 38),Z4146,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u30 Z1085 30),Z5196,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2328,Z7266,Z2328,Z2328⟩,(R Z3119 u92 92)⟩,⟨⟨Z472,Z4466,Z472,Z472⟩,⟨(R (R Z1390 u92 92) u95 95),Z5409,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z669,Z4755,Z669,Z669⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6719 u28 28) u92 92),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u113 Z2743 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z952,Z5050,Z952,Z952⟩,⟨(R Z2157 u44 44),(R (R Z7093 u24 24) u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2979⟩,⟨⟨(R u102 Z293 102),Z4196,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1141,Z5255,Z1141,Z1141⟩,⟨Z2358,(R (R Z7317 u24 24) u88 88),Z2358,Z2358⟩,Z3177⟩,⟨⟨(R u90 Z502 90),Z4536,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u30 Z1504 30),Z5600,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2597 49),Z7735,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3380⟩,⟨⟨(R Z718 u94 94),Z4781,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1923,(R (R (R (R Z6794 u24 24) u28 28) u88 88) u92 92),Z1923,Z1923⟩,Z2783,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1983 40),Z6873,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u63 Z2826 63)⟩,⟨⟨Z181,Z4052,Z181,Z181⟩,⟨Z1012,Z5095,Z1012,Z1012⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7174 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u40 Z371 40),Z4288,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1268 90),Z5312,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2514 49),(R (R (R (R Z7502 u24 24) u28 28) u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3232 63)⟩,⟨⟨Z565,Z4668,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z7814,Z2678,Z2678⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,Z6944,Z2083,Z2083⟩,Z2896⟩,⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,Z5171,Z1064,Z1064⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7213 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5371,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),Z4736,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1788 u36 36),Z5836,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2700,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z905 90),Z4949,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2135,(R (R Z7039 u24 24) u88 88),Z2135,Z2135⟩,(R u113 Z2946 113)⟩,⟨⟨(R u102 Z277 102),Z4162,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨Z2339,Z7280,Z2339,Z2339⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z484 u26 26),Z4484,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u30 Z1452 30),Z5417,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2569 113),Z7622,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩,⟨⟨(R u30 Z688 30),Z4761,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6736 u28 28) u92 92),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2753,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z962,Z5062,Z962,Z962⟩,⟨(R u108 Z2165 108),(R (R Z7108 u28 28) u92 92),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2992⟩,⟨⟨(R u15 Z308 15),Z4212,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5263,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2367,(R (R (R (R Z7399 u24 24) u28 28) u88 88) u92 92),Z2367,Z2367⟩,(R u30 Z3196 30)⟩,⟨⟨Z507,Z4550,Z507,Z507⟩,⟨(R u30 Z1514 30),Z5640,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2622 113),Z7742,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3417⟩,⟨⟨(R Z722 u94 94),Z4787,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u102 Z1958 102),(R (R Z6800 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2790,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4854,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R (R Z6887 u24 24) u88 88),Z2015,Z2015⟩,(R u127 Z2841 127)⟩,⟨⟨(R u100 Z185 100),Z4064,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1020 u92 92),Z5131,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u108 Z2219 108),Z7196,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z400 u88 88),Z4306,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,Z5345,Z1277,Z1277⟩,⟨(R u113 Z2525 113),(R (R (R (R Z7508 u24 24) u28 28) u88 88) u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4688,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5737,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2682,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4910,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2108,(R (R Z6950 u24 24) u88 88),Z2108,Z2108⟩,(R (R Z2909 u88 88) u104 104)⟩,⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1072,Z5176,Z1072,Z1072⟩,⟨Z2301,(R (R Z7232 u28 28) u92 92),Z2301,Z2301⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5396,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2541,(R (R Z7544 u24 24) u88 88),Z2541,Z2541⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z646 79),Z4743,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1798 100),Z5845,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u49 Z2717 49),Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z4999,Z917,Z917⟩,⟨Z2143,(R (R Z7068 u24 24) u88 88),Z2143,Z2143⟩,(R u113 Z2955 113)⟩,⟨⟨Z285,Z4172,Z285,Z285⟩,⟨Z1112,Z5207,Z1112,Z1112⟩,⟨(R Z2345 u111 111),Z7289,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u90 Z491 90),Z4504,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1493,Z5461,Z1493,Z1493⟩,⟨(R u113 Z2574 113),(R (R Z7651 u28 28) u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3351⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨(R Z1894 u38 38),Z6742,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2774 u38 38),Z3647⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,⟨Z966,Z5071,Z966,Z966⟩,⟨Z2172,Z7128,Z2172,Z2172⟩,(R u90 Z3001 90)⟩,⟨⟨(R u79 Z331 79),Z4236,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5285,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2381,(R (R Z7408 u24 24) u88 88),Z2381,Z2381⟩,Z3209⟩,⟨⟨(R u15 Z519 15),Z4628,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z5661,(R u30 (R Z1525 u26 26) 30),(R u30 (R Z1525 u26 26) 30)⟩,⟨(R u113 Z2633 113),Z7758,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3434⟩,⟨⟨(R u15 Z732 15),Z4793,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1968 102),(R (R Z6805 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2794,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4876,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6907,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u127 Z2850 127)⟩,⟨⟨Z194,Z4080,Z194,Z194⟩,⟨Z1025,Z5140,Z1025,Z1025⟩,⟨(R Z2241 u111 111),(R (R Z7202 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3051 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4320,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5356,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2529 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u108 Z600 108),Z4708,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5750,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u100 Z2687 100),Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4920,Z864,Z864⟩,⟨Z2121,(R (R Z6956 u24 24) u88 88),Z2121,Z2121⟩,(R u49 Z2920 49)⟩,⟨⟨Z261,Z4138,Z261,Z261⟩,⟨(R u30 Z1081 30),Z5191,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2318 u47 47),Z7254,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3108⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1383,Z5401,Z1383,Z1383⟩,⟨(R u49 Z2545 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,(R u113 Z2732 113),Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,Z5011,Z948,Z948⟩,⟨Z2153,(R (R Z7085 u24 24) u88 88),Z2153,Z2153⟩,Z2965⟩,⟨⟨(R u102 Z289 102),Z4186,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5245,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u48 Z2351 48),(R (R (R (R Z7308 u24 24) u28 28) u88 88) u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u90 Z497 90),Z4522,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5491,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2593,(R (R Z7683 u28 28) u92 92),Z2593,Z2593⟩,Z3359⟩,⟨⟨Z708,Z4773,Z708,Z708⟩,⟨(R u102 Z1901 102),Z6754,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z2778 u38 38),Z3663⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4024,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,Z5077,Z973,Z973⟩,⟨(R u108 Z2177 108),Z7136,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u90 Z3006 90)⟩,⟨⟨(R u79 Z341 79),Z4250,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1181 u95 95),Z5295,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u102 Z2391 102),Z7475,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3217⟩,⟨⟨(R u79 Z544 79),Z4644,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),Z5690,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95)⟩,⟨Z2645,Z7768,Z2645,Z2645⟩,Z3462⟩,⟨⟨(R u79 Z743 79),Z4798,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6825 u28 28) u92 92),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u102 Z2798 102),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4838,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1977,Z6857,Z1977,Z1977⟩,(R u63 Z2815 63)⟩,⟨⟨(R u100 Z176 100),Z4042,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z999,Z5085,Z999,Z999⟩,⟨Z2204,Z7159,Z2204,Z2204⟩,(R u90 Z3011 90)⟩,⟨⟨Z353,Z4270,Z353,Z353⟩,⟨(R u90 Z1264 90),Z5304,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z7497 u24 24) u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z556 79),Z4654,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5725,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u36 36),Z7793,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z790 79),Z4887,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z2040 40),(R (R Z6932 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u40 Z2871 40)⟩,⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1057,Z5147,Z1057,Z1057⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z7209 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z415 1),Z4344,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5366,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3264⟩,⟨⟨(R Z612 u92 92),Z4732,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5821,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u100 Z2692 100),Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z889 u26 26),Z4941,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2131,(R (R Z6979 u28 28) u92 92),Z2131,Z2131⟩,(R u49 Z2932 49)⟩,⟨⟨(R Z273 u38 38),Z4148,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨Z2329,Z7269,Z2329,Z2329⟩,Z3124⟩,⟨⟨Z477,Z4468,Z477,Z477⟩,⟨(R (R Z1392 u92 92) u95 95),Z5411,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2550 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6721,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u113 Z2744 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,Z5055,Z953,Z953⟩,⟨(R Z2159 u44 44),(R (R Z7094 u24 24) u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z2989 u26 26)⟩,⟨⟨Z294,Z4204,Z294,Z294⟩,⟨Z1148,Z5256,Z1148,Z1148⟩,⟨(R u48 Z2360 48),(R (R Z7318 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u30 Z3186 30)⟩,⟨⟨Z503,Z4542,Z503,Z503⟩,⟨(R u30 Z1508 30),Z5601,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2598 49),Z7737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨Z719,Z4782,Z719,Z719⟩,⟨(R u102 Z1955 102),(R (R Z6796 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u102 Z2787 102),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4851,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1984 40),Z6879,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u127 Z2834 127)⟩,⟨⟨(R u100 Z182 100),Z4056,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5120,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z2214 u44 44) u47 47),Z7179,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 Z3023 63)⟩,⟨⟨(R Z374 u24 24),Z4292,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1271 90),Z5320,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2515 49),(R (R (R (R Z7503 u24 24) u28 28) u88 88) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z587 u44 44),Z4672,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),Z7839,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z6945,Z2084,Z2084⟩,(R Z2906 u104 104)⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1069,Z5172,Z1069,Z1069⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z7214 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u65 Z440 65),Z4366,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5372,Z1341,Z1341⟩,⟨(R u113 Z2538 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z632 15),Z4738,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1789 u36 36),Z5840,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2706 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),Z4951,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2136,Z7043,Z2136,Z2136⟩,(R u113 Z2947 113)⟩,⟨⟨Z281,Z4164,Z281,Z281⟩,⟨(R u30 Z1096 30),Z5203,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2342 u111 111),Z7282,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z485 u26 26),Z4488,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,Z5436,Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z7629,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3324⟩,⟨⟨Z689,Z4763,Z689,Z689⟩,⟨(R (R u100 Z1867 100) u104 104),Z6738,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2757,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z963,Z5066,Z963,Z963⟩,⟨(R u108 Z2166 108),(R (R Z7112 u28 28) u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u90 Z2995 90)⟩,⟨⟨(R u15 Z309 15),Z4224,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨(R Z2373 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u30 Z3197 30)⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u30 Z1515 30),Z5655,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2623 113),Z7744,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3418⟩,⟨⟨(R Z723 u94 94),Z4788,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1959 102),(R (R Z6802 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u102 Z2791 102),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4856,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2016,Z6902,Z2016,Z2016⟩,(R u127 Z2846 127)⟩,⟨⟨(R u100 Z186 100),Z4072,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5135,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u108 Z2223 108),Z7198,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z401 u104 104),Z4308,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1280,Z5349,Z1280,Z1280⟩,⟨(R u113 Z2526 113),(R (R (R (R Z7509 u24 24) u28 28) u88 88) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4692,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,(R u100 Z2683 100),Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4914,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,(R (R Z6951 u24 24) u88 88),Z2110,Z2110⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨(R u65 Z239 65),Z4128,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1074,Z5177,Z1074,Z1074⟩,⟨Z2312,(R (R Z7234 u28 28) u92 92),Z2312,Z2312⟩,Z3099⟩,⟨⟨(R u65 Z449 65),Z4428,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5397,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u49 Z2542 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z647 79),Z4744,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1799 100),Z5846,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2719 49),Z3613⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨Z922,Z5001,Z922,Z922⟩,⟨Z2144,Z7078,Z2144,Z2144⟩,(R u113 Z2956 113)⟩,⟨⟨(R u102 Z286 102),Z4178,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨(R Z2347 u111 111),Z7290,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3154 127)⟩,⟨⟨Z492,Z4508,Z492,Z492⟩,⟨(R (R Z1494 u94 94) u95 95),Z5481,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2575 113),(R (R Z7656 u28 28) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3352⟩,⟨⟨Z702,Z4768,Z702,Z702⟩,⟨(R Z1896 u38 38),Z6744,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2775,Z3649⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨(R u108 Z2174 108),Z7129,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3002⟩,⟨⟨(R u79 Z334 79),Z4242,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5289,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u102 Z2382 102),(R (R Z7409 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3211⟩,⟨⟨(R u15 Z531 15),Z4632,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z7765,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨(R u15 Z735 15),Z4794,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1969 102),(R (R Z6820 u28 28) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u102 Z2795 102),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4881,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6911,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u127 Z2852 127)⟩,⟨⟨(R u1 Z200 1),Z4092,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1048,Z5141,Z1048,Z1048⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R (R Z7203 u24 24) u28 28) u88 88) u92 92),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4322,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5360,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2530 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z602,Z4722,Z602,Z602⟩,⟨(R Z1736 u36 36),Z5751,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2688,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u26 26),Z4921,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2122,(R (R Z6957 u24 24) u88 88),Z2122,Z2122⟩,(R u49 Z2921 49)⟩,⟨⟨(R Z269 u38 38),Z4140,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1082,Z5192,Z1082,Z1082⟩,⟨(R Z2319 u47 47),Z7255,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u108 Z3109 108)⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨Z1387,Z5402,Z1387,Z1387⟩,⟨(R u49 Z2546 49),(R (R Z7561 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z6713,Z1817,Z1817⟩,(R u113 Z2733 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,Z5033,Z949,Z949⟩,⟨Z2154,(R (R Z7089 u24 24) u88 88),Z2154,Z2154⟩,Z2966⟩,⟨⟨Z290,Z4188,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5247,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 Z2352 48),(R (R Z7310 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3165 127)⟩,⟨⟨Z498,Z4524,Z498,Z498⟩,⟨(R Z1499 u95 95),Z5492,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2594,(R (R Z7684 u28 28) u92 92),Z2594,Z2594⟩,Z3372⟩,⟨⟨Z710,Z4776,Z710,Z710⟩,⟨(R u102 Z1905 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z2779 u38 38),Z3668⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4028,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z974,Z5080,Z974,Z974⟩,⟨(R u108 Z2178 108),Z7139,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u90 Z3007 90)⟩,⟨⟨(R u79 Z343 79),Z4252,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨(R u102 Z2392 102),Z7478,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3220⟩,⟨⟨(R u79 Z545 79),Z4648,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u95 95),Z5692,(R (R (R Z1655 u92 92) u94 94) u95 95),(R (R (R Z1655 u92 92) u94 94) u95 95)⟩,⟨Z2647,Z7770,Z2647,Z2647⟩,Z3463⟩,⟨⟨(R u79 Z744 79),Z4802,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z6826 u28 28) u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u102 Z2799 102),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33933 ok33933)
