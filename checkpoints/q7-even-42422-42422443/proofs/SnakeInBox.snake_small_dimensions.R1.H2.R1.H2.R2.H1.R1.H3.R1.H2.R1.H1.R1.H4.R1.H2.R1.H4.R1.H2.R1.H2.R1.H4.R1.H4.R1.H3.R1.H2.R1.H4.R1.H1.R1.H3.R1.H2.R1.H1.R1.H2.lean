import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 1062930883168501780) (lf 57349)) (node (lf 778255) (lf 927851487487967304) (lf 778255) (lf 778255)) (node (lf 51132458688581) (lf 1008916279371300910) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399366860) (lf 1004423675128807474) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 2885902347) (lf 3162467) (lf 16375513126) (lf 2885902347)) (node (lf 59926403915789) (lf 702640711002193936) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184259268) (lf 1135017065582231616) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549861) (lf 666609712007053320) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 837759150552727568) (lf 129755526299716) (lf 1187857)) (node (lf 2039991) (lf 963853888912883736) (lf 2039991) (lf 2039991)) (node (lf 121510733389981) (lf 1135039062526099568) (lf 121510733389981) (lf 121510733389981)) (node (lf 139105067180253) (lf 1062958370958917640) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 113260637044780) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 7600977378459460927516) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9932890132) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3178821) (lf 97862440861732) (lf 1335431)) (node (lf 8191210140627507527822) (lf 981896882039767116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849485) (lf 963869282075672628) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932939) (lf 3342701) (lf 120957688315946) (lf 42333143932939)) (node (lf 1974417) (lf 927820693310537744) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 1008918480139419720) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 909808493555515400) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 878297595049787416) (lf 13288407110) (lf 5570256915)) (node (lf 16845856939) (lf 9150503878454858579992) (lf 16845856939) (lf 16845856939)) (node (lf 778319) (lf 122608700391432) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 129749620555784) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 123158389964846) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 123156979630124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 122609103093796) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 76972793987084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3260747) (lf 14764703780) (lf 2483200005)) (node (lf 303139) (lf 123159665205334) (lf 303139) (lf 303139)) (node (lf 12322920488879339945998) (lf 8855401024664405458996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 1098989372571549770) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787531) (lf 3375481) (lf 7453376416366379712562) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 1008923973939544080) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 1117015866312949832) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417176) (lf 134148203511816) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 29139004497941) (lf 1116999920173121560) (lf 1098989367538155594) (lf 29139004497941)) (node (lf 516155) (lf 783712100156801052) (lf 516155) (lf 516155)) (node (lf 843811) (lf 105012755988492) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 765688905285795852) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069845) (lf 1135014320561684532) (lf 51129237069845) (lf 51129237069845)) (node (lf 12101532535098123534404) (lf 136347495432236) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16846250187) (lf 516134) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 9932423188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 882803388063301670) (lf 79187223900077411688054791)) (node (lf 32438747504683) (lf 1135039058432458864) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668770955282) (lf 1117015865104990262) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 15839518828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 3441023) (lf 8707854092572713254962) (lf 5301739535)) (node (lf 2007221) (lf 918817891967926296) (lf 2007221) (lf 2007221)) (node (lf 68725718605901) (lf 1008926177123582030) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 11945787400) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 963877533110681628) (lf 1098993765584666706) (lf 12147925125)) (node (lf 1630403) (lf 810733699129049116) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 105012756545548) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 765688908372852748) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805813389) (lf 918836589504331834) (lf 10805813389) (lf 10805813389)) (node (lf 99739700883462732043010058) (lf 1080981565829988396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016382146554406048989228) (lf 122606955724842) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195179) (lf 108861583835156) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 311332) (lf 548869)) (node (lf 1319055) (lf 123158725681224) (lf 1319055) (lf 1319055)) (node (lf 51132458688525) (lf 1008919577906233390) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3309923) (lf 1099008059235991590) (lf 10403029131)) (node (lf 1433647) (lf 900799095143497744) (lf 1433647) (lf 1433647)) (node (lf 1098999269451923604) (lf 123158993141824) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 882782497342062600) (lf 2023543) (lf 2023543))) (node (node (lf 1224988445433233416) (lf 900827137522073616) (lf 990899676335767620) (lf 1224988445433233416)) (node (lf 16711590041) (lf 1134990677303099416) (lf 16711590041) (lf 16711590041)) (node (lf 15101304989) (lf 122604941836296) (lf 15101304989) (lf 15101304989)) (node (lf 17249050869) (lf 14093533192) (lf 17249050869) (lf 17249050869))) (node (node (lf 1253401) (lf 15033720876) (lf 1253401) (lf 1253401)) (node (lf 56630687883271) (lf 8855355975473992138780) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 990896931314827284) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 7748542315054057996300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3293509) (lf 107758045659172) (lf 1597579)) (node (lf 4362346525) (lf 123158994116684) (lf 4362346525) (lf 4362346525)) (node (lf 130305886822541) (lf 1135006070465888308) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 14966898758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 3441009) (lf 990885382684606506) (lf 42333143965709)) (node (lf 30240126951443) (lf 1134986279256588304) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951430) (lf 1008919579651063880) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781943) (lf 1062930883167813640) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 918823944382414872) (lf 108858631192646) (lf 10403094675)) (node (lf 12550840477) (lf 8855364980474223640600) (lf 12550840477) (lf 12550840477)) (node (lf 1827023) (lf 778248) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 129749620686856) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 98966985769012) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 927840484519739436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 122609640030244) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 8707854071681992327180) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 115454627168292) (lf 13221601413)) (node (lf 1400995) (lf 123159933378650) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 1117015864970772532) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111830139851395719213236274) (lf 14966997074) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112710479126669) (lf 3539321) (lf 9002902918560800620594) (lf 112710479126669)) (node (lf 29140480991253) (lf 1135030261064368144) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 9298276015816687157320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754200477940) (lf 801734195516096520) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182836931263069331474) (lf 89620667007004) (lf 14093713490) (lf 10182836931263069331474)) (node (lf 1564855) (lf 918820090991181852) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004396184787566604) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 76971719819276) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10477894764999764770828) (lf 900827140072210486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13490503876) (lf 981894675969933356) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 14965997606) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 93468420816916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 1062947375842476070) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 684626311150501904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309248211) (lf 1008918479199895610) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 122609640079442) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5301723143) (lf 89619861889040) (lf 108864805060676) (lf 5301723143)) (node (lf 30239992635415) (lf 1116976278525018136) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716428) (lf 1117015866715603022) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 16846119099) (lf 97863514603528) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 123158389817372) (lf 129749620686936) (lf 1677910023)) (node (lf 11953940561512800755778) (lf 7527091322972686172188) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 1099000914021089292) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7305712370893166362636) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 123157785894970) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416455883) (lf 131956428636204) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091627) (lf 1098983323848310826) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375405) (lf 9932832788) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 11408850980) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1117002671837872200) (lf 1269903) (lf 1269903)) (node (lf 59928551661581) (lf 1080987067549089838) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 13154902084) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3228009) (lf 7748515309948968140842) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1008901983706660880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 123159664312384) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 76972793364488) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956877) (lf 981874338628845584) (lf 990899677141106756) (lf 9731956877)) (node (lf 67623924949035) (lf 1008916277894905880) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353229) (lf 122605478772744) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 15838576648) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330573015638421454868) (lf 138549404860460) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127007486189767) (lf 1008923974744850460) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 1062972117538930708) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 9395961868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3293511) (lf 13288128548) (lf 1089541)) (node (lf 10805813401) (lf 1135019267223158860) (lf 10805813401) (lf 10805813401)) (node (lf 1062970472097464460) (lf 1008918478797242420) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200723052) (lf 13557555274) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42334217805837) (lf 3539313) (lf 1098971775352242218) (lf 42334217805837)) (node (lf 63225878437907) (lf 1008916277358034960) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 1008923977697640520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 97859890610184) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 1098987168515031110) (lf 14161207443)) (node (lf 12483723420) (lf 1008926173499703320) (lf 12483723420) (lf 12483723420)) (node (lf 1153045214564941984) (lf 14965997576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 666609713215078412) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 981883685752750132) (lf 12550627475) (lf 12550627475)) (node (lf 40136939708425) (lf 1116991671687872556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 129757338239012) (lf 7315742763) (lf 7315742763)) (node (lf 3244315) (lf 882786895388770324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 129749620555812) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 1135026965952036954) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 1008908583326662710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 14765514844) (lf 16443662515) (lf 16443662515))) (node (node (lf 918813498284261508) (lf 3391869) (lf 11946229810) (lf 918813498284261508)) (node (lf 1387172460461703188) (lf 702645109048705048) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510733439131) (lf 1008926176989364300) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 11408850952) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 819744752848519196) (lf 15838576728) (lf 10268876947)) (node (lf 1441222253865320480) (lf 123155771654172) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 801717702841647116) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875768844) (lf 981891933365026870) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1646788) (lf 1135017065582231596) (lf 1646788) (lf 1646788)) (node (lf 62129722662989) (lf 1004400584847409194) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260709) (lf 97866467393556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 1098986069003108390) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 7600743184681767469072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787605) (lf 1117015865373425722) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028083) (lf 1099000918718709842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 734170311808974864) (lf 7748542345840383574084) (lf 11745239183)) (node (lf 12282388631) (lf 810731500105793560) (lf 12282388631) (lf 12282388631)) (node (lf 15101305051) (lf 1080987070233444438) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 13153894408) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659591) (lf 1134996726765027356) (lf 1099008059235991656) (lf 5838659591)) (node (lf 11953940561512599404548) (lf 918820090991345692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 860280997248581652) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 7305793435686459179020) (lf 3260675) (lf 3260675))) (node (node (lf 270363) (lf 109964249595968) (lf 270363) (lf 270363)) (node (lf 120410282221707) (lf 1135039055815114796) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057823949) (lf 1004411580500721714) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408175) (lf 134150351650836) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 882803388063301668) (lf 1335429)) (node (lf 1564823) (lf 927853684363739212) (lf 1564823) (lf 1564823)) (node (lf 121509793849541) (lf 9150422829054728552500) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194287) (lf 122608700555332) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 111062083518506) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 837748699823554576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 136354475212864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 765693303332175880) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1134996725959720976) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 12550824107) (lf 7896125281440327368728) (lf 12550824107) (lf 12550824107)) (node (lf 9298167940976811278492) (lf 105014769303560) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 1062964968028782600) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87971199107220) (lf 918829992434565166) (lf 87971199107220) (lf 87971199107220)) (node (lf 127008023109831) (lf 1117015863360159772) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 122606955348004) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 134149814779916) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3539273) (lf 13556596772) (lf 4630585349)) (node (lf 15100813465) (lf 1080977171206242382) (lf 15100813465) (lf 15100813465)) (node (lf 61028197556295) (lf 1008919578308886580) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 122609103208522) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000834017453136398098442) (lf 3277173) (lf 7748515314347014651954) (lf 81000834017453136398098442)) (node (lf 133603213631667) (lf 1008918476381323280) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426767385) (lf 8855419050058031251528) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621024345) (lf 294920) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7748434236364146507923) (lf 123156242300952) (lf 129755928952906) (lf 7748434236364146507923)) (node (lf 138550948823196) (lf 1135030261601239064) (lf 138550948823196) (lf 138550948823196)) (node (lf 942181) (lf 134153237331976) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 666609716570521612) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 123157382455348) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745221) (lf 109955995140140) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 122607492284454) (lf 15906726091) (lf 15906726091)) (node (lf 3473693) (lf 1062930883167944724) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 134148204068900) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 136354475827320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 63228026183699) (lf 1008916279908171830) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 1564776) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 3539325) (lf 945853785262669874) (lf 1171471)) (node (lf 12148170901) (lf 1008892088638734360) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675162) (lf 1135030265090900044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1098971775351734280) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 900827138327379996) (lf 134155183489116) (lf 10268876933)) (node (lf 581699) (lf 7379481341585722294300) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 14966423564) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 1062926485121449996) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 1135007172595253302) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 1080976068271767596) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129722466349) (lf 12819185706) (lf 62129722466349) (lf 62129722466349)) (node (lf 3211559) (lf 882786896731209748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138699) (lf 3293533) (lf 720934) (lf 1138699)) (node (lf 8633913991695749628042) (lf 8855121781696298680336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482309) (lf 981894675969933376) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 115461874925636) (lf 11745222791)) (node (lf 1499317) (lf 1008908581313396760) (lf 1499317) (lf 1499317)) (node (lf 14832853197) (lf 1080987070501879898) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347548) (lf 1098986069003108360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282175639) (lf 100066497314860) (lf 12282175639) (lf 12282175639)) (node (lf 15369609413) (lf 1008916278163341340) (lf 15369609413) (lf 15369609413)) (node (lf 16443613413) (lf 882810540257738772) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 882782498684698636) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 15033720896) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 9150395804158429397038) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399416036) (lf 14966734898) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 1062930883168370708) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 1098959680724336660) (lf 90117)) (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710789) (lf 8855337970971087274030) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 105015306682418) (lf 1957999) (lf 1957999))) (node (node (lf 5033385995) (lf 3195235) (lf 129749620555814) (lf 5033385995)) (node (lf 1351104630041640972) (lf 7379400270195359711248) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120960373522580) (lf 927853678659469376) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104664461493) (lf 76968229961736) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 89619861864464) (lf 134153572876356) (lf 9346855575561)) (node (lf 16711606425) (lf 123155503382552) (lf 16711606425) (lf 16711606425)) (node (lf 139103053766813) (lf 1135043460572610680) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599021) (lf 1098987168514752520) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642887) (lf 117658683621420) (lf 14429642887) (lf 14429642887)) (node (lf 47834058006599) (lf 7896125283639350624284) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 14966489108) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 891789697939456012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3195205) (lf 97863514603556) (lf 1597575)) (node (lf 1318945) (lf 123158993141795) (lf 1318945) (lf 1318945)) (node (lf 130305886871693) (lf 123157382430772) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 3285391) (lf 11409358890) (lf 15944059559941)) (node (lf 16107552912) (lf 981863889644290064) (lf 16107552912) (lf 16107552912)) (node (lf 118211661586583) (lf 8855355999663247949896) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 9932275720) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 878300893584719896) (lf 129755660517446) (lf 5570453523)) (node (lf 16845856923) (lf 9298077831044803428376) (lf 16845856923) (lf 16845856923)) (node (lf 1843423) (lf 122609103093768) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 134148203937800) (lf 1007735) (lf 1007735))) (node (node (lf 6107127827) (lf 1080959579020197934) (lf 6107127827) (lf 6107127827)) (node (lf 7896134315035445444742) (lf 837768490630152236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196222757368004680) (lf 1564708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293461) (lf 1062926485121859596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 852004) (lf 4630683653)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 12322920488879339913230) (lf 1008926175378751540) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 3424633) (lf 7748524321546269409330) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 9150548910053085855760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398212635) (lf 1135030264822464584) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199448) (lf 311304) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 29138736029701) (lf 1134996726496591896) (lf 8707854105766852788298) (lf 29138736029701)) (node (lf 516151) (lf 810733698323677212) (lf 516151) (lf 516151)) (node (lf 942187) (lf 122604942032908) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 882782497342259212) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 837769597188259894) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101460469257547055112) (lf 918844280247222316) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846250155) (lf 1564710) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 81369766346772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 11945787430) (lf 13355835527)) (node (lf 32438613270539) (lf 1135043456478969976) (lf 32438613270539) (lf 32438613270539)) (node (lf 14698602707) (lf 123157785083962) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867061) (lf 16376127604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239499) (lf 3473791) (lf 1062947375842918450) (lf 3154239499)) (node (lf 16443154581) (lf 963853888912719896) (lf 16443154581) (lf 16443154581)) (node (lf 51133398229021) (lf 8855419053356566134862) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 945853783786012680) (lf 16846315707) (lf 16846315707))) (node (node (lf 6641530511650192507012) (lf 981874339434151964) (lf 120953259130968) (lf 6641530511650192507012)) (node (lf 1663171) (lf 7527082315773431414812) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 122604942589964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 765688909446594572) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682637) (lf 927843788759089210) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 1117010363385823276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630434348) (lf 990896932791222314) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3244331) (lf 111060607123476) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 5905891364) (lf 90119)) (node (lf 1564833) (lf 1080973869248479267) (lf 1564833) (lf 1564833)) (node (lf 59928551710733) (lf 8043744282121173909550) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3342691) (lf 97867943788586) (lf 11476770955)) (node (lf 25841409253391) (lf 123154966347792) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184144532) (lf 1080976068271767616) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147507) (lf 9395339272) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784716) (lf 918823943845543952) (lf 107759119564868) (lf 1224996691971784716)) (node (lf 2039961) (lf 7527172385566955733016) (lf 2039961) (lf 2039961)) (node (lf 139103322218701) (lf 81368088477704) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653533) (lf 720904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 15032934444) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217785703672605851654) (lf 9150503880653881835548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 1004423673115541524) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 8117477196528920117260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3342661) (lf 107759119400996) (lf 1335443)) (node (lf 2214797329) (lf 1080976071694614604) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 7527172400960118521908) (lf 130306960629901) (lf 130306960629901)) (node (lf 70926084186217) (lf 122608834773062) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42334217707533) (lf 3457393) (lf 1062942977796276266) (lf 42334217707533)) (node (lf 63225610018867) (lf 7527172381168909221904) (lf 63225610018867) (lf 63225610018867)) (node (lf 999917328870719638) (lf 8855365006862502707272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577650871) (lf 1098959680723648520) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 918841536568459288) (lf 1062958370959065158) (lf 12013707411)) (node (lf 16980074677) (lf 8043744270026546003992) (lf 16980074677) (lf 16980074677)) (node (lf 140752589668572) (lf 1826824) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138689183988937637950) (lf 134148204068872) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 900827139937992756) (lf 10537361547) (lf 10537361547)) (node (lf 1646665) (lf 981883680853491756) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 14965997604) (lf 7449976939) (lf 7449976939)) (node (lf 3424537) (lf 1062926485121990668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3440975) (lf 1062964968028782628) (lf 13221666949)) (node (lf 1466531) (lf 123159933640794) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 9150666023434607001652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 1564760) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093893) (lf 3187075) (lf 115460666966066) (lf 112710479093893)) (node (lf 64324987412517) (lf 9150666003643397701648) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 1008919579919499340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 882798990016725000) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 85766403620892) (lf 134154512400466) (lf 10182836929063844724740)) (node (lf 1564847) (lf 927827290380140572) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 76972793561100) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875818004) (lf 918841538581725238) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490503876) (lf 123158724673580) (lf 13490503876) (lf 13490503876)) (node (lf 62129722712141) (lf 129757338239014) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178789) (lf 765693306419363860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13153894438) (lf 13745036271621)) (node (lf 102816082649227) (lf 684626312492679184) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 1008923976758116410) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316468) (lf 1004423677276291154) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301985295) (lf 95668450910254) (lf 891820484265033796) (lf 5301985295)) (node (lf 65424633159703) (lf 7527055291976643887128) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567303803656044572) (lf 1135030265225117774) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2072701) (lf 1062947375842476040) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 134148204068952) (lf 3691192343)) (node (lf 11953832472922519257092) (lf 1008906382558543900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258149) (lf 105013292859412) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 97865930522636) (lf 3195139) (lf 3195139))) (node (node (lf 14832345237) (lf 123158390063162) (lf 14832345237) (lf 14832345237)) (node (lf 129206509478091) (lf 136354475212844) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873101) (lf 1099000916034355242) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391789) (lf 120956211920916) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 93464394285092) (lf 1106053)) (node (lf 1564827) (lf 1135017065582231587) (lf 1564827) (lf 1564827)) (node (lf 59929625468941) (lf 1117015864568119342) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 13154115652) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3260777) (lf 882798991359115306) (lf 11476885643)) (node (lf 11745452175) (lf 810727102059282448) (lf 11745452175) (lf 11745452175)) (node (lf 65426781003847) (lf 1117010363385823296) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 1062926485121237000) (lf 7986896983) (lf 7986896983))) (node (node (lf 10805715085) (lf 123156242235408) (lf 8707854102468317904964) (lf 10805715085)) (node (lf 67623924883483) (lf 8855337958876459368472) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832738461) (lf 12818087944) (lf 14832738461) (lf 14832738461)) (node (lf 16980549869) (lf 16375513096) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330573015638421454856) (lf 837765199141748782) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 113812943986823) (lf 9150548916650155622428) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1098983322371915796) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 120955675049996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3342663) (lf 108857557303332) (lf 872488965)) (node (lf 10805813393) (lf 1135019269370642508) (lf 10805813393) (lf 10805813393)) (node (lf 8707854107422429315212) (lf 8855355988668131672116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395039200723048) (lf 13556768842) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 9003074050948594499626) (lf 80999653353768227677749252)) (node (lf 92487031301390908245950482) (lf 8855337954478412857360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882121) (lf 8855401035659521736776) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621122665) (lf 107756703219720) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 981874339165716504) (lf 13556711498) (lf 12013756563)) (node (lf 16912957620) (lf 9150566928849641881624) (lf 16912957620) (lf 16912957620)) (node (lf 140752589668512) (lf 12818645000) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105567) (lf 6567707499954620760076) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 981891933230809140) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745223) (lf 1135006070465789996) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 134153237332004) (lf 7181262891) (lf 7181262891)) (node (lf 3375389) (lf 9932406804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 134148203937828) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 131956429054064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 900819985864589366) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379338) (lf 3416479) (lf 129754318340146) (lf 918820095555379338)) (node (lf 1482931) (lf 7379400274593406222360) (lf 1482931) (lf 1482931)) (node (lf 121510733373595) (lf 9150566957436944203852) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 945849385739436040) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 878301993364799516) (lf 16375513176) (lf 10537312403)) (node (lf 1441222253865320480) (lf 1080949679992438812) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 882782497342275596) (lf 8658034801) (lf 8658034801))) (node (node (lf 86322065875085) (lf 123157517459510) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 927853678659469356) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 882810541734133802) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309861) (lf 801722103438393364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143286557491204) (lf 3178845) (lf 1062958370958917670) (lf 9740205143286557491204)) (node (lf 1053944579064422562) (lf 7895891089861657165840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443400389) (lf 918844280247222336) (lf 16443400389) (lf 16443400389)) (node (lf 16712114419) (lf 122610311200856) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892722831) (lf 878285499884830736) (lf 909834882774548548) (lf 13892722831)) (node (lf 16577388723) (lf 1008905282778464280) (lf 16577388723) (lf 16577388723)) (node (lf 123709890977997) (lf 1117015867252473942) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227619436) (lf 107758045659144) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 5838921751) (lf 5838921751)) (node (lf 13758963909) (lf 123155771818012) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 1004396185324437524) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 112161125400640) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 1135043453861691436) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091597) (lf 1004413779524010034) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 945837291514511380) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 891810587452260388) (lf 1597573)) (node (lf 1826967) (lf 927853686511222860) (lf 1826967) (lf 1826967)) (node (lf 130305886871749) (lf 900818886352961588) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3195245) (lf 9002920928561263624234) (lf 1155085)) (node (lf 1433745) (lf 1008908580776525840) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 7600977402648716738632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 801722100888010760) (lf 16712130803) (lf 16712130803))) (node (node (lf 1812111379) (lf 878287699444989976) (lf 909835982286176326) (lf 1812111379)) (node (lf 12550824091) (lf 8043699234030272217112) (lf 12550824091) (lf 12550824091)) (node (lf 1826911) (lf 105015306240008) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1098993765584617480) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 918841538044854318) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 1135030261869674524) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 122607492284452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 945832894541742092) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 111056580591652) (lf 1409392645)) (node (lf 15100813457) (lf 1135020366734786638) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 8855364995867386429492) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541484) (lf 1004423676739420234) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 81000834017453136196747268) (lf 3309941) (lf 882803389405626418) (lf 81000834017453136196747268)) (node (lf 133603213598867) (lf 9150503874056812068880) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248486510664) (lf 9150566955237920948296) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 13872528070710259515496) (lf 5905874952) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1220629) (lf 123155503407128) (lf 134153975529546) (lf 1220629)) (node (lf 16912908444) (lf 9150666008041444212760) (lf 16912908444) (lf 16912908444)) (node (lf 876647) (lf 134155384815624) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 666609717644263436) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 123158390014004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933166948361) (lf 112155286831148) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 122608700391462) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 765693303332323348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 1099008059235991588) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 138553498820732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512453668972421186) (lf 9298059833138968330294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 852063) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 3359103) (lf 97863514914866) (lf 1140973579)) (node (lf 16443154611) (lf 9150287705672744402968) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 9150666036628746534988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 882803388063301640) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957909) (lf 918823944650850332) (lf 15838576744) (lf 12147957909)) (node (lf 614467) (lf 7527055294175667142684) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 1098955282677284876) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 1135014320695902262) (lf 14832345243) (lf 14832345243)) (node (lf 58829979639883) (lf 1117004865827602476) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 11409285162) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309863) (lf 882786897804951572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885787659) (lf 3342685) (lf 14764703782) (lf 2885787659)) (node (lf 24741897609229) (lf 9150269686876188377104) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832672917) (lf 123158724673600) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 134153237332072) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 810737552788455440) (lf 13154058308) (lf 13892706439)) (node (lf 12282405017) (lf 9297996766251510611992) (lf 12282405017) (lf 12282405017)) (node (lf 16980353243) (lf 1117015867520909402) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 909835981346619400) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429659287) (lf 102265520603180) (lf 14429659287) (lf 14429659287)) (node (lf 13758931077) (lf 8855337961075482624028) (lf 13758931077) (lf 13758931077)) (node (lf 15906676933) (lf 1004410478975811604) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 8117450174931155845132) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 131952334995520) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 123156979777582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218402152652) (lf 1004418177570586674) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3309875) (lf 1098959680724205588) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 93461307244580) (lf 155653)) (node (lf 1319067) (lf 981894683016511560) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 9298059828740921819182) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 1062954527366152242) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033517067) (lf 3228003) (lf 134148203937830) (lf 5033517067)) (node (lf 1351139264859291660) (lf 7526974222785304559632) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 134155184259220) (lf 963882476215304256) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980549813) (lf 765688905285599240) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143082815497) (lf 900799095143424016) (lf 945863679793578052) (lf 18143082815497)) (node (lf 1482905) (lf 1080947480969347096) (lf 1482905) (lf 1482905)) (node (lf 15101305037) (lf 9298276037806919712880) (lf 15101305037) (lf 15101305037)) (node (lf 16980599005) (lf 13556596744) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 119857706909740) (lf 14429905047) (lf 14429905047)) (node (lf 56630687899719) (lf 8043699236229295472668) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 1004418175557320724) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 8707754992490189996044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3227973) (lf 909834881834975268) (lf 1204363)) (node (lf 2214830105) (lf 123158993854540) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629957) (lf 1080962874132135988) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 1099000917779185732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740152582149) (lf 3375473) (lf 129753781469226) (lf 24740152582149)) (node (lf 1466419) (lf 123154966511632) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 9150503904843137646664) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880247) (lf 81369766199304) (lf 16577880247) (lf 16577880247))) (node (node (lf 82814444134824463330082835) (lf 837759151089598488) (lf 945864779305205830) (lf 82814444134824463330082835)) (node (lf 102816351084699) (lf 8043708241229526974488) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 516104) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 120953259130888) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 6107389979) (lf 6107389979)) (node (lf 8486430125394151096454) (lf 98960341893164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860044872) (lf 778276) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326229) (lf 1098955282677694476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 15838576676) (lf 4630814725)) (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 9150566944242804670516) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 14094426194) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720901) (lf 3449251) (lf 891810588660383794) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1008926172962832400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 9150666034429723279432) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130805) (lf 5905891336) (lf 16712130805) (lf 16712130805))) (node (node (lf 83417800140907063963435012) (lf 1135014318682636312) (lf 9003074068540780544074) (lf 83417800140907063963435012)) (node (lf 516143) (lf 85766202294300) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 122604942049292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 909804095509135372) (lf 1958111) (lf 1958111))) (node (node (lf 51129505521685) (lf 878304194132918326) (lf 51129505521685) (lf 51129505521685)) (node (lf 12101532526851584983048) (lf 927851479636181036) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15772246187) (lf 1826854) (lf 15772246187) (lf 15772246187)) (node (lf 3473695) (lf 81370840088596) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 97862440861734) (lf 13355901063)) (node (lf 58827831877675) (lf 1135043458626453624) (lf 58827831877675) (lf 58827831877675)) (node (lf 16309215443) (lf 7527172404258653405242) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 16375513183) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301723147) (lf 3506559) (lf 1098976173398753330) (lf 5301723147)) (node (lf 16443154581) (lf 123155503218712) (lf 16443154581) (lf 16443154581)) (node (lf 68725718605853) (lf 9150566958536455831630) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 97862440861704) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1062970465587003480) (lf 1237015)) (node (lf 1728707) (lf 1008905283046899740) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281824) (lf 9002776796880513089548) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14832378013) (lf 963877535123947578) (lf 14832378013) (lf 14832378013)) (node (lf 99740291233316286277107722) (lf 123159932780588) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824868412175078228012) (lf 1004423674591936554) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309867) (lf 909808494495481876) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 129749620146212) (lf 155655)) (node (lf 1826977) (lf 1080973869248479299) (lf 1826977) (lf 1826977)) (node (lf 59929625468997) (lf 1008923975952810030) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 1004413780731969604) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 3178857) (lf 7305793452179133595690) (lf 13624254603)) (node (lf 61026049810471) (lf 1080943082922672144) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1117004865827602496) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 76971719622664) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971784712) (lf 918841536031588368) (lf 1062957271447437380) (lf 1224996691971784712)) (node (lf 136351657132184) (lf 7896107267041817853976) (lf 136351657132184) (lf 136351657132184)) (node (lf 123709890863261) (lf 105013292728328) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050861) (lf 14764703752) (lf 17249050861) (lf 17249050861))) (node (node (lf 48929945329673) (lf 15033983020) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821732469624815622) (lf 9298077833243826683932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 105013293416468) (lf 7986798631) (lf 7986798631)) (node (lf 3260685) (lf 8707773006888699510796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1062957271447273508) (lf 1597587)) (node (lf 4362346521) (lf 1080976073842098252) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 1008916279773954100) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577380161132323242088) (lf 1004423676470984774) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957888517) (lf 3482023) (lf 1098971775352111146) (lf 24740957888517)) (node (lf 32439284424723) (lf 7896107262643771342864) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951382) (lf 9298086864632337252424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 2550431752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161191059) (lf 927848735823216664) (lf 1098987168514900038) (lf 14161191059)) (node (lf 16980074653) (lf 1008923974476415000) (lf 16980074653) (lf 16980074653)) (node (lf 123709958095008) (lf 122609640030216) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105595) (lf 1099008059235991560) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 918833290969448500) (lf 12550643867) (lf 12550643867)) (node (lf 48933166964805) (lf 123157382332460) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255283307) (lf 122610311200804) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 1098955282677825548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 107762072780933) (lf 3457359) (lf 120952453791780) (lf 107762072780933)) (node (lf 55528894341157) (lf 1117012567442522202) (lf 55528894341157) (lf 55528894341157)) (node (lf 1071978770998050958) (lf 9298239976024551850036) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 778328) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3219847) (lf 11946098738) (lf 702640716170477700)) (node (lf 64324987412501) (lf 9298275985030361579536) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825607806998102042) (lf 1008923977966075980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615731) (lf 891806189405683720) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931262867980292) (lf 783715955829489692) (lf 14764703832) (lf 10182836931262867980292)) (node (lf 175926223028256) (lf 963856087935975452) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876163) (lf 1004400582834143244) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1098955282677268492) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875817996) (lf 963877534855512118) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13490503876) (lf 1080973869248479276) (lf 13490503876) (lf 13490503876)) (node (lf 62129722712109) (lf 134155384815654) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195173) (lf 765693307493105684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3473755) (lf 107758045659174) (lf 40133852274697)) (node (lf 129205167055019) (lf 7379382255796850196496) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832787653) (lf 1008926175781404730) (lf 14832787653) (lf 14832787653)) (node (lf 13724936101522781798452) (lf 1062972121699680338) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956875) (lf 109964249595939) (lf 8707755023276515573828) (lf 9731956875)) (node (lf 11437512784544503578646) (lf 8043564126041450856472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839492372788972978204) (lf 1008926177660452950) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084829) (lf 1098976173398310920) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838675991) (lf 1116982328255512604) (lf 1099008059235991640) (lf 5838675991)) (node (lf 97926681079912863791333380) (lf 1008908581581832220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 122605478903828) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 801717705391882252) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 1116999922454822970) (lf 14832345229) (lf 14832345229)) (node (lf 113813212455051) (lf 138553498501164) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127639757) (lf 882810542271004722) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457325) (lf 9932963860) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 93465468026916) (lf 1138821)) (node (lf 1826971) (lf 1135017065582231619) (lf 1826971) (lf 1826971)) (node (lf 12249124496039062568972) (lf 1008906384169156660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 14966882372) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3309929) (lf 882798992432857130) (lf 13624369291)) (node (lf 16040452267) (lf 1008905282241593360) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 123159932780608) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 1098955282677071880) (lf 7986896951) (lf 7986896951))) (node (node (lf 87970662170764) (lf 123158389719056) (lf 1062957271447568452) (lf 87970662170764)) (node (lf 11585104751532957909018) (lf 9150485864056349065240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353181) (lf 14965571592) (lf 16980353181) (lf 16980353181)) (node (lf 16980549853) (lf 115454627168264) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893333) (lf 95668450885678) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 1008926173768138780) (lf 127008023060679) (lf 127008023060679)) (node (lf 135255904018630) (lf 1099000914557960212) (lf 135255904018630) (lf 135255904018630)) (node (lf 3408145) (lf 9396092940) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 108858631045156) (lf 1409359877)) (node (lf 15100813469) (lf 123159128072270) (lf 15100813469) (lf 15100813469)) (node (lf 1062970472097415308) (lf 9150503893848021368884) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657395039200706664) (lf 14966931530) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 81000833945388945089052676) (lf 3178869) (lf 7305793456577180106802) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 9150485859658302554128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106505241) (lf 9298122893429356281928) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621122649) (lf 108856349065224) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 120959835799626) (lf 14161240211)) (node (lf 138550948823196) (lf 1080987066072694808) (lf 138550948823196) (lf 138550948823196)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 123157382332451) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964745) (lf 123157516566572) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 134155384815652) (lf 16040960235) (lf 16040960235)) (node (lf 3391773) (lf 81369766330388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 1062970465587003428) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 131956429316208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 63228026216531) (lf 123157516648502) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 3441021) (lf 134152364916786) (lf 918820095354028164)) (node (lf 12148170901) (lf 7526974227183351070744) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 1080987069562355788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332411) (lf 93464394285064) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147925139) (lf 837759151358033948) (lf 14764802140) (lf 12147925139)) (node (lf 1597507) (lf 1116978477548273692) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 12818939916) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 9395552268) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361557) (lf 123158390030390) (lf 10537361557) (lf 10537361557)) (node (lf 50033081294923) (lf 963882476215304236) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1004410480452206634) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 801722104512135188) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277830) (lf 3244381) (lf 13556596774) (lf 9740205143287027277830)) (node (lf 1053937981793255562) (lf 8043465042451602014224) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14161584277) (lf 927851479636181056) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 129757338239064) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 8117477227315245695044) (lf 11745222795)) (node (lf 16577388695) (lf 7379517368183718068248) (lf 16577388695) (lf 16577388695)) (node (lf 139103322218715) (lf 1135030265761988694) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619420) (lf 990899676335603720) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893331) (lf 95668450738220) (lf 10268893331) (lf 10268893331)) (node (lf 15369576645) (lf 7527172387765978988572) (lf 15369576645) (lf 15369576645)) (node (lf 7852564517) (lf 860285395295158292) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 107761535320076) (lf 3293443) (lf 3293443))) (node (node (lf 270351) (lf 112163272884288) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 1008905284254859310) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127590605) (lf 12819251250) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506479) (lf 990873288056700948) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 11945787428) (lf 1138823)) (node (lf 1564815) (lf 963882476215304227) (lf 1564815) (lf 1564815)) (node (lf 112713566560397) (lf 918833285130879028) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 107764958167108) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 3244397) (lf 115460130095146) (lf 15944059559947)) (node (lf 1974447) (lf 900799095143661584) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215052822) (lf 7896125307828606435400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 882786895388639240) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 89620398571544) (lf 8707773038774536716358) (lf 3422724115)) (node (lf 16845856947) (lf 1008918476918194200) (lf 16845856947) (lf 16845856947)) (node (lf 778331) (lf 122607492284424) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 120952453791752) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 3959660571) (lf 3959660571)) (node (lf 127007486173319) (lf 810743593928343596) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820872) (lf 107764957872164) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391763) (lf 8707809035685718540300) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 14093533220) (lf 2483134469)) (node (lf 1008894837687255184) (lf 981902379597906006) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 61028197556239) (lf 9150512901047276126260) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 111063493050442) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017453136398098436) (lf 3342709) (lf 882803390479368242) (lf 81000834017453136398098436)) (node (lf 6863008549520194945170) (lf 8043708236831480463376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549287205854838808) (lf 9298140907827865796680) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13872528070710259515480) (lf 6979616776) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 15944596496403) (lf 123158389784600) (lf 8707809069770579001418) (lf 15944596496403)) (node (lf 1564735) (lf 9298239960631389061144) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 860268902083624972) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 8707529812508821061644) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 15032909868) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 122608834625574) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 801722100888158228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 11408850982) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 138553499082876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470404365078690807826) (lf 1008918478931460150) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 1826920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 3383707) (lf 1062947375842787378) (lf 1140973575)) (node (lf 134702322573461) (lf 83567179038744) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956382669815962) (lf 9298276018015710412876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 891810587452260360) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 918841536836894748) (lf 16375513192) (lf 10537312389)) (node (lf 680003) (lf 7600842270470639566876) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 122604942458892) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 6567806579146423091212) (lf 17249050849) (lf 17249050849))) (node (node (lf 88521223348365) (lf 102265520652346) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081278475) (lf 123159127375916) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630988) (lf 14966669354) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326247) (lf 8707745989688981749780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 852006) (lf 5033271307)) (node (lf 59926403964965) (lf 9297843639466133225488) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443482261) (lf 1080973869248479296) (lf 16443482261) (lf 16443482261)) (node (lf 16712114405) (lf 1099008064269221996) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 120959433146436) (lf 13892968591)) (node (lf 16711606453) (lf 900803493190172696) (lf 16711606453) (lf 16711606453)) (node (lf 14832853149) (lf 1135030266030424154) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 13288128520) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 10939269164) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 9150485866255372320796) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3408135) (lf 882782499758440460) (lf 3408135) (lf 3408135))) (node (node (lf 778267) (lf 138549404860480) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 7527172397661583638574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416012) (lf 122607492595762) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424565) (lf 990873288862040084) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 108856349081636) (lf 286725)) (node (lf 1319063) (lf 123158725419080) (lf 1319063) (lf 1319063)) (node (lf 59929625469003) (lf 1008918478394589230) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 1062972119552196658) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 3260771) (lf 134148204068902) (lf 9597722763)) (node (lf 1351139264859242508) (lf 1008892088101863440) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 134154513055892) (lf 981896874993221696) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298276040563618513076) (lf 801717702841434120) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035172900632860393480) (lf 900799095143686160) (lf 8707809066472044118084) (lf 10035172900632860393480)) (node (lf 2039989) (lf 1116976278525181976) (lf 2039989) (lf 2039989)) (node (lf 16980386013) (lf 105012755791880) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 111056580591624) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026202252887867526) (lf 15032746019) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 56630687948871) (lf 1008918477186629660) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 122605479329812) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 111060070252556) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3260741) (lf 13153894436) (lf 1335435)) (node (lf 2214830097) (lf 123158993141827) (lf 2214830097) (lf 2214830097)) (node (lf 121509793800333) (lf 1116991671687970868) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1004413780866187334) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 3408241) (lf 134151828045866) (lf 24740957921293)) (node (lf 32439284441139) (lf 1116971880478670864) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 9298077857433082495048) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 81370839941128) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 990900775847395398) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1008919576429838360) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1564680) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 1062970465587003400) (lf 974959) (lf 974959))) (node (node (lf 85232590957988797898440714) (lf 837768497676632116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8486466154191170060422) (lf 918833285130780716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860028488) (lf 1826852) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375385) (lf 990868890815528972) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 16375513124) (lf 10000375941)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 1080987067951743028) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 14093639762) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787525) (lf 3506553) (lf 891810589734125618) (lf 112709673787525)) (node (lf 1482805) (lf 1117015862554853392) (lf 1482805) (lf 1482805)) (node (lf 104575551798932480008470554) (lf 9298239987019668127816) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018101) (lf 129749620146184) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182728842672787832836) (lf 85764860043292) (lf 14093582418) (lf 10182728842672787832836)) (node (lf 1564859) (lf 900805692213264412) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 765688908842614796) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 9395535884) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 100066497396790) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490503876) (lf 963880277192015916) (lf 13490503876) (lf 13490503876)) (node (lf 9224444023324234301610) (lf 122609640030246) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490079) (lf 1062930883167961108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 108861718642823) (lf 3277145) (lf 97863514603558) (lf 108861718642823)) (node (lf 90068884478223274941366282) (lf 5756068777307456864272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1008916280176607290) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 16376389748) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154239495) (lf 3539327) (lf 7453376426261984362564) (lf 3154239495)) (node (lf 1499191) (lf 1080947480969183256) (lf 1499191) (lf 1499191)) (node (lf 68725718491165) (lf 1080987069696573518) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250171) (lf 990889780730806280) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 123156242333724) (lf 1098999263142838360) (lf 1677910035)) (node (lf 1613893) (lf 9150395794262824747036) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 7231925394598193938444) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 981886984287633466) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385788735498) (lf 1080983764853276716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623227781164) (lf 1062972119015325738) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3326251) (lf 115458653700116) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 909820588183601188) (lf 155659)) (node (lf 1269911) (lf 1080973874818842696) (lf 1269911) (lf 1269911)) (node (lf 51132458639373) (lf 9150566940944269787182) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 13153894463) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3211625) (lf 107763548586026) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 783705504295010320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 123159127375936) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 990868890009567240) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971768328) (lf 927831143100301328) (lf 1098986069003272260) (lf 1224996691971768328)) (node (lf 1531963) (lf 8043681219631762702360) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 81370235961352) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 851976) (lf 17249050845) (lf 17249050845))) (node (node (lf 48930482233353) (lf 131952334995500) (lf 48930482233353) (lf 48930482233353)) (node (lf 118211393167559) (lf 1008919576698273820) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 1062954525352886292) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 115458116829196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 1098986069003108388) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 1117004870861127756) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 9298059832039456702516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171752) (lf 1099000917913403462) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143932933) (lf 3506545) (lf 1062942977796407338) (lf 42333143932933)) (node (lf 63225878470707) (lf 8043681215233716191248) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553853078) (lf 8043744296414825070664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 93461307228168) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 1062958370959196230) (lf 12013723795)) (node (lf 16980025501) (lf 9298122867041077215256) (lf 16980025501) (lf 16980025501)) (node (lf 1153045214564941984) (lf 5906096136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 666609713080860684) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 963877534721294388) (lf 14698127515) (lf 14698127515)) (node (lf 57729259987013) (lf 1080962874132037676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 12818645028) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 9003074034455920082956) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3490127) (lf 6980042788) (lf 1105927)) (node (lf 10773132750418740527108) (lf 1135026963804553306) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978770998018190) (lf 9298276004821570879540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 1826904) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 120958225186866) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 702645107706527768) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 9150548943038434689100) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 909820588183601160) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182836931263069331460) (lf 810737553593761820) (lf 852056) (lf 10182836931263069331460)) (node (lf 175930450911294) (lf 981870486713892892) (lf 175930450911294) (lf 175930450911294)) (node (lf 1876131) (lf 882810539720867852) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 765688905285812236) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164980977407000588) (lf 981884785264377910) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1646790) (lf 1117002666804314156) (lf 1646790) (lf 1646790)) (node (lf 68726792478797) (lf 860285396771553322) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227941) (lf 7231925398996240449556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 1062957271447273510) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 7526956208386795044880) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482323) (lf 1080987068354396218) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250566708) (lf 1098993770618060882) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956871) (lf 15033720899) (lf 111063828348996) (lf 9731956871)) (node (lf 11437512784544503480342) (lf 1008901984243531800) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1567320846287601692) (lf 9150566962934502342742) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 70926889558125) (lf 891820483057057800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 1062970465587101788) (lf 3691175955)) (node (lf 11953940559313576148996) (lf 900805692213428252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 122605478920212) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 801717706465624076) (lf 3227907) (lf 3227907))) (node (node (lf 8117288054694580748428) (lf 1135009371618508858) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314784459) (lf 1117024657037197356) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091621) (lf 1004410480989077554) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 129752305074196) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1098971775351734308) (lf 1204357)) (node (lf 1237135) (lf 1135017070347386952) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601103884) (lf 8855256909476329340980) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3342697) (lf 9002893906963499352106) (lf 13624500363)) (node (lf 16040452239) (lf 9150395787665754980368) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 131956428636224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 81366276538376) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 1098986069003403332) (lf 1204243)) (node (lf 11585104751532957843482) (lf 9298059816646293913624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053652125) (lf 14965587976) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980484317) (lf 115455700910088) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780629) (lf 900827139535339566) (lf 10805780629) (lf 10805780629)) (node (lf 118210990497927) (lf 1080987066341130268) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 14965588004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 129751768203276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 1062958370958917668) (lf 2483101701)) (node (lf 10805780625) (lf 123159128334414) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 9298077846437966217268) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 1004418179181199434) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017446539126980612) (lf 3195253) (lf 107764085456946) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 9298059812248247402512) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 1008926176720928840) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 111055640756232) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161436819) (lf 123155503144984) (lf 13556842570) (lf 14161436819)) (node (lf 16912957596) (lf 1117015863091724312) (lf 16912957596) (lf 16912957596)) (node (lf 876645) (lf 129757338238984) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 123157383241780) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 123157785034796) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 122606955348006) (lf 16846266603) (lf 16846266603)) (node (lf 3440925) (lf 81370840072212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 129749620686884) (lf 4764803079)) (node (lf 56628003266567) (lf 136354475565176) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033618214931) (lf 7896107283534492270646) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 852031) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095555379332) (lf 3506557) (lf 945853784188928050) (lf 918820095555379332)) (node (lf 16443154611) (lf 7895909108658213191704) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 1117015866581385292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1062942977795899400) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537345173) (lf 89620667170844) (lf 129757136912476) (lf 10537345173)) (node (lf 565315) (lf 1134992876326191132) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 9396019212) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 76971719835660) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361549) (lf 1080971125167358006) (lf 10537361549) (lf 10537361549)) (node (lf 58829174317131) (lf 123158993141804) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930605) (lf 1004413778987139114) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205143287027277828) (lf 3277149) (lf 14093533222) (lf 9740205143287027277828)) (node (lf 1053944578863022218) (lf 1008889889078575120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400341) (lf 963880277192015936) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 134155384815704) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 89619861700624) (lf 8707773037675025088580) (lf 13892706443)) (node (lf 1107989974220161174) (lf 1008906382290108440) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890977949) (lf 9298276023513268551766) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227553884) (lf 1062957271447273480) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893319) (lf 98966985670700) (lf 10268893319) (lf 10268893319)) (node (lf 13490495621) (lf 7896107269240841109532) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 1004400583371014164) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 7748515293456293724172) (lf 3318163) (lf 3318163))) (node (node (lf 778273) (lf 119857706909760) (lf 778273) (lf 778273)) (node (lf 8043708269824413548682) (lf 8855247898978539700270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9298240007368016167116) (lf 11946156082) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162419) (lf 81370840498196) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 945853783786012708) (lf 1204359)) (node (lf 1826959) (lf 963882483530252364) (lf 1826959) (lf 1826959)) (node (lf 130306960629963) (lf 927840484519837748) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911055) (lf 1062957277017636932) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582155) (lf 3260781) (lf 11409227818) (lf 24740152582155)) (node (lf 16174669969) (lf 918813493921579024) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038389123694614) (lf 8043699260418551283784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130775) (lf 891794094777597960) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 783715955561054232) (lf 13288276038) (lf 5570207763)) (node (lf 12550758555) (lf 8855355973274968883224) (lf 12550758555) (lf 12550758555)) (node (lf 778327) (lf 107764957872136) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 6980042760) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 123156980588590) (lf 6107144219) (lf 6107144219)) (node (lf 127008023044231) (lf 900815587817930796) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860044900) (lf 122608700391460) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 990868890010189836) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 720932) (lf 4630618117)) (node (lf 1335331) (lf 123159664943190) (lf 1335331) (lf 1335331)) (node (lf 12322848423038629232654) (lf 1008923976355463220) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8255348851) (lf 1062972121162809418) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720907) (lf 3252619) (lf 9002893911361545863218) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 1008919575892967440) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 1080987069293920328) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 129749620129800) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29138736029715) (lf 1080971123154092056) (lf 111057654448202) (lf 29138736029715)) (node (lf 532543) (lf 9298275989428408090648) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1004384090159480844) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 76968364376076) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1135006073083625524) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745161) (lf 131948912050220) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 122609103093798) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 882786895388786708) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1062942977795899430) (lf 4765048839)) (node (lf 1400875) (lf 1117024662070427760) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 1080987068085960758) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 15838576735) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 3408255) (lf 1098976173398622258) (lf 3154255887)) (node (lf 1482901) (lf 900803493190008856) (lf 1482901) (lf 1482901)) (node (lf 1810525) (lf 1008923978100293710) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 909824986230177800) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 927831143905607708) (lf 134156257230956) (lf 12147990677)) (node (lf 1614019) (lf 1008901984511967260) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 93467883945996) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813397) (lf 900827140340645946) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385855918146) (lf 123159664312364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630630956) (lf 1004418177033715754) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162411) (lf 9002893894868871446548) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033287691) (lf 3514795) (lf 15838576678) (lf 5033287691)) (node (lf 59926403964941) (lf 702640709660016656) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443285653) (lf 1117002666804314176) (lf 16443285653) (lf 16443285653)) (node (lf 16712114357) (lf 1099008066416705644) (lf 16712114357) (lf 16712114357))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 13154189380) (lf 7600842263877932630150)) (node (lf 1499289) (lf 918817891968090136) (lf 1499289) (lf 1499289)) (node (lf 139103053766861) (lf 1117024664016584816) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599029) (lf 108857557303304) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429642899) (lf 112161125400620) (lf 14429642899) (lf 14429642899)) (node (lf 8412634141899923931268) (lf 9298059818845317169180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134156258156740) (lf 12819005460) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457287) (lf 8707745985290935238668) (lf 3457287) (lf 3457287))) (node (node (lf 188431) (lf 918844288233209928) (lf 188431) (lf 188431)) (node (lf 1679437) (lf 7896107279136445759534) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 990896933328093234) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359031) (lf 8707854076080038838292) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p33790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92c1614279849209e21d4c36107510e961b083a487430d841d043a386c20e8a1fcc36307f10fee1b183fa8953149c25444ab8a4e12aa8bfc61722fd137629284dc89b3149426c44db8a4a136a296c5230a5914ae291852a8a63148c298524f8492493a8dbc527236d479612591e4a4fb10942ff47ab918a1eaa93dc157033149e60cf8c448f831f04101527780860dba93ac11f24c1218643f88609007231440152738cd620a445d5271823a4982937c293011e09d2936c7a3117549ae2f485ef0ac503e607c80f5005d0dbe1ab836e8a5f141c2975269a4ca18ea933c229033a072a3dec81f0f79499630a86130ac5230e46288c2a4c71cbc39b8718a4c30d5c021814b245e0dba92fc36506be121a92ec0472335496e29182390eba14ba92cc2390a5d1f9e40887e68567091c15951eb8eb647aa92bc5a324ab01cc929c8950f0f21f43c3525181be0a42927c5c5012e09da926c74d0cc61bd2925c5690b45491e310861d0ac53e36122807b04d114ce3b185329f17491c282924b1f163e342598b1095572aac5ba80a7178544a6894910b076e43aa923d24d249e491c25c8c9d155a02ac5e3524f896e12d45be8bcf01623292926cf8b1f1a12cc5858a6d01562b7a3b4c27f0ed144a61de83b12251492e9229247249312e4658524797262f8c0538ac2a48b12dc25a8cc09f1b2b5c53980a715c53e2e56d8a7b014e2ba27bfcc4b188a229c6274f7b9f163dfc7bd84031f513dfe7c58f8d08023dfa921c3bd0ad20dba7c6c4071f173e347c5840d1ee549063a786f4a47f05ec256523d868e19343288326a22710242029112a47700fc1b85239840a083c0cc5237848a021413443718ade0dc23b4c4110ade16c41ab824500f600fc3b4482990fa20a291ac11f00820b3c8dc9233a362052a3d1c87d0f4548c62bc87130d0d478e1ab840f038e46f48f1922f90561e9640887a4a45b10342078e92889b148c079844ca457182c1a280df051d229e3a786d10baa138437b863111a2234c45343518ea20d42914c5710b62091403d91c904ce46743e55227a40e1d643a4522586c214a429383a8a44706340a547d98c86047433687d905691fde46587f6a44348842eb85d919b148865eb85d517d9487e11b921d81e6045290dd21b0aea15c488c521ba05a15b48175219826e11aa176c34305d9485e3c18822a42b00e41b6521386c2018c07e83a8a42343ec2088f90a41f02341fb520d8a4e180401781a90441482e40987ef91ba1fba904c20b043a04523dac8d30f69481e36d86d90ac5035e2de862481a7034c00a80d6a40b02341fc51fba40644048fd90eea407480c20284031f2d480e89c84111f0d480678884031e0947fe0fd810aa3fb067c26551fb8816100c7ba51ab8a5203f48d551f9811a0fea234c6e108d213628fbcef11e22104474551f5a3ea44042078f96a3eb10342098f74a3e73e4c8ab841121f947c611b8115033202340238127005d47be36b81a5062947b61a386e723d7184c3a451e98a46142429751e780960dfa8f2c65b026e0b028f1c2cd023a05328f0c56b04a5477e2c7805f0719477603891db8f9a1e0e4668782a3b3062403951d790420dba8eac6df0e91474e0f680d4a3a31d6c38c51cf913a1f3a8e6c6f1082617921b4c35706d1472e378866ca393090401e828104a9471e2d785e0a38b06f40a651c386ae0dc28e0c5b104fe17828dfc825113b22fc44e477790521ddc3efc7d304a11dce3b988b90cd91da613487df0ed220841b8483b9076232c3e551bd8ae6010c1b851bb823e05328dcc575059e09528dbc6ab030a12b28dac35d0c82047c23051b3829a46c63e887a191461e828d7c20310d6234c3e051ad80920dfa8d4c16d0d1e064c36091a18f5a21fc463519f8dba13628cdc08b019920f629185328bcf0d8c41e45e38bce14dc2f15193a312065c0b15189824e08840ca8162964b16bc20385e4907b171404b83f889af058c012812702260332093c129024e0882004c0d90202038403580df001246248cd8037233e00d40188fb301a2023404480d703d211d40ab8da72072410481e84d709822c948d58aec8fb31fdc46588b4800f162400387d78b461db68d087d68013037c0708101006e00d48c48fb32326466c01b8009000646a41ff841d207216bc1f1883d0eda1f640039008a357188c22651a98062079c06b51a780ca00ba8bbc24b05ba45da3eec52908991dee3bd87dc906321f4418518da31a1f7a452c72b0c66236c46e88a4a34b232c41d482d8ed220b2003c0070002162412d51a3905a4686465888ca33f10a4822500f8b6216bc807519d91961f7a8cdc039006e409a8ccc17b0441215e3b98856a32f161c1c5488f8eda223a8cac5a30a7a19928c9c03720851fe63b987f8a32320fc45f8854a31f20ec8c6c8cb1131462e46687d8a31300dc0198f468fc31f6446687e0a30f232c3eb47e3917e1f8a8c2c5890b451e5e45687968c0305fc0c1802e8bfb18042a485fc830306040be802ea30705dc0ba802ea303037c086517f8a4a0fa4226517d901223744674353867e0d4a8bdc2d502560b028bcc0a7020d45de0958651058145d61d783bd07723bfa128c24104a10dae1ab836a9e5f45cc8ba8033006e3cba8bad1731d2e00f47405173806a00ec0208e82a2cb45cc7d1840f22c945ce208840d1f3d) (ReplayFast.packedGroup 6 0x2fe260cd309186a312c5b3930d065a309c60c8bb10eae08bc2ec80ab25424bac96b881517f2036407087eb187a0a14311825f05314c369848c3516ce312411a8c4b189e1d3c2ea8c27045e4a8440a8819114622ac31887250dee137c296530b8eba143a984cb6718924c1e28682350a594c16036810ca60703f414c53018dba4bfe0d792b4a5fb055c97bd23925594b8e11980c9243949e6065815d03dd2d9e97b8c4b05422a5c14e8bf901be2d9c613822906762ec40538c490eba042c3ca87b50a5613d493c92e2a5ef0cec6248b6725ee2a5c14d92f117622fe46138c350bb24bee30592d2a5ef2d9c113833b18921d7461392a310361e643dd92f7186a02a48ff92f989be14aa97bc33b18924bd63ae850b0a554bce1e98440a5a71d5c96952f18eba142c94352ef83f64b5a976c7d510554bae06f8261021648ac974c7ef0f254b9e36b83d509954b960758442a5c7137c28581cd015230d2970c5d723e54b7e37484dca52b182494a52dd81c2110c1db8632a5b7037c96b52d9808e033a96bc35325ab4a6c08542bb8dc606c415d8326a5a74a8c968d2890c614b3e37b92cd8f7a2362965c2811ebd4b260d286d7062d3d867b0828121554b1e33a8718a58b082410b8198a3ff47fc0e652c3a5360d4a960c16d03254afe0d784daa57b084408a52bb833e139495cc6d109954ade11a85090a594ad61f484daa5671c4c24552b18ae20a048e492afa39e1792956c23102ae07ba955c3e923554aa611a850d0a614a9e2828530a54b06e437484da8c6b1cfc257462f8c6a1c7c31752a384524a863ab8352a53f08ec41e529d86e610d294dc7991035143e2879280a5330d4c14392978fda206294ac0e108814a4e4558632a52306740e6528f811a0352946c6dd09b54a2e38d8352a51320744585287847614c2942c23b0a5d4a0e05885d9050d1ea63da87a8a50308d429852518f5a206a921c1ed0a6148ee28481eea3e347c408652358c220a423dcc7970f7148a642b8826a447222c3b852158da213228fec08f012e1f723dfc7750f7d47d61018884a3e7042c31891f18f3622c28f5c23124f5478e061802ea3c3185c31d51d7871e12ba8e6c6d11165472e070810ca373097c18b51a9826e196c161519791461bea8cac6f50ada1bda8c0c36323e145e62b991d689af011c26b51138ace46523ecc2470fb1239e25b91a891cb00d491148e38ada472a470c56d2399237e8fa91f291bb089c8bc452f8a4614ba46dc40b2225234e208923a91a300e492146db8db647aa466c34524a10d4619f83509197090491a437186ae0dc2462c281245122fe1ab92149173010c8f148b38a3a47f2456c359232d21fe02091b890fb09048f0486f8d3a1b22127c241049d0a3e1a2828e84d309141344267848a099a1f3c35b07cd207e1179180871b0d641c642ef86860bba12ec24304b9096e121825a84b3090c12c4291868a0a421f1c35b07c5094e120825284ab090412a42b5848e0ad21a7c33f069d0d3619f834c86db0d5c1b6445f86ba117a1c5c3590715116e1ae845a88bb0d7422e44c78a3a131a265c51d0995110629084408f3b207c3ce481d903e2072403c81f100d1ebe40f87ae8f37207c3cd420390fe080a3ddc87f0f75211643f8844909f21fc427483790fe21ba3ccc87f0f31204643f88368f5b21fc3d64011902200423eac8110fa91e4640887908f1320443c4477590fa1dd243cc87d10f11e3e43e878e90b321f442c4779915a1de2455c8ad11552136456884c8fe722b43f947ed915a1fb23fec8c50ff9217e462885e906b231441a464991a61922092c8d30249228e46988d090d7234c435480b91a6202a3f5c8d30fd5220646e88808efb23743be486991ba21a242ec8dd10b9211e46e88469013237440447ff91ba1ffa445c8a3117121de451887690cf228c43341a7917e069a43ac8bf10e920fe45f883e8f1722fc3c54865919a21923e2c8cb0f891d9e465876690a7232c429472b91c61caa444c8e70e55221e46f872a910b2394395488391c21caa440c8db0e55192645986488a8b221c2a247c9910a15123e3c8830a891f1644085448f87222c2a247bf91121512101c7c704051ec63e282028f3b1f24101477f8f86080a3bec7bf0405069e3d881a6824b1e7409240618efa01823bcc77f00c100463bc80108eeb1dd400847718ee200423b7c76f00211dae3b580108ecf1d9c008431586820c5218bc341062d133628e84cc8993147426444978a3e125a24dc51f0935127e28f849e8933147c24c449d8a3e127221fc521087d110e290844287c30d6c1f043e586b60f921efc35b07bd11861ae8460a4df0924937519f8a4a467a299c5230a6549662919258a47f149c91f52378b6648da907c363241d486632d9218a3f30d8c8fc51bd86ae46f28e4c571239149fe11a91e8a3df0d048f7520586c648128efc35923bd479e1af91e6a35b0d7c8d644698a4a11a214cc34b05311146294845084e309241384275849209d2139c24904e50dfe1af837e89ab149426a43fd86c60ff21fbc36307ed0fd61b183f4a2f7092c8bd444b8a52112a224c5290891113e294844e85ef0d2417b4327868e0c9a13bc24904ed0af612582bc8583092c160446b86ca11aa1d3c361074d12c629384b0895f149c25744ad8a4e12b2162c24b05890afe12582be8587)) (q (ReplayFast.packedGroup 6 0x214c3e2882908c216c42d991c3097e39f472083ff281551ae211940aa8d30a0412854678b622382a32c4c107c9518e163887ca8c3473c2f0545f8bc250cc450545d81761394592545b86960a8aa2cc07128af494c2d04d1f8ae200dc1284d079a0e00e40198d4e9a0f347c01f8d06a8ab161c2d05425808250946865453823e052aa28c25325da0db2a27c1e701a9513690b836ea89700e41b7921700e120be3b9882ea8931e240394e1d8aa217fa6d7c787288136766d7856b0ad236726d7ce1d0aee36baa23c5470aa217eaa22c1230ecd46860b6914323420642a21c5b92409510602b8072a87f156434353d783124f5aa1ecdaf0596380aa1dc04528734ca41295437868e0d2471193e31bd950d603d80b6a8671f541285431a6520942a17c5c5012e09e2a16c037059621f2a15d3c911c54d169a285a2a8534c342d054278b621f12a11d4231999509601b80351ad5508e66b84b716394dde3ff9376a8430f3c8f3541f823a0b34a09926d11c9504e2b382cd28250e361c6853d08bd507642b882ea61f15ac987887ca837159c2d18893111619942708cfaa83312dc5605417a3b6094291bc315246d505629080eb040538c62048e30a363047416491b0a827190c9ff4b15831a2c52a08c5751cf5503e3e587d30ece1e8c050814ca81b1dd43e9540b8b7247e2a04c7d504a5501e99781caa80b01f43e9878f0175500e04285b307c9500638a8336a7ff1adc33553fd837a4fd29fdc88b0ccd4fe61a3834927ef04dc32d82c4a7eb1bac19b53f38ee61f429f8c89d0bbd1e2e3c580b6a7df10a41bf53ed8dd617da9f5c34706964f629f4c34706962ec29f3c14b24da19aa9f2c1e706614f8e32882bea7c301ec05d478b8f161f3a9efc3bb06dd4f761a38332a7b71adc28753d9811609c28d8c14b236221f29ebc6af06194f561db858700ae0e329e9c04102964f468d88252a79f01149cb53cd8c8e048c22f53cb84aa19ac9e4c88b0fa14f1e3898332a78b182c318539b896e4e6a9e1c3410da622029e0c75725af08bc96b53bf903a22229dec0450eee0da2989c65926254eee36986f6a77315f48d653b78cea1a0492353b58e5e12ba9d9c23b0a654ec610487dca62b03ac98a53af82f606629d6c0732757476c129436b80aa00e4039921706d5469e1108131234d4ea60dc86e909b14e9e07680ef005d4e9628492818ec24a029d1c19d0da60c529d0c6a905ed4e7e3b0883ca73b0dcc24442ef8d3205cc177539b82da1a3c24d53998faa1f0a9cbc57706dd4e46098802ea4434e449108be8a72b2024613539382d61a441775391a44234042ed8cd4a493491459b8b1109662cb2922d245249233ca9c7cbeb179612e4572538d830a12c28a1c68f0d7943d67bd88db21ea10448a14131826a04c4110538b8bb217545f953898bb22cf29c3c463095145968b29108a70b08b41a853838ea21b442709308a6430d1c0d68220872703ec30b8392a4f708cc06480ef022949e60369320a3c708c48f1927a8353144c93c81a9005d4cee13a861b26754e0631180fd089d4d660b99358a5930984964537f83be049a9bec31706a6202c40a537b81164de29a0d34106d94a5e94b8284a6f316ec13a53018dae069440483168fdb13fc98047e984c20a143f487ed0fde2064147871f06a548ae117922b0eae1fbc9bbc81306a54d3e18b934f03994c96113874f01524c928ffc2270f321eec8ff537582e61a64101880505d94dce0a88159005d4c7e98f810aa6e3118c2565363a6c606cc15e536f8af21a1a9b6c05504b94dae0368192a6c747949b182bea6d3170c13b5367828208940e553658da21bda9b1c65909b106a60d4815303dd4d8615391ee900f05cc403535f82560af29aec185095d201e28f83410d320a9c176880711114c9e1159326a6b71cdc26c51e38a26083c0bb8175255a49e48f153598d320bb21f8c3f1036e136a9abc01f02c54d4e1f493528f531ea40e44c198e9e089c2eb80a723e5212e60c884aa6ab1e7442853538e5a1cc426d82110fb94d4696681cca69f1eec40752cf833a1b4c96781cc8eff1eac3bf534d80aa16243df534b808e03329a4c31709964d1e41b880ea68b223c3e341a183420c529a1c79110554d062d1933f911e208a5fcc23517f14cf63d5881706a54cee2e287dca673164c1d352b58dba4ad2248c837033e1b44101849109914cde11d8c48a66b0a842fe43938726113a8f4c2350ec647a2999c2350a1a2fe2998c353039a4cbe3dd881aa65b0384085532b8a2210d2994d2ed06dd4c9e30480e123e54c962ea8c44a6471954356520d818a48323fcc16902ce0acc3fc8770a64305ac0c9531f8f2e1ec2424c86b10914c763c888a0a6371d447bf4847908e110298cc6a30e914c5e1ea93158c221102989c6550e914c46308828ea61f168c986c88f0f99466601f80ba989f1d9c3e5825498931d742974c4581be182c8f94c3581be042a613c19d0da60c5a5fcc7630a612ec62dd82728a1f2fe4150850e96cf149c8cc4a978ea24c22287ca9717f22d9c6248763046a309c11785310a1e137c28684f7189e30d462287510da22ec42ed930986a61bdc975c8a310293dfe11780ab25ad312e1308316987b0dcc1e84c1990be12725fccb6718924c2c5b38c49046a14b460c8a97261230d45b38c49189613dc7bf860b0536) (ReplayFast.packedGroup 6 0x15d403082cd04f605c4790946d28263ca20b8c5bb1da101863f18eb90aea0b3c03081710e5615442d4864106f60ddc018801306ba216c45e87c308be19ac24683a70fca0e241c3838504a6503c64d861b08911f961bb80130aa212341d38f010b763b3413d8eff096e232a3f1c0311d7215d4167940884af01f4204946482e309041228ebf0b763aba030c72b0ab215441bd8377002e004c229806102e2090475b8eaf1d62102c18c82c51d7646dc3f28a1c82e315b42d4864106ba095c0b887c484af01842ac80170f961de47578eb10632095a3bcc28110fd05c603080310e561544320837b06ee004c1ae885308c2117c24683a702e21de43b383891d6a3b3477d8edd059e374c18c840b18ca12d4785477980fa3adc76f8ecf1df60b3ca548319070a028463241718a3a46941a091ef0dae0694407883702e21d9c03e8eb709960b3c0e394a882e305c41c48eb51df60b3ca548de3038603a41014061806215b42d4864106ba091413f877900c21f123bcc27f00f60914018856d0ab216a43208377002e004c3e5887f0fc63ac2030c07b048a46747c6806104cd1cae2ac85a90c820ddc0258031002e004c2dc85c50ef21cac74b8ebf1d5e047c2b6827f048a01ec3f1c7e31f1a0c3c12bc2d3058501861ae88530ece118422f817101ce095c1c491ef10160182395c779054a004c00b803100960ddca5985c50b7216a4320835d048215d439594b9023e04843e587d11a1e342c7548e99233a1f144458281118a3e34336866b0c1e1b4c3a6868d110e202c18a477980963ab43958123023e3a6a395c5750026005c018804b06ee52cc32085b90b8a52e43e8888b0cd619b43a682410b520d743e587c510a61544230845f0a3a123436883a71dae1a5c766848f1da91a5e34b824100f623143b383450c1e05c4073825707121de43954ed79dae3c0403d83890ecd52e68e48255296b09ec76b4ead802600c402583770b8a16e42a885a90c820d7474b8ebf1d5e047c2b6827f048a01ec3f182671d761f9422f885b10ae00442a282571d591f96246848f29691f8e2a885a906ba1f943f188590eea1f2422f848d071252d2a59d4b3296f52dc16582cd1d2d52de74d82cf1d6152ce16385c50b7215642a8864106ba0b0c18794b31d2e3afc757811f048a01ec70487e510b21dd4756845f00be1234a5ac3a71d6952ce2e285b9059e15d47548e99050252c6704919d0f960942a57c54308c11f7e14087a18f1e1f7a3c6c7a10f1952b62ac8276a9570c6492754a9a3664722a53c3a71d3d529642c87faa9471d7c36494a18e7e18eaa4fc31904ed527638b9498a9371b7426a54998b7617faa4bc5bb0bf552562b58250a92716e41fc548f8b8a0fea986d30d04a1521603e840b016d4ff62c4805504b54e3618c82c2a4670cb41614de380fa16bc6f14e2385a60b0c18783191c123a6270fc587076e015c1c54e098b6209fc7c64e058b124db26ffc587076e168a6f6d41d08b9378e20583e29ba748cc8e44dcf8d564e326c9c3d10741362602282549aff00f401b8e889af348a48e14d75a3161f326b8ce4b077239626a7c577008a094a69ecda31a9e15dc022833d1ae2352c69e811d059235d46b393d11af135d632182c9023a523a6b8cda31a9e0cf46b894911aea35fc6fa94911b11363ea3e86bc9ae335fc6b88d751bea3626731811d292935d66c98d75059e38226b8d3eb05c252146f68d711b1e0b247024d718aee01146c491c310561f546e78d7104fa52226e7c2c91bc6373a6c4cd891ba60b246ff4ded8aee011412987d30f4620a48e18d891af204746e78e051bc709f46ff4d899b1210346c74dd384fa10346f14d7985c20d1c1a4814d029606f40c494989a9f368c19e8347069237b46a78d7900820b2408e93eb1ba6524ca4b8e1f04fa09543e987a3029a052c0de818927fa388c1709499866a19ec18653fd80820cf46f6811d0592353c9f58dd304fa095432193fca92f047416494911c465256321948ea9230d1ca485493868e15d42b88e231c3e524617093c6a91f01042ba93fd04a552361a8877d1025522e1149330a7fb0d1c3e987d10f46222c0a693fd0cd9364e16582c91b25520e0919482a91315dc02282509bff15dc0228dff081a521e3bb91c2a90b0d1c0f687150669520e3238460a9030634039547f8b7217faa3ec81d119151ee445889ea8f31d54a3bc6bd119251d640e8352a8e71d541a954718982118219ec33d1b451e7e3b3879ea8df0ffc8de5437a30e096a19ec2a5067a15dc2ba943705ae388a9fcc017004a03422f0c5b10bc1391600e80d09bd3005c01280d4867b38447208de9008a4fe46bf946f1c8a0b3c12987cb10a6047c19e86410a3e117aa37d46f1cc50cf6167833ca8df0d1c1a4865105ae0afa19ec2530c82047c1ae8dc304860cf43e587d30fa2214c3d1888b08be11848dd814b0cd619b425b868f02da1b44272819f044a1d3436088e7118e015441b82030ece01fc2654e41868e0d24720546da81222f2a05c54b0ab217fa73ec5d523e539be02a80729bd30d1c1a48de91c830b549af4de99afe38446f4804510fa1f4c414835711a2349a6f4ce11008a370c2c493f9068e0d241a582c7059e0af415f8117004a18f42ac865104f2359c6f48e6f1c82094413e83331cfa1c5c2444e4186ae370c12187cb0fa6))) (q (q (ReplayFast.packedGroup 6 0x38b26d6c30f1f1a09ec6d647779cba11fc23b8e791ba238d42d987771c2e130412b884310821f9c42b94831bde0b741878f8d04f6367a3bbc5b3081215a401f91c31042469412b8da904f61dda16ec65102560b741614dd19baa375c6ef8de11bca15a401f840509820ee49f688211056208c41291a510a61e44447889d04ae520ca53853b1ba2379c32882dd24621abc9254e7988ee11fc04d85230a4a52742198e792966385c7068e1b0982236c66854b39cba52cc6d6835711a60a043bb54b386ae234c412889d10561e4441091a5082200fc72e8565294e38e41dc94b3277a3682a59c2811b41529e03e85af04ae0f94a2e82811b51517603e945c9cf3026c21985230a4a38fc73c8e6d1c4210142608cd0a93b11fca4e4777807a15ac3bb549d813615e4389842f293136262bb8d889107230c441548780be163c1c5477190ae1dc2a33c76f107e378aa32c27f27c1506620185af10aa215c41f882707ca000c1b8540f8b5e101c26083dea81351243e153ff8ee6209a70ec5471c394fb620291c2a7a30dcc2598cb6a72b09fca3353318a4a14a404b85c507f94c9e32882c2a6230074066530981ca03a43b352efa5d61bca95ec319066505169e88144a527149c2928d0ea4db149c292852907420e8c2a8801d07f9491618c8330a46f0114a43522f85ee0c328eac40f23853bee936866c9dbf2b6459884e516713b5e07593109dab343c2444ecfa45e051a766c4bd1d9321944114eb7823e19043df4ea183d2034a6b1c7570c1208bc697cc6506a5326e3ab834e98cb4a4c40c48cfa5d61bd242ed41700ed216635785230a4e49120c7cd630ad221746ae885918ca063c1b746b990561e2435c418f8b9220ac411888f0f1220848c3818e8d73326ca20418f9a12358c35c8d450b12015412d85a100e601c406f860b031e47ca42ccd2f1d42358c42e8569119e2254414836907fe287442c847d1abd3a866ae8d631ad21adc7504eb18a4e149431e86411ab63ab6096846a9d430d5c4678895105223446844d2f9aba358c42e85691a7e010c1b78823111e34bc6b486b7119d34be69f8d631a5e1abc021885d0ad20dbc411888f119d3a7e2ce86270bf134be69f804310ba15a41b78823111e34bc4674e2385923532697cd3f008621742b4836f10561e941708d5d1a7e34bc71192310ca235341648d429c47148c293814b1c3f12dc61f4d2f8a4e149408b811f023a356c6a6865b08d5343e1b292189a170b3c1294c9b9046223c4158789104220b42c38e1f00ae1684993807098cb01146a14a1d8a4a14a4473c5b907e9233e2b48d450b12168c42ec3bd1a112166200840f1aa51fee27380a9044e1d3c97793308fcb1a3c0b6875506a6205c3d5885f1186064c24e83b70d811cae3a884cb8da24c22226c75b23a90e1699f85a082e3081495e403180623ae2030d419158d016e2b393fe80633c4c3208031048215d40b88385059e1134152806100b609ec43f87cb0fa61f448ce88530f46222c23091bb0cda19ac0df81c70e9a1b4437b88d7119e20dc40492370995018616785750c8200c48e487d30fa2222c33587e31e15016e01881711e2615d41c282cf048219041ae806110fe232c3e587d30fa2214c3d1888b08c2117c8dd866d0cd614740b681c3037e071c3a686d10fc61a3c37b88d511ae217c41b849d099601f43ba805b1a5e080a030c44d006205c47898385059e0184320837b06ee0df400a87e50e56527c76a47e58aea1f4c45d866d0dd617fca4f94b88e5719043d188590fc646ec0a5845f037a02c425a8aab194a328434bc23b273d113601881711e2615d41c282cf00c219041bd837706fa012c00a801308a61a5c140827b0e561fec242866b0fca22d445d87f710a61e8c15a846108be46ec0a5830f097e123424781bd016212d413b83fb1d9a2aac65083a70b2211341d147fb8aea0b3c3208453090a1f8c3e987fb117619b437587e50bfe0ad4a5c830f04ed1f96775949d1d911f8e3d18859029612dc22f472b9dca3b5413b830f056a1fdc45a866d0dd617fc7904697806215d416782410c8221fc46587cb0fa61f448c387f710a61e8c445846108be46ec336866b0a3a05b40e181bf0da21d3434784b71dca0ad4159834103261e9c3ff880910ba1df444082ef184e1274145858b0713017c12d43859e2615d4030864106f60df40258031002a0e14a5b838904aa1f44445866b1d4a1adc7534389850209ec7548e990bf60e1e14e8274870b00540258061070a05c478985750c820dec1bb837d0062005c00982510f961f443e6919d10a6222c447845f091a3a942478e9f074e154c2c08e231d4e3aa435b859f0cca189c9f64171809605c21c2c27b293e3a62030c04b00c205c608f8ea280c33c4c39585590c820ddc0258031002e004c0308e971d4209042ba807d070a1f2c0b882c7296e0b0c18c8e9904f609421c2c5510b520d7442987c50ece117c2468389294d05c68e482551d5209ec2dd8e9880c33ae47898061059a091c2d4864100620d742ba8171239252a46e987cb0fa2070c3fb88530f8a222c15a82b308c2117c336866b0dae05cc28e86ef096e064c34b93950f4d05c6789857500c20b3412385a90c8200c41ae817110fe232c3e587d30fa2214c3e287a31116117c8dd866d0cd61f940e1874d0b0e239a0b8c0311e26) (ReplayFast.packedGroup 6 0x39742d1889311160bfc8bd863d03ce19943758e729abf15ac6a28d5d1a121adc92b418f9b060b546c194bf2966360c19c8e5d0e66148c3a08525031e35446af8eb10d92357435b8d9328363742a60c2d5297f04aca5ec0472977079c0b1459da9660ce472e8d431b6a36b42ce937b0512365c6d685671b56345435b94b980aa168c3b6825a8b3b1494a358da11b3216cc1228567252636a4320835d0f8a208444688b51b56345435b88d10b3a19946cf86270dd610a42fe5343811609d26afcd8306724d0c6af54b39b060ce4a2e94630e26529e0f38e72a4af00dc02a9256a75b00dc02a93ac9c3f387c579549d891e33baa31c18f1aa1517623f8d82a7df15ec02493eea8670a7c06854278a4a14a420e920ea7a336146878d76a6ab1adc6624d539a924cc46a95343831e11ec6a8533f848a1594a13524b85820c9a90cd33d032138fe71f84c11cd938ee0af80d286730ce46d34e2d8b12372270dc6f10cc92286320866a867338b419c8e608fbf00940b143399b06486419c8e2d0fbe4cc46f38e5d1142104c2088e5508f63852450c5b1007a15ac29185251c761f4c3e7878f105222749f08e1b0bca06f470a86eb0a3222823efd21906724cc47168de7007a39742b583ff249606f43ef524b87fe486419c93311c5a379c01e8e5d0ad6492c3efc7df27c1492e19c8e2d24964862450c03d0ad63954450939508fe399a925ce5d24961444739524b87fe16c49988de70ad64cfc2f2924b1ca94cfe01e856b1141492e291852509ca2f9290cd2190671228645087d528d148669988ddc9d3f0a641514e3b807a15aca344de7850209ec6f34e2d86724cc4716827b1bb938b619c8a1d08360ffc01e8e5d0ad638ec4158e2c9c7700f472e856b286538de09581629bab048c15a4d23a67e0dba19cc3391b063a7c71d8d23243211ec6d38dd50b5e38dc72e856508e20904a34835b0f961f4c41493ed1c2e38943bb86410f89486619c8ead88fa360a691ce371a46368273fc3bd117d348e72e8471292a1f4c414847b1a4537566ea80331a6d375672e8dd510561f54a4a8db09bab397423d8e210ad237526e5c0551b9538ee74f83391b063ab42388e3703d611f423d8e6d1cfe190472e8e211c7636c413d8de71baa20ac41387d51116518c73f8e7306621bac18c866d0596381a756c2811b4d38de23d8e369d3f360c73c83389c6f00f471b4e7983d61c5c739c2df067539ae163833a9c7715ac2b48d9e9c6f00fc6cf4e2f8b7609da716ce151c370db4700c3b91c9d37962d987c49bab4fb471a4dad8b12365a691ce371c1a348c1ae88d09a5b4d0c1b648438ece11643e243db8d6e4d1219ccd83067239541ed8e351086102472e87330e821b2472784750a4636b42608d2d1b2637461b98cd69a5b0efc6964dad8a46149467d48439caa0ce41ed8e35081211d472e88430a46149c2928e771ce2130467693d119a1364e2918cc09b2316246df47a78f4e064a6c5d355088135ce427844099a715a41de85a28eef16246dd477186b61e44091877087b70ce41ed8e0d1cba01f41ad8d21006636ec70c83bf1c4a1adc2b385270a4a090c2c480550b46223444991870ece222c702848106ca48645928def0c7a0aa433543db8e820ce439986c91caa39741ed877710871adc7274777807e15a48ea8823111e334c3bb43db9cba0f6c2c48dcc87b7397473b83b9007e15a48ea8821234a390c421882d06ae149c2928481164a154c6b983652432382c12387c51b9a0e042918525290e0f6c1e68cb69ae7149c2948d931c5d334e2b4853d0b123734240803f0a4e14941b2921923aa209c445866b1b720b2c6cb4777881e00fc2b483570136149c29287771c86475441091a5108612041b292191c16091c3e28d73085e334a6b9c5230a520f6c6744b258a4e149475648438a4e14942a1863d04ae3ab47384777807e15a48ea882711161ddc24047e782560b0a3bbc5690a4e14941b29219025a11ac31e85590a96199433586eb0de21f9c1658e070eee37f23f3c5691b6236ac3bbc3b91d3d117e2dd85f88673026c72e820d042a117c6c58d7d03de1ddc6c887e710862c942398d7b0ad200fc8ea833910412c966c58d850982148c2928be4908710241638b2510a635b42b5803d10861f4c41491c31af611cc16d8d850f2235da592c2c70f9635b4421c56b007a09523f3c45f1b1635f404d820d042a07bc3bb8d911cba1f9c3e58843058e35b401e887c9087362c04d820d042a07bc3bb8d910e260cea3f3c8530af2026c106821503de35f46c5871306720b6c6b68d7704f635cca4c842f08e636143c8c4c129050ce63898853234a102419c87911b0a130412b94830b6635dc18c8d728f231c4c2bc873b0a4e08542928365243211cc32783271af6361c91882490b7615a401f91c307721abc2b185f910461604313888f0b391dde03e84091cba15942d787771b0a11cc6bd803f238620844158825234a1e4444e83e5164a51723bbc5af1cba130412b8843108246943f388571132520c6bb8dad1ae61ddc592c2811ad91dde2b28b250dd60c643bb4dad9cba159413f8e09164a0c3c375877785b60cd222fce5d08fe11dc73c8dd100f609143bb8e731cd638ec70d835d0b6615a401f840523862084415919d10a636b416e8e010246191c22f80110f8a123c0278581244a)) (q (ReplayFast.packedGroup 6 0x4eac0375555808a470a093c127030d554e64c862d18a9217601b885c8eff1dfc0c8555182660882aa7c3b321d9465e8cb881497c712d45f15437a86e1f2a408c811115d55360458ed0a7e34fc43e743898b1e0e22aa5c207095d5526103883caa8f0ed48905527aa4e2faaaa2cfc3059241927fbcff70592436aa98c1332a61550e8b48fa10822442aaa0c86b102954f601e87a12869000e01e87a1000552de75482c91dd54d460cf935126c93aaea5b8eab05923bb20e8d53d1d4d073e0e781f103a154fe0208250aa7b0b24774553b823a2392a9cc1ed067554de26f8434aa6b0ca406a538d85b64e32a92c0892a4954ce2eb85d9194d13fe27f8718aa1f06e4193545da42e01da35cc6b928b94dde02a950ea2eb16249fe8ec18eda1682463d4b71d8123063aa822d26ed1eb61a9947d0d811dbe78f91751de5020e331874d01c2148411586bd118e23043d6884f04064f0c44081910326110408d80830da205040a18069034f069c3b7553186360b0a3dbc7fd0f6d54be27c8463090154b63d58803118653840c882cd0d7954ae340833aaa531a440b591f4a623004c9885527896e2f7aa92c1d70199548e20188beaa23011ca8847e18fc2096a418c7db1062477aa90c40b08814b0625b92c0aa3f02240eb80d4a6ef4ddc9c9462d8ea618b2a8ec0351d652ece5d985d5174d546e0f6848aaa3306440fc81c8aa2f04ac160551583da034aa89d25300e154460f38163004a033205ec13108d502e634886c0800702f400180b8aa1f00e4038950da42e22fa441c8830d8118b6348862d0d82542e46188a8aa1320a473f5507811603423b8c07d0ee11e7e3cf814c9f5f44648a284051f5d541609782c0aa0700e41de805527fa54066c98070a9ff190ca7ec11d056953ee1c2836c8177053400780baa93f0474a4f54a991821af28bcc35722f11dc61238770a6eb00f4a544dd3807a374a8d0c4b723414b6e28f9374a41708bc9054e1b8ada386a6dfc5691b7d1f9625987e4a36301048d85279845649e2921c23524851f6611792da87630b343ec43af87620ebaa34c03d28d116762bc859ca7db00fc9f6545d8ad25172226c34708991de61208778a3ab00fc8ea5415868a505298bc0eb262d4b9e0d292e6a9f308bc61a54f18aee53c2a73c27f29cd53de01b94949aff01146bf54f58a0a14b2a79c22906a14ad627f92b4a5ff140497f48d386ae234a468c35711a121fe120887ea9e301141b654ef84960924a76c33329d70ceca74c1ad064d39fe2b48e7ea51f012420e928ea9cf01ec2d88266a9cb15cc9ef54e3899e0fea9aec6ab26b9538634882eca24f13dc5fc5125835e136288dd127224a130488d54df80ca0e8aa6ec20f040e07baa6dc5bd07f953660318220887f038421f520b869a482c46654d7846603bc1104eef9dde535c1d883b721fd535e1d78ef09ddf535c1d78eeea9af0ec487454d5823a36f2a69c58904b5439687294d185920b3c86a50e59fe20b2c7e85003a00643941678fd4a0070b2c164900287630ef41d89120875f3c3c1d78efca99f4c4c1614931845a0642497c92f1262158aa66c229045e08b453354cb880213043c884ed299321d442a54c7854e0b4296ec60901c2206c40c8799109e22ac96e810ca98b3fac82082cf22b1186e30d856287d313cc1f493530a62081410484db0e721f72a61c0e10c12110a13bc08b04ed52ee39887390e3152be3ac86c8a52308a4948549f8c860acaa38c2cf059a366aa2ec3af24ed50e623c8e54a837047ca3853db85ae0b0292bc11f023a37ea8d9c5270a4a3ac6327846a9c5b19443434dbd808246cc1294db783ce49726a4d33104fa352268ec2c91a3936b62bc85bb0b39095e26094af04ad364623786c89abf009400b80cc9a8b13945c84d0b86e603423bbd42904a5167638985f88a83079c9a5453f8082342a1edc5891a2e16742c4853f1b720f6c1648dac8a7f16742c483db0a7e37341678dac8a7f19442c485872526371c1ed811f1c5a063401a859d058e14fc2a085811b7a48946af8777009e007c3c08d450ece0b0c03d83191b6d1dde2c492931b8e047c716818d006a1674163853f0a8216049128d5f009e007c3c087890ece0b0c415831911a236dc3bb8085284e36421edc5890b0e16041ed459d8b12372492b85891d62373435b859d0e821ccc36483050a462cda92bd2570b123ac46e6859d05be360a92bc58924ad3ac62c48eb127b6495ca2e54098cf60cea9edceb11b5a162468b83bf0a6a00dc12987d30f461e1c039800d28ba01040a55257831a345a758c7770a6a36fc6d64deb904a374644e85dc9b7f01141dc94389abf149c29483a1244a0eac02780728b3b197c2c487330e821b249ed8dc887b7360c19c83db1a89063e19c8e5d031e16246a28e5d031e16242c385811b060f6e2938529008e079c6de83a1244a007461e80d4831f39742ce8d8305aa04aca598339031e35a40238dcd29761494a358e43252639c41ae856b0482062469d803700aa01cc3c0918704b6381414482e722f64dec31e8de51bd5063e2ce8d83067239740c781891abe0f6c2dd808b293d364e8c3878087b71494a358e5d0ad609049498d931b8e36fc6db8dc906ba19042d983da9b271494a3581891cba15ac12092931b261adc6f08e391cd234c41ad85b30c8200dc02a94089b27) (q (ReplayFast.packedGroup 6 0x522a225d3910d0a0cbc195829b026a1ce4398871909be112c27d832f2bae0cac64a8c6316e632245fd8bbd033e1b5c0588261269d112e3988739026a1c6426f829b054213ecb0988191156204c404881b106e1eec301844b182258446378bd717ca2edc36b9291081622ca637c5d919a231a49648c06982333e46378be9259230429f9c22d25414e46398929ea50b006401380d4a287166c31950a98e7e1644ac295d898cf08b45884c558b36453a628d1870f9621f2143c56b050d2db64ea8a3712d228a44f58a4b0d22138c4354b6b8aee4ef2492c4af2491247e2bd83d0826b04d4150830705f20c1448f92f1124a1c5c34282df2b2d2496492893399321a0c5814925993217243018c9718aa18b463d491f8b6a172430185fb0af64a141e88c991606554c341c4b918f504d61978305026919de2c4930e826b04d4942829b05420c1c2e48c1319fe4bec5cc463f8eaa1a44a3b4135826a30f4341444b96da2e545a892c916bd04d63aa92852c160d4c94286830bea204c40481350d0a144419586af271e492414d82a1089616d439f82d305be19dc242848b08c610a4b0a84af0b22158caf6891f124a4b24499413585f204d2312c0c1018e0602143c27b2a7904d662882a1250a582c341829b102e230c22586eb058e583c5b5832b05be42a409a8f91038e3fa209ac8150fd6205c46188130eaa0cfc2da85c90c06026c21480c10222044c06382872bd604d4633851f0d1e450c3d688810ace21f431f93f2826b1d1c3a2873f0c024e4411084ad0b2204d431295f3005d42a6ac48a0698a30a8494288171186206cb0787bb0d060a6c2da8511065609cc62890a904f64132b0ac207042e0452ac4c75514a656244e95613ac160d32b08c7570c6131ae6348261180d1a0e2da82a10bf615ec341871705be122a24bc68f092d319e5ef8c0d18d609841424c518eaa2dac9488c5118ce56246374b6b8eaa2dac5bc9589172d583e3aa8bb5179656245f452858e624a12b06c36106be0f22b05c22d04522b62b04c137090d581e368819f09ca1322aa8c73903625544193560584721cc441e5197a32e569a6c7c6911b1e569a87bc2c10abe460a87ac20f042e02648c14f7b9f4a102c8a048db9ef643d446d8413081e43da6b9cd731035465e2739196810712dc347816d0105575602f825ca2fb12dcaea4c27a2fa309ab01c4e11091580627b92beabff038406f8c088e3b1c7492455fd833e522aafdd47d228557e611c92a6950308b41128a80aa97552c41e55f78d221eb2afac2050a6157ce07d86010736019aa8cc22502825462a0bd41700e504b60968480abe346a416e84829bab190c6ea52c78e721cc496355518e8e1d140979550abdf505440d55ed8972281aaf5c04500823f62225c361089557a667f8b35096e33c2af3c5910751566632882c088970d8cacc80f3089557963aa8c968f5b1d543d655e388ce12b2af0cf0b223e0edc8a74ff79fee413aaefd10f059642ea13cc5bf04f1577678590fb077a453aaedd35d249157662c883a0ab9b151cae651a18eaa08b48d05571aae22c7262bc16d02d6315a38ed5830e39575e581822516e557560b69586ab6b1944ada485d8ae22172ae9d5cf14b157463aa87571989573e52084b31411554e64b8c7b0b36554aae6c5490c49572e27384e519a1572634094baab8f08a4ad3932f03914e463a387450e7e019c2588365272156662aa95989f5f17547d755c58112021c11055c380920332ae0c13306360af2894c06307491276347838322521272adfc5bf04e956f61539358ab77024c11055b986ca0d7c24055b78026007406a55b58cb6121aad9c1850cb60bda91ed23d0d0d45f68be93baab63067c10146bfaa161afaad7c5bf04e51dee3bd88bc90c3218440d4b2f89662cba61bc5d70bb230daa96c16b0d2254b2ad6d3172b57213c40d55a980420e92ad3c22906a556962a985590c4921ae29092e70dae21aaad1c20709595686288871885731ce439f82b92b2b565417b559fa70a198c6c7559d88ca12b2acdc20f233d56662ad8624ab2f0dcc2455595841e0c9aac9c04702c556462da85f890d721ac443558f8b6a17ea30dc61f0c35563640b87fd05a1562e00d802901a9561e11695868cef1ce439f84650cee1972ac4c59b0171561e0a09218ab0b12b425481830749560e1b283610951196e12583650cb6158a4c6c989131a158a0ecc1d901a91b0e34c81730e721cfc42f88030d8556061669020aaff2fac2598bdeaafb0c643d4471d8c0212ba361c49b26b2114c152865c8d7f1b0c38e86beaaf711942545579847214caabbc3191d5555d62098f78aae7023c13a5571994212e466b4849a5ce212498b444381d605cc22152cd8da2067c37a92cd039555be3a6822d232e0d423e0c80b0f81110e1c18699088555b608f8dbcaad7140c95f556981522d1aab3c025003e03faab2d0a3077a423aab0c7310e7e1b22801c42b0bf91ea680187a92ac24162755d0e5208e3ecc166901c918f3aac463462d8b3618b2ab1ce8b1f2a0ef47ba5561859a0b3c811483190620e22aafcebd05963ba2425c20509b1110e4258442aabb1414295555b82d653823b5c7830ed506460a08190aab31a3c24e47a9a0063eda0c8c2250f520642aabc4f509b544a60ff84428edf44a43b753ab9d72409c1de904280df) (ReplayFast.packedGroup 6 0x49c11056cf8aba153c2ff50bf885e576421a4fdf9f9e42fc1648fdeabe715a4af956cd88224112b65d1512266102c7c8538ba7162fbc2ed8d04ad93156c2a685f6ad8f151c1d356c584920a62b61c66305a15b062b8946128d15afe2c485a0ad7b08b41178a768887184422156bb8b621792b5cc24500f61d9a3c6c78d0295582e121960aad6f1494294841b11cd4f5624793d4a8db15d4a369564acc71d442eb966302915ad63208460ad67107402480cea77b15dc1dd93bc8fc301ecb5985370a6a1f8413356b384a250dc3e5853b233a099aa1bd43704a15ac62e4863aad5f037c98f467d8cfa19cc2b156ad869618843a456ab8be618ea0dbc64f247d06ce0db81b2ad5305ec1188198ad4f51d4379487590ea13aab4fc5052cb708ec29656518dea4baca39557b889259443ee5475a8ea23629c3c3630af25a7a8ebc7310e5e475a0d9c1b3005d0fce231957b270e12ac39b86a7041e18042b183f309b95946108844709b94876119921cab474e7c34f95a2abeb59442b155578eba596a96fc1b925bd1b963ae84f52bea555a370c6e10dca158ab52c6170fb95a8e2b991d4ad4303cc22752298ae648a2b4fc5b90ac55a7631b8748ad3713ec1fd40858a42147404285b307cd5a660f6928ead2f1d7c31d56958ebe596241dc83b07cd42ae02390aaad27023402380d0ad230234068568f859e58d21f0c5210a3a0f82914c36f24525a36320851d0a3e116aa64c51d0a3e1904b4594c908b55a2e28e968aad13147428f86412d120dc2b45c6f109d15a26914845aad0f147c0c684bd2d06214c4315685810e02343ee43df8a4214742d783de87c301f41f05191a3225a0e28e851f023e1172b40d1a510e559fe21480d2acfb1d8c295567b8ec64782855c1e721550ace32382b287cb16bc1f25679806601c2b3bc76124b147f630b91fd26f150bead7942f0fb9523e04b948eaceb08e429655698e62113a80cc019004e03427e7d019059e0b2c7e75369815655a2257c6a7095d4d1e1909368a0333ec41669018a5cf4c4c15f43178dae06949739347062d4f2e2ba93ca8caf195c329874889631a8c3a48657096159ce2078e7eace319343258748abf71d54afd8352acdf089c05381ccacdb1b7c193566b82a6057407c523581d648d2b34c7270d81599e3da88150699599634e869b0ac54cf61a981ff102e1eac9b55279845e4cf493c56638e4a1bcab30c5bb04ed597e3048630a58708bc961565d8d1e12dc360565b8a0e14aab2cc69f0d91475e1c791d7042e113a961d2c302190aa615482ecaab305b425b9558a5bb0a8c07e862325ba46aa9b5c22b26d5494692892a0acaf1d6438c5655871e4e02319c7270c65126e30883450a3a205c40d881310be505444084c50935594e119871703dd594601383faac9f19c4a57564d83de026c69e4077894601941d3407580ee000403a564b90ea13b2b24c7610a5557662dc83fc87430e84aec96478b261d220f8c6d703e11276259849ca5bb493c14c46bf8b361afc4544eb189163ac42415143845e0d4a457c22f0eae4b741a948a98ea6450a24ec6090ea6166c31988a9115e217c24e41458082051224ec84f093956a62ab95a8ac8b1824b0956438c120522b20c5470aa217e287bc24b02ea05e487b563f844e029c9a848cf8ea2233c9c2563d8b820fd2b1dc5b70bf158e639c872d0c754df633d94ae83e309843ab860b03e20a3c0fa81fb26f907c63f887ef1016204c18b81f1254158de76b9315109e1fd2968c7390e5a18ec151414f84724e7a0a4c75725a20d3a002c14f000a0522127d40d049d44b68b583b7225958c61b09630a7bf00d49ef55d78aee575a9a7c5c9269d2a061158a80ab3b1a8cace55e58ea65792aabc6dd2aad55ee351957a8a5f08e429752e58c224b92a72c03929c958d601b887ca8d315c4a34556b8dba55aa421c35d1085469e1b091a6892314742484d8b8a42362a3f1c11f0fc51fe60b587f8ac67056c2455527aa4e2b92b18c5910ac558be2ee91bf06d158b652b8939096e28fab15c0eb01621fa2b0dd0132c363e5c13d9044a77f1b5c9df56298b7a0fd2a9ed0572a7a3eaaad9d5b3236d589e87d840f1f2158961d683b92241588e7c89133080a43eab10d03f1f22427c143914eac3f064c928834cac3b083c26c487590ea20927c3c4011f0d51462bb804528a102d60e3814d001e02d2855c08d084603527b0cf612155586e80990a4a59708ec90e5013a02609f496550139e8e09fc8084eaf8ad60edc02b90729d0b3abc7424f619ec2404c13f8f48ac3309fc14090109d5f09fc1408eaea15742ac7d1827b20a1585e11b8114ac27584c95055cdab9a563a3f2c22d0fc9584e9449610aa030154a80560f8af6563ab05c05f0f7d4ca66c48577008a4ca2af9c57320b157ae2138718abaf15bc2b49056ab4315ac2b8857722295626822840320713b8e32086431dc55616321866caacb19043365553aaca3b42742ce8504fa3a0aa9ec27b215d52d674994b51d7d517602a90729ec309f47b051dd80aa4772948c5710aca413a8eec57120e700dc8ee825281af111406b4f19917e00e4a2e444b80ae01548394135826a4a44225403180623c62a3bc0411d394e462b88252a69f15bc90d52918e721cc4637c6852b413196b0595d698231d5c63292a288970c142254bfb833a))))) (q (q (q (ReplayFast.packedGroup 6 0xb4616384df060627c446782d10a12292c3db8a5c919f0d8c1b292df09fa0cd23dbc4df097e1b4416888cf0a1224f2168cff312e625145288141033e0b443db93669fe73fcc3688965126a0504ac694f29fe71d4446786f51236236440e94f29ed3157c2a6855b0aaa24bc51e8a470da2233a4e0c0a9263d26ae016801b1fe5248e49189c103d626ac16f802d0036058cb7a89ae9357157c016801b1ed20b6471b82c1135612cc181850e9ed33da416f89abac1a26aa7b4d01f06c20d8c1b284b3075a430480d90c31ed243242bb864124e64fb280fc35f06c20d9485c848f21692706491925e9367029ca45492389be157c016854d06c60d9432f871505c21a1c4e0901f05820b0c96f89b30da20c0c49188cf13e1407e2af854d06be0d9417086872de226bc875848f2172407c6df90d8a1d70d7c1b090b5203636fc863504da13e412613d8f909feb08543a44d79808a15dc2008d790f213fce0f581629fcb0b9419d4effa34a20849f64c4f82b6121a501c241007a01f462749df848215c42d7939904a927262bb92368fc3496cb3b86868edf0c041604495807a1f82249c0370ae2517a148c35f06c21dbc14843dd8f3253e2148c29105f258344e48291060e0c1450889f1124e1a44116875502d60d4c40b87ab118624c435e813b2e110a46b06835f13560a4481483dd06be0d848758365220a373c501849509260c0417f8a1113e2249c3aa822d2b3e486450b813b08af121c38a848287bb0d941af910506c643cc4d5855f005a272416090bb05960b24153910f1fb25c0c260847d22110a46b0689ab0abe00b41b18365052240ec82483dd13920b0481082a72e0613048268a090a0e142419d43ddac1a0a441b2835f07ba197c2438481141207ac283833a87bb414c1b289ab0abe15341af91a10276120c38a868714124e9418189590282249a148d60d28620a4414e82a1132e242422b83dd0c225c14500445793e20a84484822f06990f7606f89f11036204c3cc87ef051e09eca7c4291ac1a50c450782912dda27c414d8a0112121c8c304828102910a46b068a0f2e1a0f7422b8577132e182c47682ff13e2249c116834d10261fbca25805500a20a42476c1010545115e2af802d058243342af802d058227244d5836306ca0b2c16482a72e06115c7fd8fe51fe613044f88ff50e2a282450b85050a121d444ff89590806465a22bc9c913560a9cb8182c905960d8c1b284572282458426089f122ce07ac50489590a0e08a450b87512599115e4e489ab054e277cb81855f0aee15341b0836306ca11f41b7911b10561e2422b868711da5be450448ed805a006c0b196771411115e016801b065a058c0c4944087bb58344d5855f005a0d8c1b28f151e0e3aec1ee89c905823b9416582c9054e3c8cb878ea487bb3aec2bb970d2c1a26ac1ee8ee505960b248d043ddac1a0d841b28dcf14060d8c7838f151dfe23b42af802d06aa0b0c762830f00be5c0c22b836f104220b43b383dd290d5c3eb8184c108fa3c72b86c039008a3aeab85c5150d0d46861b083651b9e0c0417f8a03142227c48d08926aa4715bca91499b8c1618244cd96ed14355436a868072abab163caea57098cbe497ab83c5052ce95c161b083632dd55beeb7d8a5ca93713d4a4d570386c60d944ef92df14095c0652c875314a95bde2af854d06be0d9424196f709015bfe2019134adfb00b41af801b06ca120c240867f02c5526e1b1836529355bee4b484e514955be62af854d274a5bde0af868693e30d7c1b0960d1dde27c2b7ac36106ca5bce0bd84aaade31a7cac156ef8eba14baadcc67b2b715bb6311836106c603f422856eb8c2e1122b6fd327235204cc8cf502584624c82385c70b0e021d227efcc2d09722bca7b9c7031c393d167b98f45007e40927b9c03d008a3dca7e7cfcf1fbd56ce2da85b70e9150c62bb9430a70f1aacad94ffb9ff63ed41658fd28c9f16e4a7185790c9e4e1c24186752dbd538ea71841f091550fe2a4943eabc705fc9b455d78d3e578aad0d5a12bae40b42b2902aa8630114a18438586d216241c256e98b261a7c1d454438846510a05bc07d016d5b9e2b4858929f5193e3279386a87715dca1d55b18c2e579a9b4c69f09593f7e7ef902ea1971b9c1934fd18eba14c2269c4d30375358e2088d63216d374e9b48a889b5f025c2e282749ac7104c6b190cf08f63f426b1c4131ac611b48674d639dc2104c86790cb08f2047c86a90cd031a40742f2c2cf1ba511066d787d2813b0384114833f0a424a846b1881b2b622064455881b109e1e643ab822f2cbe182407085650882042c2d780a7013a17948c783e4a5374a6c0844c45844e02a462256e589ca4d42a17c27101ee50bab71c67b0e315b8615093f8adbf107c2ff53e5868e4f92979c81b109e182407092f301c2206c40c87991156042cb2f809b0b9210c298cc527263139f63a78e7cadbb02c4a4554e38916538c24356db830a1aac17b53e78c82047c9f356d9894e0ea2b08c5d92c2107d60388d9326d9043e2bb91d4821304240fa810e8c671d4c40b8819118622ac31986c0adaf082c10c8198a7831d440cf84e529151c8e07093c0862b1c8c18a56d58ad25a4e1de944aab77108cb4949f584e2023cadd49f393ea27cc017492b925624a401756d3ad9247ea159c12305655b462dc83fa824f) (ReplayFast.packedGroup 6 0x33a263c4c70a0a28ba263c52f01d212cc28284c68a5f0d841b283c98956081cac1872f06be20f41e489ab14110b4628880d481d327c401180e905a207a429784df09fa497c32f8f688a5f1454168c2d1148e008c288958a85a329043a8855b0aaa15342af80e9125e08b40118961013600a400d850509e2287c0678a3d276625bcb7240e994820c144d7814f0046026c26f8a450eaa03a4985949b12c257f451e40e9948a008c04d84df148e406c331875506c60d94114948b2ca2066c0cf86cb09ba28f2072c7512585008e072802301d20ffc2a6855b05a217fa1e3c35f06ca254a168c0e500461c5c074402385a2008c072960d14125c1451b838306be0d84b1290e885a314bc01180e505a20d7c1b087ff078e21343de851f091a137c50495d32b9e12d449e83030a22144c27c89d514ba25a452586990e9e067c3688885110e1eec41b88a3099221b411489f090db1d3c8ca81cd0396490401d82cd27cd213619f89f08fff008c52a47bd8c12182c51b96ed134114be0118a28898f58344ff4023ac1a008a074c35f06c20d94074852f0f7a102c3ff8f7681d30d841b2879d12ba10147ce848f1f09008e072802301d2131c2598505029e28ba263c50513fd03a607284c701d11ffe2478f708f7b0d7c1b0836306ca249a297c411080614ba3cec35f06c20d94883848f21d91bd61af83610772553a263d579004503a628383ff01d1048e30588a680470d841b181232e0a4eccb0685090a0a13c401184c7096a246c49a892d11e60e0c1ea80a91f01131e091960d0a0a008c27893b32e0a28144ac8a0112120f54054852e8247131c09187612c1a1424283850509e25b2401186f5096a281450b8a0f12b217544ae83d514025bb494f8997264a242237ac93f1236251449a85d512ba0f5449696ed253e248499288f2804700b40118029003627fc25a892a8a5f0d841b183651f02123c7c444c7896e0d5625988d882470d7c1b08941096a0f1c50840e986be0d8cb6940e58dea039407488cf12d503a60748123135623fa091d6f5005a008c014801b0246141449541238a5e141411283612b061cfc1b183650956085c228820f0e6e13741a182070e5e5bc45178a21143628cc28e819f0e9a1b44299929f145a24344cd80e12a5103a62838511145103961b086f52b061cfc1b183650956085c228820f0e6e1374297834302ca5bd4b788dcf05a2137c1ff80e902465c044e2893d037a146452c8225037a0ffc1b1836509ba0d541af8a4b146e29540cf83d50c123d140728b6d10e20cac3de93671375048e3ff86f481d30d8437a958306ca12ac103872f107a0b4437a897306c2560c39f836306ca12ac10b8451041e1cdc26e852f2dea137c49e816506be0d8c5258a3707aa3d140cf851d044a0d0c1aa80e510da21c4426879d262a03844d0829f122903960cf82471166131c3928123279a362c42d80e501d200424b9c973138b5bd449e83652de2137c2af854d06be27144b4851514ba272c34389cd83d6121a4e5c55f0a9a156c2aa815f24be26344f8865f0bb655ba4e2d6f114b126aeb7889ab097229624d5d6f5127925ce1b083650956081c29949598a1225624b7c5d514851bd64f8896f12c21bd45228973148e08a43aa84df148253cc28284f11036205450f8a3d0f7620dc451819f039a4734205936492e71bd42838805ac1a574a37ac96f12c20b4426f89f10dea291c2838a408deb157c2a6855b0aaa25cc4d786f5139a0c0c4978141270a4cbc40246f58ea20d8c1b282a713ca53cc96f881b102a28f43dd88a30da2200416686f492e70d7c1b2867f090e04ec402932f29e525be2848a4092d725a42898a2892bb0d841b18365227a123c88e49538cfe313a493d0f1091e439a491c93d096a23feb068a0891ab501c8a14491867e124446a48d9ac1a249a46ac81b29e5233e282850912b91ffeac1872f06c20d94aa484aa8ff70f548e6452f86c20d9425582072b061cbc6e789d50a664a7c93f85050a0e275c47f89531396276c3fd89f085a30d7c1b28923058e0b44b7896f5135614bc38a84868a5f157c2a6835f06ca1a1c24342d192460b1c2af854d05a21abc297925f0e2a1a1a297c2d112460b1c016835f00360d8c23e81eb02c614bc4b485050a0e08e4299895d12e65b244b586631f5d14be49182d1058e006c0f5802d02c604ec26f89f10eaa08a41a9881710361ff43dd96c3100223644678a5085a3248c16384df005a006c1b1836505a204ec0f5816313e21ffc181896f0a5e206c3dd9267100227b496f8a4c8a5f53ccad38a5914ca1d2c29747ff858e006c0f5802d02c627c409d84df0ffe25841149667100b0d8c1b292671002279496f8a3c8fff27c426f836306ca1ffc9ac895304520d3440d87bb24ce20044e292df13a11ffe4f884df100a1ffc3dd881311b22354400897312cb1d441a748d989be1c3c29784fb12d2292c400c229033e072a168c923058e157c2a6925f0cbe1c5434382d1100223564f888cf147a29444e893590ffe204ca798a4b0a122592400c92324be197c38a82c70abe153434382d113e23fcc46a8a4710024d6246ac4df0f6e235446c8803103a4d64a798a41203714244b04ff389be276c3db89d511b2142440e94f312a5200626f88010ffe228c40987b714ba14244b9822906991ede36887510de9)) (q (ReplayFast.packedGroup 6 0xaa44bd49fb84c60a2499982a293e3084c105964c93db264c0cc49eb80ca5362423c4e52c7d1e4e05491fe8de71d3c33186f325d6326a38fc0a725ad0f56070822f01563dfc1ea810b0e3e211c3c949e58c121764b0949db81f600ba4ebc1ff0325132e3a885db09952756231937109f6566a4e8c19f242a5504a7949cf81164deca199496905f0234024841d01a215ec2dc882e80030004006814a939709f42b8882b104a1f5444e8d892d760b1c375943e88c3047c230424f8482093a4e2c4f10a62081c9b845a7818204522d2c22b00da47c445445358b4e14d42d2467d806a52022c8c5912c8d006e00d867c9387006cafa46e180361b821f9c01b07e506ce00d81b29383006cb3549bb803648324d7c01b2cc9189600d86249357006c87a461b8036186a4d2c01b276d268e00d93a69343006c8f1499f80364dca0d4c01b0351267600d92469337006c9354999803649924cbc01b244d265600d92068303006c0c049938036460a300c01b0c0100be00d802e8ac7006c2b14315902e204c40188090629107e20f88e6931f1bc42f14975a72a51ec70d496f940e295c2598a3e92a3098c13089c312ea0ca42978951139e25bc4e3498384fa0a047a749799e7e09fc802497593860cac4ec4973a0be09ec7ac496f845213949e0827f0e5525ae116961e92d3144c94e496184263fd249ec54b12791fee27087fa85531d449dd416f82de0aa24aec75522f925663b0955c8ffb06c43fe49538b265b624a6c5772be5251604696b2928310aca8a493f8d36593a07cc01b0512098c07c40b5807602d249ec5532b691fe612387f8926b01148bc493186864b6a05cc755017124be2b785dc925b03cc3ee492b849624b44bc96db130605b4495492d82d624aeb77891c924f27740ce895692470b2c32193ca9243098c48dc2890545245e1508a2a922b259c2728a4885d7204c3f7881b068a037c11788cd05d6080a486c751228653cc47a4909835e13f495648ff8a3e1a3c440484d909e4c52406c2f912f1098e4268263101a28d414e8a53053627e44898989045e182412487232c32584a47cd157208209f48504871a7761cac43848f3acda0cc2475c7512285236e3ad96aa91b311ac24248cf84960924a7448a7845e4a82426c263109a0924453873105320824a7a48b38b3618ca453d55d109921ae10492a6909b098c426829d10d52216117964490d70a6c406886a89ab1d7427a86dd11b61354239871890e32444297890090d715742a785fb2032092495b955710e221acb0d8f9711ee02a44a44871922e28e44fd898f14c2038498d486b8bb217544c8484d84c60a6c1319019053a153c2ae82490bf6586c4bf480d81fa188cb6242658a3a067c11389c084c72134435880d250a06f40f380192a3e25d4132899f1332268c2ec855d0a9e17ec475824b047e0924921872d29de0c9c16389931e22411486990a520fe3fbc02a803704c604743cf486b933e1d744069243250921364ba880d04ca15742a785fb109909964cf8975101a266415088f9015621ac475824b047e09243b188710dd6221438987171e8e3d7c7b58f551f3214c42ba8643059608147ca866d2cda162445a899304ca1f12442c97510d62132438c86b101a25d4124886dad9e586a435c80d05424062406c80d25ea267a426c2492c3520364069307133d20364a689a5066e14bc4ce8975132a1d440cf84e5136623e4426872b0bae2032426c9950452267c983894c905f0a842fd480d8542268a402c4e50f6d0c5618a82ec8fff1414242452f837214ba38dc61d05311bee11a923a8df31bec38d86f88ffb0adc19347e18cf61cdca5747bd8c120f1a3cec01b0ebe49a237ac01b01e6487c1e89181011a01248c146cf8a7637aa35eccc316f2139465b46998b1215ac2d1455f8086157a2c7c043023e157e767836e8ab73b8c77686471e3515562c7960a8a9b08a41138aa48a5f092c12486e9064d131e114822712050f26a66834c878f1d5c6974291845a4944498401b80360a421d6c75f0d910d9674294b486c70cfc0cf948c86c300e4a86435f8d9e1b343e343558d221af2181c19f09c65b72074c3410ea603a2153c76b00e503a6304886a819f172454b402d8eba4a1a014c567105e22b2011c4c109d9006e1b083650792008c1af8365003600a4016967712d2120424180cf0cbe04ec52e80e92df6292c15387bb11ae1edc4f842a7900227c2074c023003600b4b3b80cf14ba00a44b483c713760d941af84830276120432f836325be27ac18189d5054e4e8c40687fd298d033e01195b8805b006c402836500460d7c241815b0902157c2a687e08053006c011835f06ca055c241401b804600a4520801b26164a04b7b401b804600b41af801b06ca120424182e302c500a601180292dfa033c25b84b52c1a2842067c355128100a601180cf00524c2cb7b40cf80464a044914023819e5834011852f01d224f425a8a08819f008c297960d0616574a014c93d096e2962011c023075a4ecc014801b0a0a033a1d6c52f01d20d8426383ff0aaa141cb64855b0966297c53285d50f3a1bd41d6912e8ab7131cb06850700461a6404d84df141e285c4ac85d50ab627c234cc5552c1a1a62067c509019d1a6629780e909e229342598a048ab708a43ab9350898f131c2aac5090a0a008c014801b0d2e) (q (ReplayFast.packedGroup 6 0x355c26f82030a62062c11c891c87bb0f54195832f004e006406682e90a020d3440d80a707ba098a174c50104c6037c1a2824b049225f4493895713ba029c13084d51a8e3d747a7820305d20be44e34501845e089c4ab43d585d60f5411789fc87ab0bac131828907aa27bc29783290546293c4b8819f1322029c28e89fd04c6037c1a2850111ba0d3440d87bb040607340e484e30316296c51889430ec657e2280ca4f12e2067c4c880a713fa1e543cb87b5103207348a184e314b61d54518895914c50f56175899107aa06740d28971149e24848938a5a87ab098c13080df049213546ed8263068a080c1ea82f913b1135613182610fea203c147872518950f560b5830512850bae17589210dd6020c26a83d51225135648989030ea2020c99983e90ec623d44868911102a1b4427288a310a10bae17586eb0552248426a85010f660cdc29789148f671ecc19489b68f671ecc61e8a068f671bac19989f90ea208bc1a9881b0f32098c06f810d00da0c1449c450192421354175808304c609243d987b90a5e14049a992ff0d9620344be89dd04c24282406c083045e213454b47b993f2292411787510e56098c12487d90136404c4c447b389aa259c37583370a5e1ecc3dc826301be21b23d9c5610a9e15742ab898c89ab189c17583ff010610dc013801926660fa406684d512fa25244c2822f0ea20d4c9e084e50da2206c40a8a97106e228c95d9195101913563b183e92666185c26a895713ee067c272966f0f6621a495d83d310d61f7226ac6eb066e1d8c1258249045e1d441a98815114613544b1881f136621440cd86cb064d214637b884d8b92478240fc76325f11356117876309aa4be439544d58492404a175c6eb01060bac49083d5ad9e59ea175c9f904c61d4442687d885530b1c490881f0552098c17588f712fa037c11792d506990bae1638921103e0bac04186170a9e1574428832d07aa17fc31d43d585d621444678737065a0b1c490881f0106185c26a93330c7617241ea485184c60b1c17583332616214413089e890a30b1c490881f0552020c30b84d510a2236c80c4851849609247ae8f6505963d02154c9210106478415482eb1242135416385c910a25b3ca7793330e6e0f5652d83d50cc61b2452b4851a61617cc426c98901562892154c2eb12420b1c40f82a9109a4c2c489484d92425b3c9998912903f1cb43ad94ee85530aa4111883d12250aa648188f70106248430b84d5069a204c404881f0552246240fc26305120cb448092c912224b44281871885d70b1c490833b06621d6c2ae8027010614bc124824b2cda08448f086170be60baa406cde3231e471a27fc6dd09fd202e3a785d527891fc613f905a8fd353dc01b87cb0fa61f348c3878704cb223c70282e704c91b960b692188a171d8495444d5858e24842a7856109aa1a1c384923123c2020a26ac921058e1d7c04186170cbe153c2ae863b0b921c4c2ff833b26660f52263c5d52c25130e27289d087ab244c52d89f929de1d4447586cb25dd0e0e3b087dd05fb082441e42eb87f61f72154c2a909be2fe448942a992061d441a9881511465ac4438408384c6020c313891a84cb168c9eb807281070bf417580830552099413180df146a26244f4896713f2029c29782270e3e30d4524874b0ea21d543ca819f07aa296c52b87b5144a1b7c0e685f309be5b8a175c2eb05fb099448942eb810609941318a351312259c1308227014e3b5c9748c348107099448982630106296c51a832d13d2262413096371dae0f4c3f8956b10164b24524408385d6098c4fc8a350ea21f648a1881b10261e6442787ef103e4b9491a80330496274cb6d8a3f0706098c30888ef068a08fcaea83010fb6295c3c382f92882020c4db42eb84c60d144fc8a350ea2148430887d92286206c4098815109e1fbc45193151dae0bf44f488cf0a5e26243658a4904fe22049b284c305d50bf6131826113110aa6529826592420aa417e8263004e092400c80cd04ca586c47b89491302089c263850b12fa10c41e9931510a220741a644c78492009c00c80cd04ca586c2ae83f9098d09960138019019a1d8c131824b005600842ae82490b921c0c2f9871707f214c43728223040a0c9c13284d51432242c4ad89f313c203ac05387e889ab098c26a88f5121e2404b15890289ab098c12480ab1ebe09844f189dd07aa279a132c263068a23dc4a4897f130a037c13244c7804e00640668263068a23dc4a4897f01be13544c282659256099217ec2a905fa23dc47a84c71206246401382490032033419b852f12221b442729013152d0bf6154833b004e006406683370a5e20343dc89510492404c17e8a3b12be1d4442347b984c6037c4ab89fd13ee089c053819f09ca042c3dc966e85fb09248098263045e254417e819f12e22434395881b098621324a8c26301be293c4b1886d8ea21c7a17ec2630c2214841a282fd12e21d4448686d110261fbc4408ed705d60be44a842fd845e098c06f834504960924053871f27823d7c98f8f6b1eaa1d541748a6305fa2542406c3370a5e098c1a28985129226444c0897d0a3a1b440cf94f30c221d44409888105d62032154c24913f64064154930b10d90aa64fd88f712fe26044be82a926162642154c2630ea21f648a1881b102a213c4519317262a261420584090a5e) (ReplayFast.packedGroup 6 0x184434c888d0f8a322434984550ea21924443477f9b4213046d441438a4a137c293814309aa0644687877f02ae12120c8c523048a043c0c887ed075a055c58e477f848a043c2918b1d075a149429488e719a2149c68787f4832336ac4268e76828709142918527199a06440b98c5d02860bfc58e41918a4609142928cd109de043c6448191045e0a8455c44ef833e06945c3832d18d1064619f85230a52332c28d834d10365054101880d180d050e37585230a4a09146688a27144614a46658bd70a4e3334087851b02da0eb40c88b87065a3224634833f045a1b5c0d287c1180e1dfc0a1813f0a020a9427791ef10e6203c98482028eff148c2928cd1034a08b419f8527199a05b42948ccb0a361dfc406c0e1053f0a7c55c41918a4e09142918ccd02da14946688141033e0ce40c843ad8312149c2918741075a508a3e0c34101d61f0462547f59c72130473447b3853a2d6a276c6750ac50986106821503de518c09d8338821f0914130810f0276148c2928cd1033e335464492a30452206c3dd83390391043e13087f5021e17f409d85231019043e3fa826102ae1bac3fa8261048a137c292852902be207c428810f08ee19ec6d58e191cd201142bb91c3104e21dc27684c11c72287499883f51cea272c6f0410f89be091413087f502be207c42881530dd61cec39985250a521c6447383d703ce0cb43d98b250586043c6d48d9b1b3e532c6d0410f821e0b2c7388e251af2390a087cd4d1bf637cc6f7810f0982592a428c1530e761ccc23f87191cee36ac1eb832d0f660b0c426c2cb1bf9207e130815f09be091439d87330a46149ca11867b0e320cb41eb87e70f66369c73382cb1bf1203691081e7067235923fac2450a462e1a130cd8309be0854106826103de09142918b87038e356226ac2450a46149466c8cd109ca2e1a130c261048a137c29184d50fea488473047f58e761ccc38c91b30cf637a419687f48ff737f41648daa8feb148c293851b0a4a14a46668ccb19a2335466b8c8918d21d4c304868f067e4efc1a744d589aa1494294920f1c69135672484c10a4614941228cd087b30914291833107b20b246fd83191bbe09f45eb43d9848a1eca130c525048a149c2fe826107b20cbc3d987ed1a1e13523f6c5011b2a35b41658d768f67148c6184501a8e2382c1648db489ab137c130848487b30f5c13084df0a4e14946f488d887af15642a585fa84c31c4c2fe424589aa38d42008e150a02135471a8409048a1d1410f821b0a46149c3a085250a5215ec1eb8d591c52393ca4b8ddd053217f42fd937d0aa215641d4801f2b6e11ac19691eb1c92549c26083d904c231b21ecc5270a4a303c57684b718150f5e28084d51c6a10241ad8e5d07b61ccc3a085250a5235649f783ab1c9e1fb473386c90ace1adc3d98e4908ea4a4c6c18df9048e190ca0988b50f8a0f5c1ec8ce48f67149c29287b28fdb3714a5984731c92130408f848f1bda477a3d9c4c1293916ce3c3867c89ab287426a4245848a14a429287b307ea38d227ac0551b8909161228401081214a429287b307ea13d42d98e148f7304746f745b3a7de3562122c40108120d6c3d986270f7238546ac857b0092273c6ee85b31b4e01242bd89cf1bba09142ff8e5d07b60eac29385250ad6168444687c50e26399c32186411bf2343c72447b98a5214943d983f509e91ece3dc84091ab2100470a80490aa21564293852505424fe4068846b003a39249128e290f66393a3dcc5010b7238d23dac0131c890aa602b82a88f67148c29385250982123c67647978ace15ac6da47958c82190c70b85eba52637ba280c4d509eb39842038e3489ab1494294920f1cc2104c6ac43dd8a2219ec93140cf819e18ea1eac3470a461d7436f8590871b13d49434315833e147407091af0ff50bae31c969c85d317ac2f88562855f17b42fa89ae855b07848cd42a9891e063408f84bd10c620b4429838c847f15cc20686f127fe0dc2083c6b707720da441388231116223c88940838552098c1758107123223ec195832f1206240447a88f704520674041880f10364a2c62540838f76020a071c7cb2721020e13182e901c6039c0ff82a9020e23ec175891911ee0cbc47a832b1202067413089030452009c00c80cd11d208fc12482e105f20d3447e8815062a1fac15682af01063d040e681c91eca0a14020922311c5020e08382a911f60bac48c832b120223dc19788f504c6240c114834d10262024964891105d2036404182890162242c8bf82a285d30aa408388fb05d6246447b832f11ea0cac480819d04c609844818229068a135418282f9069a23c447e881302d61fbc1018729051d041e17582a90106041c4df89a9004e157417487570eaa26f428789b70c2e4c2c46d8331070614bc1fd42e992ee092c124914310262024174894f066259b40cd8205136626dc26f8fd085d325dc13180df065a269c96489b10fda3dfc4d6410784c6037c041802700320f54195832f019a0ba4083894912aa09841ee914310261fbc404828f25921c944b18c4b03364ad47bf895a87bb0cbc3aa830712d9041e1ea832b065e009c00c80cd05d214041ee810710360d32083c32b12f606741978501004e0064066826305120a8c2b0854f0aba155c4c6875b020e02a497a897e820f1e643dd826301be0d140e681c9020e)))) (q (q (ReplayFast.packedGroup 6 0x8432882d708e604ec10d85230a4e08342948147021e0e8c9368199003e1fd43b79248828f148c2928cb6821f02d407584731c9e3924260835d016a13bc28d80eb00421944087837904961d143a085950ac616a423980410ad60f6c1208147091e115471387c52d6e509c3e583d904a1051e291852719610086239813b0a46149c01091b11bfa37ec0a382451961051e10d820d0a4a49b40cc8df309822c3a010c473021e0de41bd83db004249b40a38859031a347417d41478a4614943fa8cb68043495c020856b1b8a0f6c12087450e82165421e87fb1cd237f40a3887d1b7a0d7432380210f9606f43e283e50b5213b221ec3db10b21a6417d888d059220b46fd843b1be1051e92b821b042a04ec09c80410482148c3fd8e691c5621f41ae805f0f96281c3b38079005d03ae28d813b1b8a13bc26f85270a4a14a421e850109063ac49498117003e0e8c0758e1910b21332075c0410ad6043c1ff83692876208441582c90ff620b48c387a51be221640a3805f2baa0e2445691df038207140758930887b146c09d856b021e0ffc26f84830bd64a4c21e83b90ff517ae70c83bf1a41146e05a8d8308fe52cc28d9537021d146e0f380b508fe0b8c39d82150662146c193917705fe52fa28dc10f09be4cc42164501821e0ffc34c8895105253c41ed84df02760bec24182c90bd509866c1833904c113be61e810e89ab15ac02a87e8899b367c8d88dee8877123c8ef43e58a46149435e400f87ca003cb5a42b58aea0b2cac24261a94e350a12ec6410c8610ec6d4418f8b5e16c46d093311b3102d626f873b0e6639743cb8da7031e04ec02080b50e320974733810f06e601041ff82cf04a61f443e7888b113a0ad413085430c821264378866f0bba166c61782d31bf1126629385251c0e343c736426180b6098215ac041059e094c3e8888b0c86504c130c8e31ce9097608783ff09be122494987ed087a094c7128e211bde1f4437886430ee502d66d3818f008204ec72e8dc5016a1e5c08783ff09be10a424492930fda10f41298e251bde1f2c3e8811d0c861fdc4458dbd056a19b40de825c831f39746e280b5021e0ffc26f873b0e66360c0c781e7294e1c6421482611c4a38040c4836b1a75063e72e87971b8a02d46d38d8309be1cec399818f0e32529a0c7ce5d021e10a424c82cb031e127e7008e14831f043c2148d831b8a39741ff818f1bde079c73982610dd60624083836b1a611266087842907fe385421ed55525da353a130c2df0662011c39d82152a2238dc193829b26f5097618793f4816b39743cb82611b4e399c72e810f06e61ccc2918741016a1b246ae86b719820efc68440b59cba0f6c08783ff09be148c293820d042a0ce40e3803d02760b3c0f78dbd04a6003408e811b0f961f4c8c387a30f1e534c12e8005016a037c11589311721098672e879709be10f41308e251aa20ce40e3813b059e12246de92930f71098621e8e5d0f2e043c1ff84df0a4e1494aaa804510561f546a7825104c235a419c813b1daa1402130c4df0e761ccc1678d830672518c13087191ce510f626f8db51b3e350c19c813b1172122421dd2931b3510e62b48043238510ce6a7857725da55521d6c0550cf90c26070860925c10bee020930e84c3043c26f8261086635246b2429f845a1b92122cdfb091e37c20a1cd6905963532087c2450a4614940878bd719a2050c618864908a60bec195832f0d0a13bc6348b87191208a4291852519a21b5c1a0829f19ae148c2928cd10a52332c2938ccd0a360c2458e816d075a10ec1a6429f8452148c2928cd10dae0d042948ccb0a4e333428d868f0eaa51cc40d8813106e202444084cd259210f4603871f053d0bee2918245028630c432484530a4a33442948ccb0a4e3334087851b09aa336419486d1191231a43a881a505c2126458e830919ae1a3c17d8c5d12ca05cc40b881b1026217c41b93c3093e10e42664499867e148c2928cd10da214a46658527199a146c0b683ad045a0d4421dc8171036217c41b8203093210ec26646498a4609140a18c3105be148c122864909be050c6188685090919262918245028630c426f84d50323057c17084848287149429381911a1e050c291824519a22f5c087852907b2483c71f877f04fa1a4c26086491bad1a4e29285271a1e377c324c319043f022c14e82708323050c399873b09be087c38c819109a9087e08784df041a085410f864908ee46ccb7081ee8c93050c2918525048a33445eb864907b30f6434993311bce36c413f8d988d2738fc140877e8c93087c2918525048a3344294920f0efe19242608dfb03ce0b246c246499be6079c1648d7c87b335946a18d5b04fa13046a9421f8a46091426a867b19ae1cec163821507b2087c998832706610f661228523170e11dc8d98de90c920f646a14649838e360a1ecce231a7d087e2918525048a33443bf85230a4a091466881431c7e2f5c1408b87033e0b1c64487552b8e0b241ec84c11be5050e0a18579043e1924349873b042a0cb4a4c83268d270b1c9e3464982861c4c26a421f8286194429285271a1e15e429488e7058e148c1228cd117ae1c4c9188cd90bfe52642d4830b163a1dfc12685230a4a091466886d10d5e149c68782a50cbe289c5118529199633343a2821f0a361fd425a8e5d1b8a0f6c14c8c07068a) (ReplayFast.packedGroup 6 0x17fc36c856291e33ca41d98f0091df02c40558a8291d3163c29385fe91cf179c8fd40cd8112033220fc41f0bf1076604481d891bb14f42d0455f831a4f7c2af882b001a1e2433e48db830e0882467c2cf28751dcea7286b70ee6208a20fc9af083d22e638384ee910f012421480d090e719f47dc48718ad253ea436c2cf28d921ae02a858928b121a628080d090c704ac01748598226044411048518192207a426c211042e04e240fc67f281102ee05d87d2901f3f7c287480d8e1a590205dc03b0f461e3c05d453f8aea14fa3fdd1cf131d1e8601e87a1016f00f405b47b98f72143a3fad03f22a60b2c86647ed89ae0b023f4c4b519e91f062e083fc8a8b1b8426d40eb80fa03aa007c56d0b5e0d6c26086410f92151441f8857001d1e3601d878d29091ee661684b3187d1e9619c8719068e0cd23cbcffb059e0b2486f4795a082071c7a3478b9fd240fc16490cc8eff55fc5e54773911e14d23b7c4a726711dae04a83fa8e9314b4295820727691d164d181148e830d240bc8220893308cc24c40f1846e03c4110473b863246a2399c4f126e21cbc298470b8aee555237ac0f905311b962b391848db74e840be846a8d2715cc93b4657859a527a323c647179a2f0c2ea8bd08c930b3c9944647aa66328c2ed8cc689b30fe41fb85c109b1008601089ea8b2300842c842eb80420baa2f5c02125cd167601086f48b1f0084ad9452980424092293c0210e15049e01081268a4b00844fa452380425ab2258c0210961146e01094ce8a030084ae244f58042195a277c0212ce10e8601083a089db0084a6b444d8042113226bc0212625133601091a6893f00849bf449980424c82098c0210261123e01086da883f00844cb43e5804247b21edc02123250f66010918886d7008426b433980421d22110c021044102f60108657017909863898fe484bb46ac99d4245804227ac1d2421b8b7609cc6d792a4841b15a41b741438ca24e32075d1c9007a1e2a010ce4f01d634540a1825d0cbe0834010943b1a41008668a81430042395423d8d1100820912106c0211caa086c39985230a4e08343a083ab04c2348423d81990d924922130c36707b109760108e551a7611e469083d906d63452075c3e504c203ac12e81430042395419c82e308f636d4a1d8e2486730f94130825d1b4e0ce40c682e11b2909760a180211caa086c2918527041a143c70f8189033211f423d848f1b6903ae130814301d6133428740eb85be03aa122ce5d07b61adc98740eb848a09740a180eb006e15d412987d11116133433540eb828635b401a818d01d61e8c45d805b1cb909161f280211caa11c4949846d083e12641228d9a8933050c2ba93ad287606346bd441f80423954238846d07ca107c24c82459ada367c0c682448933107c0108e5508e212640c68d6e893335bc2ba8143023a4f4a20fd2931b7109761f281430042395429385250a7218f412e86430c82107c24c818d275a371c235846d022e49843ca44998a4e14949e8441f8042395423882d51bf509861f287330e821b24130818d083d10ee01b930e883f008472a846f1cba050c19c84791b3e36a4130856924e90f961df8e5c86d7050ca1d4339828639746e2843b2c6909162b98244842b190499f414387ca08540a182c702760ce46cd94bf093d0ce620f80211caa11ec1ec836b067234ec69084ed0aea01146914339883e085416380211caa11ec1ec813b06d6086c39987411cba1b2419c8dc5061a0b9c17b8e05297e461c6a8893509310f961f28d82899b1adc72e4215843608340cc80211caa11ec0c4841f06d608541ec84cd091f389469d848f1b990f661ec8e5c899b086c10681990042395423d818909de34846dd82d10f12225c26644ef8aea01141b78823111e13b42478dc489db345c266ce5d0d6e1a6210ac21b041a06640108e5508f6062420f836b1b6a367c68a8d97007253941dd80550429127e19c8d4289330ce46b4441f9b56107c6c38499031234c40108e5508f638646e4848f077a3972247c037091e4e5a24cc1431bfa107c6c3812b004239540f582c72b260ce46ae43e586d60f9220fc36b1cee0b3c6d543e59cce0b3c6d3436b86d6369a1ecc3b90bd50dae72e83d9093e371472e83e504c2010412080211caa11bc0a185250a520dac20f94630932348470b8e191c1a063427a835d023e01f43b582d089330f940a180211caa098472e8dc506d615ac1ed80410e2a0b1c1b78823111e1a642d086af0c4e10f6a1f859c86d715ac21e836b1a1235740c693df091f485c168436b8ad6115424c8d371cea372c0c696930b1e02a41b54455850210445b5443d9a42354470c8e21031a51a421dd1db05a10f960108e5503da1c5473543d9804250e217dc3bb28610b4601b8e6e84c300847568e54816b0ed405a4215a89220aa0a1c143059204ec15280211caa39743f68dc50ff6345402a83bf0cfa1e2441588d108f2367a0a1c1431b05063e009935682870ce40108e5508fa0a940c781430042395402381eb058e1cec10a8e7306620c9c04582d0831f008472a847d1cba1e5c1ed8471048e36a46da835d0c8e36ac35b82610dd61c5c3328db1116a063c3e24245859a49c20a3c3bd2875043e13e96ba81d736a4a298d6c816b123c21d941d279900866d38e5d0042393c1df8d2a804302d4277851b01d6)) (q (ReplayFast.packedGroup 6 0x13f44de4ae3978e2b8c5f18ae895c712cc25c8ae287eb16f41fa4aedab321944099c133025e2bb415f44d189a211aa6e2d0272d9a3d1a2e0c2cb21a116f62de85c09b773dd420490ee9b631a642b5930c979f43fc6d891368c6b1cfc49696e88b8704acb0445bf8b8616fc48d401b8d8e006a257c635095d2f1e5e38adf096e2f3a6d5cdab1b5d36e67c89133081245326dac725152d26b61a489ac9b6310147ca4daba702179a6d4c7370e5a1b226a6c7591a9917e62a585f88e0f15e4383858f0bf5369e245848709e211aa6d0c13511ed006e362858f0035157e1dd855e8ee70ee43b944cb89c2132a1b1c22906c535261168d96892b09ec24a4bb3986e2eca69bc5b91a6d278610c89e081e302fc07848f5ab5223d2087c571021d0d563aa8354927b156449e46598cb235226cfc65127b50e363ae838c85d3367c174417f82fe575a4a9c06512a5367e15080829b3717bc2f482a10106158a46ac22711a9124627284908e3b24e438e4a0386b6280a1b1c51d06c536662dc94e29b2f182cb094d95845a48626c9c2812d81362e4cc859491cf0ffc4734d89a42245426c3cfbf059241826c2c487091613f42354d8389ba11b426d4d7da26a3e4c20290fc9af73dec8b64d7999a24c046344a5789ba11b42a2493994ae57b449c4d77826608826b7c025036a492a361caf50d862c326b6cb3916062be43698a96839f4cbc0e74ad98ea25a9a4e8cb3915b22cc476f89d09ad3589c8a64d65960612d46484d5d8d0226626adc601095903ae20580ea9ab3120c0988eb09aa73c3487e83bd22a925f64be83389aa326bc9be4d4f808e513a6a6c9af13de1bf419c4d49863a0afa6a3c0bf018a00ba6a1c31d05a6146a24cc33b09320cca69fcbcb15ca12d45ef4bf38eaa1d445f94d3b8466032408a4d378af6106c2ff837f0dba0054b684d318eaa0d3a309c63b0c26185400d48f391e60cea697c6a50b2934ae9f88254933f572496389988f3b03b4077899e8cf3528c33c879c9a43075c42c4d1d8b2226fa68bcbd117722d1c9e08bc89a2b162432189df86b6277a688c171086236bc1934d0b883651fa684c55126760ea2672c63b124f18544934c6dacb211cc9b44c4f8476045249ac395072e24d2625c20f01320602620d43b1b4530eeb0a819893fb032411992092c2a05c408a84ed13f930d60b889bc92d705ac4b54c0f8af252446074c17858253b2607ca2f1235302e850827b20812fee3aa8bfa97f30f3caed4bf7a3fa4de400e83a88963103c72844af896212bc2b146a78d4e1652508c17f14212db62b1897b8d4e25ea4e6c9cd0a312d6e7cc827b214d2c9613d909295db0d1c1104a658cf6595a531c475033101be01b806e94c31cd43a3863a94bf16247608e0492e725cc8064a5d8ad6517252dc72f2941296651d8fa094ab09f41408f6294a3428c13e9042949f0b6c7164a4da06240fc1da8eb8949714fc7f74a4786e6508a522c33b066e0b4c4ee456f8ade1bc4b174a43a07e06347d94a41a11e409c13e91008aab3b4413e8eb886b30d642aa40b5a012407475c9031016a40f251fc5c3067128f628a9262946f1d7c3648743146d28ee140904e94733d2c13f9014946f1d7c36496950e6e0e8251ad6db249128ce75d82811d192806790916920a23abc895427384e609c42a48a00946317a42f78995135928be38185b70bfd28b667d8ce918e221246094a2ba8ae01d2514cb1715fa2b4c9e08b0e9443085c3ee4a1f85be544250ec319057e156413b4a1b84da0c6450cc6a505ed258e2778962942f1aac92449eb867627ac19b4a1188ce12aa360c7530d81283e5fb8c171876110c620495f8ae615dc9a7905a8dc70c9c371895e94130c648f284d90b8d281627784f5090d280600a837e93ff022ca9a93d893fb03b40d449fb85a60b7c09c49f7868e0ce44c0c3e5130105560aa802e93eb3754a5293cc93e71b8c19348fb91f614924f7c9af0d911a8e3ad86a3067127ae1698326924b1d0c10c89251c95279e2c785f8937702fc4dd49cb8b86272a4f1cb3502822e5a4f0c12f0fd92776374950e9243078449049d98a0203524e9c4ef26dd273e2ae854f0bf1266e17882c0924f184c49346a38b220e9c351899a93970c8413949c792863dcc1d2476f8ede111c11049bf80420e9a4dec23303dd26ce39b831d05ed25563828954936317a43ad85ef0e0626b635283389353004c4a140f18512098c0eb80c501e1269e6f49592932f3d1ca1d8f74931b16dc4c0c6e30ac525f698c86a70ac51e5e7fd87972b02414a4bdc3950b2925de6c9807292e30edc7c1496d8af652624b2cc7b00da2c0a4b1c4f509110aee15d832712bf1b9c2b149578696164490949558e1e0ce24a8c5db2711253e09881ed0909250e2c883a48d4b1aa43528562863f0a24131834b04d60c7c4c9822080c3018453b49358dc206ce0d984da9257012468546218512098c310861d124f006cab04921a7f203440c385008b83170419c491d85c20cea48dc6c50d8e0ce248ccef71d5e43b248ac3bf1f29244e7e788c7077a1ea2488c5bb0ac5243e1b985fc921b0b2c7b5490b8e2e0cea46dc49f03be075446d490389ae45ea480c31f066123f618f80931c5d23ee18f822091ef1c0c38683388ee301543b840f18696264c078476f80ca1dba0a6cefb029923d630094de8db3) (q (ReplayFast.packedGroup 6 0x3d32258c4b11aa92e8e7a38f99059e3cda3f6d04d0fd92e765d48ba7173a2eac4248ba2a2ff07540b1517d8a22122a8bcc4f51c7d1aa652285188a471aa42914ad1a99a2b428a0cf231dca0b2c75d513d9f4a3db41658f4899bf147c2908cde9feb3fac8aa90412362433a7f9c72f1fe933f6b5e8ad897373fa48a78ff3207d2e5664a84e119112b2667e8b87173613845ca4ab9958a2ae42708ac88b2b0ce42ca86e0909b0a6442686f4a25b5b5c1864ff38ad636f2518c787001a01ca3a7c3491461003e203800e86131d3c1844d438e5a350a0d8c02b036103ae14080ea84df187c7f940f581ea09ba431c24b10c524461248910a257020c1508a52922f245c0414a098636282252bc6e114ad28c63ad8a309437092450d4315844e0c52248c2290921350e39c8d42948f291c924456f881a15ba3b7c7430edd447630286070f892db62328b6c9a07340c5cc511b8e624ec2628d3fd006e31426f2c5891bc944260538b64a20f395415147df802a1f7a712ce25067105760ae8153005d44162dd926ea1eb138c5a841078ace041a879c4a7044143c627d846a9bbb377472a50d7a1ae0a8a876c297054522e63b588b92da143ae37a82a29ff73fec6114f698e5e3da2874cb9909c633ea873d1e50909437e6bb82bc99fb572c67e50d98e4a052286bd213053143267e08fb31fda19dc861cfe91fe21adc7f650c1843a1d1c3ee50bf877e45320d5c3910c3e112204cc1ab013142ee1a482f30b1d42e67418e81059e3a5285ad1590d6e4552852c9db0c361f72849c4a908da1d22254c4a909561cbcaa4502fa25a3c8a815c30d236e49227c2cf85129a40bc2b3902aa0bf0bcc18e83389bcf379c813504d868e0af2818c593264540967ed82c921793c6e240812d08d507767eb8fed077a3a8a0e9c1dd03a533f666c84e319f9018e03180fe825b04b4245406780ce00ba681cf1b1a05407e8428e051e4526564ca897c9a1f141424546db8aa6343c36d4e978072010c74b501b8d6e199a50cd43f14320c32048c09129251b06a8586c095af29cc0548ad6a033577480c83b9077e3bc280cd0ff07763c3a56bc4b909662b5a539c4b9096629ca241d17723ca120a80bcc892c2633524edc0f713b540568ae9103077a3c4a3ced615046e04543ce8198a00b35fc2ba825527920ad27fdcc471b2e2fd25fecca318e62dd497d8bfc9feb1cc42ca49ab935606627f9c3990d4d3f9630581489fbf1adc33b4fd186ae0d7487c4faf8b1250da7cecc2317ea2bcc6a48c469f13060417b4f878c664fca7c2c94d0aea15ac88b49958e7226527c1c8612ab13dc67b892a09f031cbc39b873f12f93dee8bd82c102ea06624f0d51713c20662222c42f088a42fa7bbc3452d5d3dce05481089cfb182473e4f71a51218ba7a5c6b71e953da639b873f0e8625f27b1cd711c211dae2dc876a826704cc1604f5da92635f27acd22d1dee104c7444eed80aa16247764f4f8bb619b2033c99300cd3d1613e8fc89ba337443e74f41aae623ea79fc0cb0186264a280c5012695374e095851a955727746d792de91df2aac4778dd286e31bc41b846138542020c309492181a200744904ef59b5e10ba767d3fb113d312e2d88ece925f104477a4371925e0dc20f4c1e925b128fe9f58a3f04ed27de10b8c4a931b08244e081ee917302441104395872a26344be46fd91721bf42c88d9a90e31b7c19846cf8b2a27da0e9c15303a60084017436d86da1b3c438492fa37e24ba637cc6f066d3c6e2728cfa9e031c5c9594efb9aca31ea776d2550b413b8e33a86810ac53b561de94309d9f15c4a3082548ff715c43fd82509d8345447c8841322993ab69f882509d0b11ec2984e77ad3e17f273acd77058112be21580d2836f05ec4be84af0e7e06dcb184397872e019a738c2d9248909be13782989cdf3c2c81f915123ba41e2736c1e701a539a6a4b958f0531399e9fe95030fb602aca84476da7fa1db43724e619aea4ff272ec2811ef1395631193029c9f40fc8a8827d213d392613e90929c8b3aec1db903292e325c47464e43a09a40fa6fdc26d1bf538fe19c85910d591fc67a687f1202d19be58f85d7164519a62eb8b3e8a7319bc29c8668908f175c3a7884682c320644558e2082ab05840aa4e3986ee00ba71ac1e7134d38ae1b9932a9c5304441b54e278116389614a95be9c47186c4964e218bae18ba70fcd770585386616091e52bc5385e3f691e50256121270ac61b0891383695083532bca33fa705c11d023e435a003c0070ced381e7ec9029059242ea51dcfa1147645a22fcc5590bf1380686882c9208537f65bc8cb70986330a6eacfc7059241a26ddd0511ff20b2486e47778ad616243bb4d7d9afa37546dd4dfb81f21c6a6fcd5df205137ce8218f950502456a6f8cc8515fe12dc6464d79869a35e44094defa072102c8224ded8aea45c26f5c3210665379e88182cb216d2d76305860916b9270ead8863a8b7b16f44e1839107e9378e178831b044137868b882811f59377e31195e69bbb523c8d54dd7ac362f5a6eac40f1f0d373e058828489a31d34b7241db83ca076c11042bb8916134424341b183620aea6e6cd3d1b91372e3a187350d9137260f081d70441371e1ff8b6a9aef04bc6bb499592f626525f1c2e9178f18542ca46a18d421b220d7c1af178d114630d8450978f) (ReplayFast.packedGroup 6 0x59b414d8daf268607cc2ac90f0930f0a84b778e768f3b1cd41a3873d18de0cc20bbc23702ee1e746248e72927b0b2c802479d8f3a02b41e843dd87ba4df23cec0ad2032281c3ce493192623df47d5840d1f4d24c64989115081e45ba498c41308224442271c19902f224f47bd41f3a51a3562057c4e303e502b60578157046e24c406280bf015a092c4f640ad815e24c405f80c502ae02b411b89ed03da59d4182896f9d5626da498c0af1087055c0bb47bf8f0a415c2b690588f0b15ac2b3856520b51d067758ebf05963cb2271c7410f5a0ed43c241f3a05e07cc383904e83e7169c1658ee5076e4312057c0af03e60dcc0ad815102b2065411b8e7306620d1c15589d90f7d0f6e5f290f517ad0c6e6448cd52c86332a177d189186107ce057847b2cb611d40a8815902b602b41508e7306621b7c15587bf03e64fbc088928f2976498cb2b87dd247e143c3dc82ff053630b462a8a0e85570d1c125831b13460f6a0f9c0af08ea11ec0ad8331275239cc36f965b015a0a843df93ef02224a3ca5d92632cae1f7491f82ff05361fd415582ef09c607cc62c8173196107ce15582ef09c607fc1df81f31e260b2c75c47bf8f3a05c4124966c8f5b557c7954785a06a44c416590c68e830ecc1df85a71dba0b2c78147078596436a0fcceab185907ce271859b03e607e4630893119e519565bc8c7b060632da2e5c5cb19a914dea9e8537147117362bd94968b4f39141df83b31d6916762ed8dce815f0c14057453794aa54f20bbd2c52c2d02be0578377046e4b140bb82490b4e27b2230c253272237b20bbc0af258a08dc0cc8331061e0dd4150830b2dae4ebc1b992390e820cec5d48c490dd602b41bb829b075605dc0c4810111e6092c7bd90f723ca18f432a8079090a2554ad284370b3a118429b850f2186173433ad04322b609f485145cd8b9a411c332c6b7207d17362b593d3001a047c8398f088a6f04041be8537208619d47f6453780ea1e144458f4b0a6e4114823903f0aca1adc33245378b1201d43c187cd0f12225c3c091a5049a1a6451590c30a6e17642e682cf07c644ea33ac2cf22e209f485845d1a0a21adc82d4537848214dc35b853f1ff114de8a290b321120d6c6f24461831204045d68beb21863d2c1be803500aa01d43c08783233a1f3423085372085118642982430b125254822903d0aca403c42184608a6f00dc12885370ae209a4857437d9e263ae41678ea282df3cac75382cf1d7902be11b92c524721d04b6b816f015e152c2a7837d1cea27b447985a7811604520b7c237258a48e43a080ad06f60cec19885110dbe12148f28327049205ba24ec33b0662144436f965689372f545ed8bc317b212745e94451823a4dd2155c45105dd02b618580ac82cb45548208f93050e4282056c30502ca02b423f857d046e1a1c2b082aa88871af468184b319ea351467642aba58a126a0b2c0ad08f211fc0b292f701924ee20b2c2ab046e312433a86850cf602b423f82ff1ef615f496282370332059491c93af2dae0bfc221896f0937126c08a44e38b4e326467d8b99182633a464d819f09c5169eaf2859b196e2de46008c7b1952067cad384e3845257ba24dc2372772012406089ec88a3126c27184b319322e642288c1289c72de4600845118f5126e6488b91181a11463058c108887197c15084e30e121c4c37f8d1d088633fc62f8c97172e57946c744439b763fdc315829b066259b41248daf08a2126c6608cf318c2304c2218ce88937166c6588cb716f2300463d8ca90d1e4a8c114849a89c7143c6238b65182a308c61682290d22166c3d642ef997e33c42598cfe855711e4239847f2472467a0b7c5a713d902be11b91ad187502b623c847f0afa08dc91c819902ea05dc056918505c20cec056c47f046e48e40cc817502ee0ddc1b9847908e619ec3428675233e3124056832d255a351c13189e913f2292489581f1131102b6962823724721d040cc81751b3e05949d796d70afa197c150870709c602bc6188cd51912335c5eb8c5d144a2e1c6668a27144633445c7833f0eaa08a4ad385d30b9a1a444f6851f033e205c40d80792916200c4618203015a05bc15582ec815f02bc2878b651886308c1778bac815f172c0578b8e8b9733fc64b8be919f22e5c177d5e5060502be0cc8165258a48e43a093af0ba217642e58beb177a2f944c4898713162ed45ef8b512bca0cfc11495a70a3a067c4f68691102e206ca4580791006230c10180af1ac605bc155c2ef0d760aac2c480590f7d2e3e82a8fff05924382271c2a109c657944b3d0e919ad138e11b819902ca4b1491c8741275e138c6188c8918ba28945c38ccd19a208a4ad3819f102e206c40195bd18d259b4a47831f1c46301ca0a8cca89c70a842718c9717d22e5c1818cf889c708dc2718b7312ce2d444f685d92c862e3c90f861b2d09138e11b84e313ca292490f861b2d0a27b28c4cb6509c6310a4f2c4e3192a33845f2822913c9461695682e11a8e15841858686a3035af48c0822b15493d9613e8f64a30736bcb0d446b817a559c2355181ad7a2c0a7bbc22b1eed413680084111e753d367e384111e61356e01284671ab5078e06981e310d134be2f785e91a5e1d3a7a5d08120120b3c7e04bab8ad20da22e1c5c30fd91c1ea2386ad0e0d2ea6a2383d72b1e1ab447b4ba79e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d5205acf85015a0a8408085fd0c8e254432a943b20a23afc82b85d1162900c6074829b060e0be416380310e2e0cbc195813512aa1c1499b80b5266e1c5c26f80ad03b207c4b0d8df30476097ca1786b709f628b436041f1a66e02b43169527079e13ec1c7884883b304048a88f91207e39bc14083ab0c5902d6056810100920764b4c95b71bd207c40c384a5094e13741e7862d046e091405a88f104fa17643604245abc239ba018c545006108ee823915f05023e620d7ca3908163d1c74591dd1ea9048eb659620806305c4b0a82a10bfa0b1c23689fb006208ec1198329035e091429283770e8a586c4af812312fd091613985bc84770cdc5558518806311b40b896151e5e0a842fe810104764a7c95b92cb189e13c4397872d066e03b4256832707ee09247a089a30aa20ddc122849b06b20ed4323803108961e0c3e68261055240da24dc0ad0542126c57196ca8a8b02b40888113009207640f692852b6e37a40f889ff030e26ec354872d253d07c602481d910b103a614d830705f203a42a281f107a20cbc4a7832b065e0b1c24286531b4205c4b0a83ab020227648aa8f0d208227cc83d49d9805a02b44ec961b04be36bca17928d11e21b042ec89e493b302b45eb89d92a4e0e3c9b8884893b33e442099150929f02b408881132b6e01244a789d883e3122c0f88545065603a414d830705f209cc01684850ca636842ded61b0c591516074829b060e0be42a28a0f0b7a0f424f9c78528b916f6150965b0eca30d419b81710bfa0dd424286530b7a4a94564922122ad16f619b8daf148a27cc2de4a0f941e0f42513c065030d283e0898111015a0124a8f8859136f00844a7c94f144e12124a8d06f205a517477b454583e230d414d830705f2596c19b82a10bfa18b4b0d8daf254a2b248ab8f93050241020f8c0e90916044c02491ad2a3e151c42c8021136e0e9a074c29b060e0be451583cf065e00b409a96a106560b1c1508951091609cc0f8961b202605c4a238da10af61a242fd855d0b72151407441f1a7b2040401682a127de012494782372a3e4a3452881f1141e325a51cd07520724774782403180623a4a515d65b054217f41638101244208da18dcbcb17422fa45f5860b078103a60568c6511e2279418d8a2d1456323c63180e9192927960568c6513ca0c6e150831a93cb27945ae961316e528aeb2196130c163022075d16901d63e822e5c2a10b96311a513c4a3030d1956a1d8fb88997319c66184cb196d172e61b898483e3172c3ab81f10b3619546504a0f9932166c63d4a0198024b9465448078eb202b41508ba115ca2fa45da860b02d620440a0965916a20cb428a87190d962ef43ab8bb7100e2f7a4b8c2a117422f5c5f4860b12e118b6056862d061925c65f685d512e120461488bbc8783166c4548811078126de251848481270bc40494991adb60614049c0930441261605682a11f3925c60a48bbc9233283c48c45a7936e340a1acca0106b229642d3828112e12546056938f0cdd23c615085ca8d8331946bc8c8886b33cbc5008f61252236bc3608281201640848298fb5206640ec321811d00fa16bc1ac484997ae2e845ee8be507b621245db412384c6264409189848d833d5c746945d1e9118b6056938f0c5907c66098cfb03e231c231fc2a11a02325c62f86f10c7d19be5d08bb512be2f2c3058beb0b3622a434886c08c5b02b45eb8ba1176a257c5e5860b0c5a17545f6832f18ca2fac2cd83c7177918b6316814917810ed61508101076a19bc25c938b19ba175c66d43b5876a23c2337c0ad0542254405682a10cdd28964de89ea929f253c6f449bb9376180404589ea941f50ec50742a9a0960aa47dc48f191e228021daca01077e0ed48974a2396fa2ddc25b8ad2941f415c81b8ebf00ae5b5248cd115123240b2503c69f295d27a62ec8c3093a33b7c68184b90d7926de25c89d082f314642368a571b063fcc39b81788897112c038417398ae2c340b98af493133a1c6b18eea930f558436487ed003e5ba227fc4ff0f821c62329c4a10b26194c356495f85422fa2421d5130b451eb6140907e8f3b15fc4f74595968e2f345cf92fb177103ae075904e8ac316441d3452fadb64e841d440eb81d644fa1b4d589204d0c9638787648557257c90d4261806e58d42304237a2463c448228eaf22b507ce853827d208d05e626e87390b29041e5f4859b17d5024e0498325295a387a078c09b1b9902b611b810702ae098406280bf13da47ac0ba80ad275e07b4758852f0ac2361417080f10aae05e4b6b9239258a0a8418583330d5a5bbc0f987090dfe0ce406b83d11dde281a130c843020f0bfc0834177a4a601d2083c0ad07a2041a0adcf131d720b2c770410786d205dc11b879d032a056c9f2815913b20cc40a882ab06761bac13083ff130e02b40c4810120323e1461689891f0a379c78c8f13020e1eb23cec2a1015a0da40bb879d05c23c0480196328f3b02b41b48f010675138e9bc88f287b300e4a26436982ee04441b48177011602240128015015a0c1447983311b3e4794155848686d3138c0ad833b02ee353c0ac82370f3a0f6448086eb2d3e0ffc056818907a2568480c8101179629041b48f19104a3c4475c8ed1113a043a4c4cdf91e324502271c237275e0c141988347067605dc0568237033248e4271845702ea) (ReplayFast.packedGroup 6 0x79c16f89a6818f015480440c19dc243441de90b681430cc482f88f28063031c06080a10062145c61a4031814230f409980c70062030419880a1266e05c405680ef02cb1b7c38685ed0bea059412589ef061a576c9248591270d0596193824913de28d418640efac2a02b40b281bb01de3aaa0b2c3dd101d04ce01880c10536031c09983310dbe02840b881868267059405083ff0062030414d80c7266e04cc2e4871702023aac0eb8ba3298a49140fa81c7015a319415089e316e6365c5af41f59f920a1c7d941bb9d564914b0d413385360a84755837d03ae04cc92283bd076e586c18d8301100d061e71587170e1a17b42fa8373273a0f2c21785911b5e196c479416580620304050829b018e4cdc0568c6505422eb47fd85c90a220592050c03101820a6c063933701420eac0c381339e5e02b40808f4b06fa075c5d180550b1259e4099878905ce225c18686af0dca1a6482341af831a3cf20c3c171015a0a840c3870d2ca60f441e7857b292e17ecac788f30b7242ec49689870619061eb0a81bb07561bac797810106620c3c61890c9175a586c11d8df3248a36bc2b383b1035e434a050c0c102e2031c05096530b92061c14d80ad05420df45d181f517fa16540588ad316f62d646a48b6e83eb075c1df903f1fd20b3c8a941d79fda457416790428143061c01880c10536031c99b9615015a04040508233186a487419681150a0614940768eab2c360fdc07781228143585479780ad05423aac7a5837d248a090c02a961b01de2f5c5728b5117d2050479b88111fde3ecca3480a102ce262ca06418780620a6c0639337030e17244c241878062030414d80c7266e58540c381bb846630d490e832d09be140c292961b1739061e14d80ad18ca0a845d68ffb13d2311a079d2632cae48ba077d38f1a7e0c048f29368818f030414d8031067630d428980c701de1a5c15085fd06663aac4b883192c3503be34b85cb1759031e19d9615066602b418689b329de27f41999615015a0c344d994ef093203cc0778209054217f4063804d0e8a0adc3fe852f11ce0f2c7778eab1855031e15083332c2a02b418689b329de0cec61a849901e603bc10480c7064a061c2978943056e0ddc3a24187815a0c3406382a10bfa0cec61a9615093203cc0768bf909fa0fdc1e795e12d963282099cf4b06fa01540fa40d5a0fe3c44a2e9044818f0cec2848c3481830304063930b017e031401881ed1a4204cc180848b1a4207b40eb8111019208cc0568187136e0dd406a418783da4fbc09ad263295d04ce056830d03020bc44b74131ad8e0dfa063c29b018200c409883010262546c0eb8111093202fc06280c9046602b40638135049635dc0998601144e152c06a40c784924d0c300854901aa00840634135866636a4a7541318222126405f80c5015a0c340c082f129de1cb4921896e81ab0f3c8d640c1818200c409883010222044c06a893f0265035619886df0eb224fca57869f01aa04d48be40d5866202b4adb8de901aa061c02482bb10b104d621495ea8263030401880ad053604440898331061a1b7c6f196db02621c5c386937b2b2a277439f80bd090904c6056830d06621b7c09881350a22498a09ac2f72b2a09243124131a66e0cc406a804920320f440fc40d5aa3e0354045966c81d742d48a640c79a124d0a060c33b00630b4c18382f9053600c4075832f0656030461e80ad25e204d41ff917d0a220de40638939148e4e3c0b2870d0e0617b44be40c78a220ffc08080c71b5e5882063c32b07fe04042188bb12c41030606380c10226044497883ff015a45f42889597090a10a40989263048a24e4523871d13aa06ec2664245a7b2393c978866e82cb460c21840eb80620a6c18382f904c209141ff82c7015a04040758f8507a240640b2969f249224cca97848708a637f20b2c16528a241b4a2e8ef282cb40a480593771d7503ae19b82c72d3e03ac0b2841907fe02b4523848d054205c419b810718ca0c3cb0a82c706f60de41b9959d08da4e3c49c893313f612ac852834d0702206c4278a011be60efc11d8f0913ea3b820b2c2a102e2041c2188daf054205c408380ad06e6586c9c740ebad3e03aa083d6410af6273c22f86e281d704041bc837302ca109420c80eb1cde45447c88107046f0a0481f41078542041a0b2c33707fe0a8411b83210dd258ec7b08165179509ce9e08be684c30b1c05680c904c20f4480c969f091610ac24384f908a609cc6fe893284e740641394261858e044c213852d01920cdc20e92a508520d9c06380c1022202b41b9848508a6098449c9249271e24cc30088fb1bfa169c47c42618542044c2968765066e044413995e10702194c15484a310b20c8c1308960855357841c082a10a5a1d9405e82618c060982139c1011cdd09868a8914d015a319468183c10c7d09162898c3482cb586c0568c65054204040b28d03176a2ef408395f6846f05c41508a2508be34420eccb7f29163202074cb7d18fe32ec9e08cc8816b31f45bd8cb92782331a018c29b060e0be416380e9006240641e880b50e2e0cbc195813512aa4cdc0ec82372d42194c24342378b7a07c64738ca083b340641e880b50e0a25543878717022656dc6f493d903b25a84b42892d09a61dba0ecd01907a202d499b82a10202250c48c8e6f0c5a328452881f30bb2)) (q (ReplayFast.packedGroup 6 0x130e50f81e7032e065428044a7894e0eec1de916a894f445c1df910e894b4a6c4534279933a09e224eca7716062bbc9158b3489371d6c31d448dad7a0d4a225c7550d7505c602a8170886b15c475643f7933a0a8a1e0c03d280a06ea1becbc517722a244428bcc86d74f8498e96ba812302b404883598692372c186432391e627743b543218a520cca189d1e527524d8a10ac35d04290bf619082fc834f46b497b40a181422b3c5a882392dde2d5c0568a7f168a08bc0d38b55060a2d0c1a88663102a228ca7a853316922d4c18985d509be1be2189c0a12cea2b3a0d3c359014302845a8414d8c8604740a640a1968a0dac5a680a10cbe064c5aa8761045a0df45a0867b2aba2d5c5a48351102a206445188ab10162d4cb3e84df09e21edc5a74193845a12dcafd40a18142064c53f40a1a53e5a7c34b87350141064e191822b03261d8cb3e863b2aae137c2788b450b922d5c3958b4e83270df45a08b5303262d543b08da92aba2d245a28d490b9217545ab85072cad064e1be8b5316820dac5a6894b128e2d14090c7530d1e12dc30580df04560d140b6851f27e648ac40b881b10261eac42f82031102064c9cd8081098a0484189806900d6069a1bec36b169a2d141be83c1053a2d4c9f983cb902e217caac8381079d0f06aab8b55076b0c1c19d437d86d62d345a384b5053629fc5a2816d26d61eac40b88a7053a2d4a1b5c36b16aa1a7c3b0852b1b22568a1b5c36b16a61d8c1be436b86d62d121bec37d168e4a7c53f822b06460bf45a58b450eaa0d4c40d884f06d62d4c1da838125ca0a745a043b586fa0f3c5a3436b86460df45a382fd16960f041b58b4885fb0e3c8eb82fd089d0dae1168609076a0dac5ab933714fd0f065a293f3045a1d4c1be8b472aba5a7c28291d714fe4bcc5a543b58c12131a1bec3b506fa29fa1dac4b905422d4c2cd8f8716890df65a28325845601b425c8755267a4b0a191c32306490dae070822b06f90c961b58b53159e2d441928b4b0e62180caae929f169229fc11580e1168a0df69f98375ac26206c3cc884f2a42042a1b5c36b16a20c945a587310542186453f8b412aba555cb3e8b4916ae13c45a2874d169e56b48a1436b92922d544938b5506162d4c5aa8acf16a21a5c53f822b0e7e1cc4301955d26fa2d245ab85d52c262d121acc30b159d0c963988325253e29fa192c6170c4623b2190c38f06410c8eb028b5086431cc439f954a86371cecb6d4315815a4a7ca9342bb857a0afc01294ac85734d1c71242a9807e34b48cc40e3a30e038a119c23322c90a1e3a886f684c34404877840721f9091620696fe846708ccaba910c8467103c2068fa283f313c423189c50a621cdc42541f58892113c10b88b883e30ce417985ea837700f41284171806e505a0b2d5730fb904ce16694fe822b2d1c5e88bb909862f22083caa315522a645509603151d03ce5028da681df2dbc63c8c75062a320206bcaaf15062a742618ab681930d0c19f8c52809b01b4572403186ee013200cc03101ae024400c8301060e032407792f10b920a844fe826313f23f9452940ef80620064183809101ae0c04064829b0e1a1c0c978813b015a063c6328331187a59642b080ed02e204cc0b28e3722f604ac3f6804b1dde31ec05682a1197e05cc1a682910d86205a076c0ad1c51032615085f906760ccca8b80c925c607ac0ea829b1a76041c21780ed2bb236bc4ee40d78122006401880ef03d6035c079875925c634ec21880ed09fd03ce01880ef03d6024406b8019060e0ccc14d92e31a7649ec21a843101da11d4025886327521f0468840ef81220064183849c81af03bc048c019006203cc1808307015a0a8471a961502e20a6c99a83d70e1a1c5ca8b9287026608cc90e84ed022a573404888f70c6a035c1e58eef026b35f465041338fbe138a079c019006203cc0f5813500320c1c01880f3046604cc08a80ed02e258542768da903e904ce01881e701e700641808307006203cc0998171015a0f4434b818f06760cc43ac86df2cb2158477795610b865a840f888f2826702b418389a681e70064018830708f636a4b2b833a803302b4099830d037603cc05083ff0542040400c89fd0492092c4e796db25e258b4b104019815a04cc1868031053606ec07980a107fe04043ef833b06624de497885ed0e0617d438687fd02c600644d682b92c622fe4b1040f38376028401880ad01e64b8c289815f061a58540b889fd086a10c42ae8027049611d41fe935b05ed05260a48c7a81e702b401880a103760b7cb0a8e730662144499586df009638dc07941bb814203be0648031015a044416f836a814303bc01880ad054204ccb0a8171061a06ec2fe83d7014208cc90e84ed26160454048832d0fce14bc5fc80d707963bbcb118ca081af15eca1040a181de06ec0998031053602b43ef9379054217f499b9447061a05c4485870d11e6028471b8603009607e46be80d717f235a20fcc0ad054217f499b8c650b920a8480b41bb81de06ec119811501da05c4b0a84ed026602b4186803103d607e493182f7049605720fcd615015a0c34119811501da0ccc4d981f5a9de05720ddc13301de00c40568e73266e06ec23d847120320f448158d89194106ee0568e73266e0cc436f961501e638dc738804b030f237c6eb413385be00c2077c031015a) (q (ReplayFast.packedGroup 6 0xc340c492591fea069c38983311d56277417741a7a3ce069a109c8f70e86084c10581ef07210c4e31b83130c6e17bc2f482a1010635442f985ef06fe004c8f3830d0e060a84041912d258a1a8c22743138be617bc1bf80170bd21d6c15080830e9e26b431a8d37144109be2f983590bde04d41bf8015053a4de431b80bd23ce3cbc2f4875b0dd60a8431382c70d0a0c1417c83070e060b4c197832b2cfa0c4c191826f0a5e392c8bc95e111de3e847d28f6d0c8618b2137c5ef0bd21d6c2f982a101063da44be826f2182366c23483fa864717bc2f992490a5e09bc2328d9a8627020c1fc83131b7249244be8e511c623552189cbd72ae231ac84f41358e2e0d6405e85ef0bd21d6c2f982a1010618dc31284b10e061c4c19889ad068e11344be89af061a496418985631c7e3bbc09a431389ea14ba09ac3470aa6164409a8dab064635bc18996d08c6b154c15080830d4a4e8422682c2896317bc2f4875b0be60a8404186270e061c4c4d69019096223dc4d792fd061912c66e18e111a0e27c425896e71c8230aca1e8e7a8c4b0cbc05e835920320b1c2f982a1072b23bc4cb4391889a0cc21acc3d105ef18dc31a85e90be617bc15080830c4a354423d967d08ea11fc1bb83ab017a1d6c14e83cf05ee0d1c22693a9072a1a942c99031061a2fdc196818906b20e448ac8f0d214241ec8208f9322aa159c13d817087230bbc4b383db072217065ad904687231adc2e0904286b345343fa82ee85ef17a42f782a1010635445d882f702ae0cc217bc5ef0bd21d6c2f982a101060d641868dd30e9e1a944d682f707221b74b1e89f68c6b0b7c312c6350c4a0a84aab82f90bd2020c2f78d510d0a0c141d580bd0c6e2db41e78f2f0ca611349fb88f71b86392ca938061148e02ac6b08d411ace0e0c6a546358c4a1a1431a462d8ace19b445e88b70faa223c12985a128aa162480346258bd20a8404185ef1aa218943ad8637079e265431b875b0dfa18b447b86530c6b1c5c242462d8bde17a43ad85f30542020c3a786a5135a23a436e86db090918962f785e90542020c6a884dd869244b205ec5f305424fe40698515017a1d1c26e871313e24fbc417956b0c4a154c4bd88d88c4b02f426e82a10be6034c28a832f13e220bc3a3821d0eb64fbc3ee834927f21fb4389873d0e861ed46cd865d08ca188e1d483ce817b18dc05e93ef1e020a842f98e6c817b0f4415085f301a614543ad892b105e021cab586250c5a02f431181570e261212316c5ef0bd20a840418f8111ed188e02486228c4b0a842f981e101a5188e15085f301a6020c4d889208beb084410481ee88d31b844b084688be317c46c582e88b4f091ca224265904220ac41191870f12099219ecda30bea398c04d85a7067a37d416585a71c223d8ca1d45a78c4a0eac311834906e618b40698101015a0c3416385a68c5b08641a4815f23d60c32312c73504163a149f786230bea392c10c873d0e8e1cd43a1847508f612b4924830502ae1e92311c5f51b95137615085d127ca0a8416384dd1c223d8c62045f5869245dc17193eb0426079c47945ed8d5e1a622e8ca6128b506960d2934885631f5c70241a18daa0ac40d045c3835a0ca42e145cb99b21cac66844e1845e0d3440d8799021603846758ccb09c233822e1caed064d15768798338825304a48bf409187a20dcc04882df058e0eac2ae85bd8202169e6e18da31cb22974693455d87a20dcc1978de90e2e0a841eb83772a3e07649468da111b2152e24284a1079d15165d38f4889f300f413d943487070b2c7ef41d98b7213e20b9c22504522b7208ac57b06e6525a079c03d1b6103be2b1899d01e9035e39782f30fd903263b182a10106076406485ef0e2217a44f740c985421d8c93f81d9107a082c10282232af2137c2e4854b08a611b4278846f08e25a546d495610d4203cc2ae80250a9216541fd838311de151408a80d7019205cc07789eb0792097c94b454b8ec649fc41e82050416152c2ae857b1ce6121a2aecda91c3a502c48889ea8a973874a0582a1010615e42948999123507662a58763107a082c150808303b217bc2f487010c6e25f20ecc54b0ec620f410582090542020c70e81d90af60dfc23684790836424c29480132d4a250a0ecc2a10ec649fc2ae88ef09e203a43b1927f09e21574a0582a1095e20f4102822309be0764170936e83b3172415088ef09a218dc2a285a7291e0762268cc8118f213445b741d98eaa16f45bf8cbd033e07622dec0cf0d9627aa2d3cbcf0d6e3e622aec54b0aba165470e8763107a082c10482a1010617fc29485b92d4a40641bf89a9212516562bd90188abb152c3b1883d04160a8404185ef0bd21c047c082ea8a971d8c41e822324fe55e426f82a10b92555c2788f8b0a96165425c84b50aba333a2cac5950b4e1cac5978b3e8b4f2c042598b068b2b2cac2598b328abb12e425a8cef19264e0c67b454b81d228a425b8c9d195e32d49c18c768a8b329c64f872b18e514be24091e70909106e2dc841b23ce0dfc2ff80152d361212294c5b70db10516006806902891496012801504d61bd227fc3bb287513ee01a886c887b15e4b1d9591123610f2159c2c9056513e62bd841b0bf513b60f384e381da544226ec4291c75134e4a0842b0e2e4cd2266c717084a17f2263c41d235913162d885af2135) (ReplayFast.packedGroup 6 0x15a49a046258c3e36746e180551c2200e41a48e59077a18ac08080ad0c4a01c4357878910560c3416382df05c241cc6b586931b6518ae7088d9d1cb2516c6e183bd0b1200e4313850110d6168405588970faa53dc6d1462580aa00e42b48589077a210a30fcd55067a34f230ec2810bf315dc02282510fa620a446945e580aa17dc35b85e48bef0efc33e45f380aa0efc35b96790bcb494c37245e38816471a2d3c4cf291d155e0ce93bb259e309c46b96b900a2080a284c5670c561acc76785e28a030ef4b7341799fde3d147d9403582f23ecc01a8eb889c74e3c34f8d3e89a3161c1d985a28997109ca8a44b19f2a12c4209847922a912c67ca841322ba12c47f6847b22a912c62588f0e898715b42348778896312c4209915508da4522258d14f023e06342f29042893b15c442d88530faa22d424e8254892344dc201840b208615c424884b11efa11ec23684791f423cec7cd8fad08d214fa259c2db264d12c689b840321fe453c248847922ba0124821857107fe11ec2368fed229211a443f8a510957022c8e944a9808214fc9e98a310fa512762ed9564892344dc2039154891b0b3c2b68641236a216c42987d5116a3d3c43f44698fa2222c3e98041059e19043f188a0834b390448140ef8dae0692013c02701dd11961ae85a6889f0cf42614279849209e2224c0171ab5035e39f80d688731cf46a140f58c3a03d21cec2a10739106e19e84e2882f1b9c504436d9c5a28620e9c56506d9011e02381d287f3159c80d43f1867a14021b8c40d06e10e8e1e992ba82ab0894113822914d5025e97a850529ea08d4102845f0af615e4295872d012e0fc426d833b05be366204bc50508be53d411a857b073a15e42fc824909163c6c92e8749085e025caec839b02aa0cea1cecdad27d200621cac5bb27d23d021c8c4ad0956164c1d243858af6342a195ce8b1da209ec75c432398163e4a137c1f322bd06ae200843882f300dc0208ea282cb187c3ee8217041211241cc8593073a24b40d590c1235606640bc939f02ca0a8c3af826f05d61b2437e85c90d96197c1838301185a0c8c77d8cfd19850c8e32c878a835306340b8416582ca187c224839d07321f741048179273e085c0cc80f70422164c49690c12356155c2a88547060e0cac191825f220e1d7c13786c90dfa17fc0d4833a86470e1413791fd06450e166b2849d096a3034560922b19e10cae30f844907321f740d5839d203224b42a893ef24de09bc88343239da20efc8514313877e3c120b2c61f08920e741cc81ab203205e449691ab207e3c2c7f481651f224fbc1894165a0f20154899835b229e15ac01b8241235616042a9807d02ca09443e591870ece4db408b811d05ce433416982c082cb09ec0b2909e862709bc15141798c3e1f74104892d235605e429982a282f3187c2248399035605e480c8547235624b41c087dd01b2082410b819906260594785903f213e0134727827b27de3e42026c04d151505e630f87dd0412085c0cc8547235606ac496844907020e6406c831302f20c8c195835999821d5463d432b8c3e1f7410482170332151c8d581ab125a11241c0839901b20c4c0bc832319822c4463d955910c21232191c61f0fba082406c8449070224b40d58533107a14b43a5875d0a0a0c8c55a8a9d14da2accaac886127e50c8e2a885470bee0c8c1178353102e206c42f879906565b2c04d810a86573294aac8b0a864732046398c7d0baa45420bccbff161a2ab40bc94f5196105e61158cb10a6620f4659875d18ee182c0bc961286274924299883d0a5a312495b874b0a0a13c41898a2306462ffc64e8cb3155a05e46224323864631fc25b8afc8647147c19f94cd06a6205c409885f0646067c248877d02da2c5a191ccbb2ab22c3a189d249256e40648d68313096612d456d8b33160e124459f4313862629cc561431386260c8c6f88ccf064a2c62191cad701522e4a189c9151d150bbe17790430ad2409a177c56b0aee43fa137c75f1385084e13e8fcc841f0b3c88b41658c3e15446d78164834f17f41eb93f92466034a0bcccb3193a175465a40e9826a05e407483ff0856144c0d382c70c4e083ca1d900904260b844a64213870a410a107c2c7066e0b8416f82d3061e3e14797820f04a6409a107c7cb0f9a1fdc447820f0b425afc29e906129fa3efa107d0bd222e04cc7ed41a782f24062074c179060e0a8418282c7026a172410781a709e2142480c82a10c4e23bc0748d1714522a042688755253235fca1d8f530eee3df20d3c2a1041e0b1c0d384fd054240641ca420f81a613f428481a7a0320bba0bcc637053a15ec212837f002a004c23c847b08da0d9c18382f905420c1416384df026a17242ff8e1d08364de42db863902f20e943ee957b042208244f5883d05a606f419481a7271e24cc10784cb1941083e49996bd069a206c4229571082e02ac1098ac6834f3fa47058b9a82f315ec2128e1d08f211b420d940b09be17240418449034e23a435684a90956083c52b8179065209bcaf082ef98f632842658bca84df4e3c49995712d7a28b42658213897235b20d3c20b107a249209ac7170be60d642f7813506fe0a7431b8017002602f42f482a1010609bc18981a70e9e34bc31a81850745069e2f985ef06fe00549bc8637002e479c2f4875b0542020c3f68213135e)))) (q (q (ReplayFast.packedGroup 6 0x397c1008e5304ba369205dc1c70ef20b3c05d425d871a391c12e887b10ee21e43ea889f117647249ca8447058e376c39d8df6840339940488e5f1c9a0f2470984110402396a1e4c38d08da391a1c6c38d1c260f247298e4d08f636042618da48793104ca64438d807e1044b44425d88265a2a100c51f0d6e0ee425d8ec91755024612e838d012239946ab8e331c2615cc100425d9cb60e340488e650ace355c7198d2904ba394c23d846d1b02391c6d28e4d08d25a3a12ec51d081209741f0438d9cca0e34709839d8c3a07621c6ce5b071a209c4688d28871b147c4338e4d0d6e0ee425d425d9082215c43b968d09d6391c0e384751b0108062028eff07c107de6ab8e53081e384a0d5c57508d10246732825d035608040fb8091073a51ac1e4851f1c260e3472d8da5008a34a41de92291962118c723439d84ba06ac10081f7079238cc1ce8e12879302449f7439d84ba376c042884110ee06ac10086eb073a134c729439d8a3a100427442018bfa0ffc21184291bb638cc1e48e1283ef06ac12e809b0b9214741ce820107e61bac0fb80d3095e0ffc6ed8e531c660214b4084e887e717f41ff8ddb1c660f2604291a510421c2c6d242018136172410081f70bfa10a47094201acfe384a0fbc7290a3a07dc1008721261655ac67c91f315890e760d5825d220e510a0d5c2a10106148428e86370c7206ac9f7882f0af60124b3f888724fe5a1466f8ce109fa24d41f941ab9c26396c12e8ddb05420e741e48e33010a46944108941089e394c0d58d8087930a84a358423224e034a1cec6370542148428e851f073a2afc5608ac51282118cb42854109110e7604d82011c26396c39092d707a234a41de8c7a84bb4dec14e8e650b92026c1ce83c90b4a022c44385bb1c2649bc12e95bb1a5236046d28e5b059e051a2d2c7290a4207dc1008721157e47cc67343c9a6f60e7404d85c90e52148428e81f704021c8437483c9084646ac2d28abd23e6338a374c29d26f50f261e4930b0bf91696b3086e9073a4a94b0084ae87bf100c1ef444d8e5216942268c8a8b4b322428f8c850a3a321c3b181f8889b14846418c890a3e321417e8c730a3a321c100844d153e1ccc57f85a50e863232226c5211906322428f8c8505fa31cc0808697089a323425c8e4c8e871d840fc47338a3a321c28f8c85191208e40bd87328bc32ecc5d78c330bb63132223c6f105690e9e1d384470bc11cf6248915a8e6b58e48e8471da7020a8a388c013003a27b2387c8a72b56530a0b0c16111d519e649f86788e0b15c495782508e03020c151899d1d3d118643e84608dfb3fe479c82811f6915764388718888358d401b8440817b02f42ae44ed817a13b215cc0bd057103b605e80ec83eb02f40fa41f1817a07c22b0c0bd0ac1024e05e80928df302f46f146f7817a2642373c0bd21bd1b8e05e905e83c702f40f1446b817a11aa370c0bd1361011e05e80468dbb02f443441b7817a06da36dc0bd1c7d1b6605e8e1e8daf02f470b41db817a076a36ac0bd13cd16fe05e85be8d8702f46e443f5817a0fd2360c0bd11ed006e05e801a8d6702f44be46a9817a3532352c0bd11f51a8e05e8d208d3302f44aa4693817a26fa337c0bd12c5197605e89d28cb702f446d4655817a271a31fc0bd128518d605e891a883f02f420f462d817a23a2312c0bd10b1008605e80208b2302f42c842eb817a0baa2f5c0bd0bd5163e05e858e8a4f02f42934127817a049a28dc0bd0a3513d605e84f489df02f427743a1817a0e822f0c0bd16cd135e05e84d6893f02f424f448f817a123a19cc0bd0671088605e82208ba30efcaa345bda6e2118cb0e45a3817a0a8404191d1091e3b8a298cae90b362b9a1bac22b26090576117860901c20dd445340f781ee057226ec737130113265198f20895315ac7d74499844e08a4226caff015a2a7a21ec0bd08790f261ce80d2848b091489c840122ad0e5620e9690869709f4a18434984fa1782143c44d147d006605e8018839f06f40a081cf0791073627286d1033e08a440d88150f7620dc4518801039a4ae42648287249a047c2eb878c867b2c6c58f8ad514de211c59142b1845649449b542198b120ac2105c3bd22b502f619e834b017a11fc10c873504161d0c23c84730a6212b4725819924920c1c33d93dc868f00dc1df8db0867b398c72c8d271b4600dc6e180550b120cf41a48e4b1b960efc35b843b0b460b1c44a830d0f0e476219ec56b282101360268bca858b0b3c254421d86b601f4a3340bd9b460eac05e821d058e16f42e8421d817a086410e85d109320d242e880ad061a1d0c9be40bd872a0cf41a58429017a516c2fe80910cf61a1426e40bd872a0d2c4178429067a370c12183470692189c15080bd110e59fc9fc940b00f206f416293dd058e18946c68e3d1c06010408e835b0f3e01546994625872a0cf41d58dc30ad65afc44b87d5284a21f21cac3951aa9187e2b893ac872b48241ca945a8c3b04d41c243958c4e48241d58dc30ba239649f485891bb2368c2b594290ad609ec0dd415582aa2a04568434b8c5a187c3128e111a2634341a5861d1a690d2e10c820b06960e54a488d191a7209ec6b886488c5b187c04d86250432082c1a58e4105be344c68d862d1a6a0e549ee94911a321bac69c827b127918b63128d130c3e38447b184548c57) (ReplayFast.packedGroup 6 0x13c43958b8487c30f841858b8a87c32dc43aa86af015a2a1411783531036213c1e78381071e0f845c094c317110f865c58755015a2a1411783531036213c1c0838f17024b943d9417baaf22e243aa80ad150a229c40b8819118622ac0bd82fd16ea22a42cd87270d765bbc5c68663060a2d8a0bdc0ad150a2e24453881b109e08e40bd8b81298622bc1c08b75079a298cb7943db8bae0282162c56705890e7e35b8041059e14fc98787d10a7a222c02d439181e237ac31a4315862a0eec1dc8f28862b44541df8ef685e7164c1cf8449005d0b0676f84b91a0509e62b8853f0de23742130c47b08fe1c62125ca7314f612d456142458de210d20f8c2d30e75061e01b947682870a84041833309ba53b207fc04101fd04be78986f11e21048e3f686e30a3503fe29f87d30f461f2c42982cf28da46d427291ba8123091413040278ca2092c38987090e2a0b6ca9880910d0219ec0138101015a0c3417982f1187a03c4312861b01fe0f44239919f236e0fd4091961b0629009e16d86810e2a1c2438986510496009c24195f10dc626944cc82a281231c5438986ff14ca024207fc6510632050c012827881230b6c04887150e26120c01380ad0619024604882f301e1024634080910ca2092c4cc83f68123180c38480910e2a4a1c05692490ca20b6ca9887130cbe0bc431280ff065a0b744de40ffa48a3d845e5895f0d7e2faa048c2db236e194438486ff26ba164435580f104961c4c39d81852a621c543408463134a11cc2d1861b0c7e007415192870c4a11140c3402785b6009c04887090dfe07c2048c71507ca15f432882db004e0b0c00b824b0c365b7c01294db01220afc8d491b7003e579c1e7409188620dfa013c57d0ca2092c201809101e2194416d95310e2a009c09b919f056e04bc00f8025002e0c642be83e501fe092c33d955705820dfc1c88a111ed20e3c20b43918d5a15441fd961b07b6455c89a8f9308162f5a160c24b086238ac16090310d5a15441f083fc85833da41f58390812319442be824b07ed009e32882db058215f41f287150e12092c013843107de266404843ef8ca215f412583f70ca20b6c160802706320dec8754027804e0b6c18c857d0ca254c438a87090dfe092c1f782a30a46395413185630b8e11cc26c43ef8afa1012013c24b0ca215f437f8709004e0a8c4cc86e2804f148c01343e585b61c2437f80ff0ca2357c16083e50546148c1f7857d004e570a1f7c4090ca20b6c07f8d5f05820f9418c82a30e121bfc29180d30e2a092c3408ee3134a009c07885c726961aac1f78eb087cb1024384824b14b603c41f286151dc5102632882db01fe357c16140ff8ca20cbc19682c3057e007c01287090dfe0bcc0f882b901fe10243408700881319441258d5c81ff0a5c07f90ec84e30a4c13840ff8c2e03fa202c6510496100e4cc849a880302b415143f38542020c4cc43e1ad421c72131c28904c626721efc2952b5d0f26108871503dd02160428882871b02142ab42e5810a3dda132c08523e9083604288a48407021498f4201810a1ec20fec085040507de042877c83d302144444165810a2202078c7090dfe0ce2061c0550b120992048c2a1010618ec3708384808f193417540138122004c3af86c50b1e15e415080830ce2266435440138542020c04885790ebe19cc4cc867f00361b142c785ff084607a41e8829d0be2207c06580c3008e059447a80f1002603fa0f4c579085219ec2ff40918ebe0a84041809108524fbc443886f2cb21ed449396850c45024631b875f054202440f4842b0602069424541e9a7f20c1c18087ec812336a4048401380260a8404183332a4a078401086ce81230a749bd82eb0d361a746cd830729d902167268e5b03d202140c68d28810b07a404280430a3e0ee47668090810b384c0f4808503ee0eac10041f7810a07dc23c8e530afa14849f784c703fa397c7199191281d07a66c081e9010a08346c08e5b1a520ee42b4851f00720dbc4138867097a06246d2856900720dbc410885303ee147428f8147058e391c22e81172979083623b8d8083fb07f404241f983f21cbc1c641f7810a0f246c0847d079236041068367010a147428f81f707be397c17284771b4a391c385882110a6116c22e94830c7a045c6fb923122ee12ccb2491b7275233b21efc3c91b0202141ef84771c8d0f7e1068d5711a6208442980850a3a147c22e9483022e37dc2598143061e1da46ed43c99cb60f24723820d06ce355c28e856907be07dc72981c710ea47521efc46f01090f266ab820d007e5a0c42b88271cb60244726420d841a393469483bf1cb50e3639685bc84bb02ac050420d83d2384c1068e4c84030804694420d9a5236040428201ad0e07f62398e4683d3021423f8e1281230ee4106408584ba08046ab8e650122384c024842703d2391cb468855107e12ac0f68ddb010a4a3c71941e984ba02442368e128123097426f8e650122397c2b682011aae14740fe87211b4a01140f48e47071a470c41091a507be38cc21084cf03da2e14a45844c871b07a472383ff080638cc2d38ddb04fa11c46c086491a520eec72641e9808a1474b46968928320ffc246849d1c663604165808d03d237dc05694c084bb394c0488e5f1cca34a472d86f11c9a1adc28f83bf0976219c4328893116e444a100ce650122)) (q (ReplayFast.packedGroup 6 0xac457384b508ba11d423d923f0e5e49645f4445d85622b9c22e8be8896b0ac457380ad151a2fa495b80a1044e5bbc0fc8bf117ce067c2728bbf0ea24f0425a88d50a32197c28dc13b1a1d0ac65f492b70142089428d8bf1177e2fa428e94f3103620dc9e084e50e564aec04d85c907a6102c5f482b117b114760fc8be68a37555c5f4451984ba029c5ec43f1a08a3d1c8089041208e539c8c69394864f2cec3348ae8855f53ccaa092ba832f19ec3ac85170d920abc93140cd809213440668326832b02b40cb819507e10e1ea1f83868a0f19ec39a44e99eb213a2280c75f0026184ca5144ebadb60c32274ce8f125e3c9a26ec58909a9136686e8f21285a414226bc0ad01061c4218bca9b158a0c5c55f44d381b207ec8dc8298899f047486844bba83e41e21e4c66319810a1e3ad8286847f15bc2a1823e872f08241e443498ae20d220c1c183072d09c601c8500802b0054267408f811e09c2224c027149d061e0228186805700ac224446b854212ea207c6a1130d0f8627a846a86d7135c4f0427f84fe0daa023c64b008d0f5e6da96128563141421840e580da03940ff82b082f705ec58e420589e23ea20bdc3d716464adc102817b163d0f5eaab8b1c840b2c741508a6f053a2bac06f8aff040a2c843aa8ae10e3e47a40644205840a24a41eb876319c90816494820507c10f5e00982ad16161d7c14e8ae12ac63bbc9d5827b2aa647f49bc801d0ca90bde17c84d8855b0ab41eb82f702a60a842bd85ff29320e741bb8627122e18e431b8205081e137c2e484d309d2146426e81e513564602274c4fd148913762e58c88881f16dc2078301060e18d436b94ec881f0f3c2c7840f040e121426e82ff0ca513762db830d09b342eca76440fa8160be432983fd09090fde2078fe0855b15ec156857b06fe005c51783d705d604d424e82e11c3a502c1fb830705f203a4356852f09420c1c074967d2ae2578465043f7860a0bfc60b43d78af6173426c80830bfa0f5ca23958f0bf613a426e91e7235a555c38687010546441c1089129258a0f9458e83fb07ee0c1cab895e089bb173426c85fd0af61374274870d0bf6563c1eb80830e020b7c151821113820fea26ec4e90af6563c2fe87130d82152c2e684d9288e15ecac784dc89d31c5c2fe44dda1ae0f3a26cd3350e260062268c08b2b85133e012808b0de9131e2ba857122bd130e117822b1609116e1a992a108b50836358820c897f1a745e344bd832a065c110403f807e35fc75980331e8502564ed802f012a1f72211c55d06750fce2be865107e5048e16381231d5502360468423215620bc25e82a1026a020c70e864e897b108c2dc85fb0a9e511c41790ab011a193a04ac095044112ee30c86172acd045608a83d0896b1d44a3a87b689670824ab442c5831a0efc16244af877e1792256c3bf0dc912ae03e934c851f263c35886b50b5a16ac106420381865a8a028c05100a6080a100c2010fe60a3a24cc1571ce5054e1e883731ce612640af815301060f442bd85fd1c3a14a4a4c82eb093b035ca76449985420064171843c84bb02a412e448d8a9a2dca244c68b0d9a19843a68165295107560ea81df044111de0228e9688e3010c020951c88df555c234d2b70675117611c93ae83f313c40fc445b8eaa1d44682444d967633140368aca888b50ac29f4181838e032205fc0bf03021b0a215c6f90db10c7619c831d0a35108600c80d2882f266c755440f876e3fb2204c6a303c21b72127c055140501fe028807f049d101625f91f8880709f462540bb850202ea1fec2e124610fee38988f321761b5a102c3d107f604d448f83d107f659f421285330c6e1d8c31694990e6e08d410289ea87f71334295875d121d0fde06988ef1d163e440c68f36872b01241ca43ef806e3c421f5cd5f23361bd21f2c21113190f863af8ce48797260c4b942c3a7a61f4c00685b2855b525c09a949882fb0c6413b808b143a156413882c32a621b6400b817d0c4a0ab219ed3d523461342111c1f70f4d081ea05936e807f00fc01c80451d0505ee375862715c2175c0648aff29e620543f5817b14de0cf4053828504be29120bdcae10bae032424c8aff02f62a5c39292d282f7137cb2d8b1c829f267c067c135093503265c38b7101921d540678ad5015a2a141178353102a228cb778305171a2d8c331967509be13c43db8b84819f03243aa80cf170608b43f2835307962dd2067cb87029e0a8454280cf16ea03245b8817b064a2b520a7cb71019205ec56a8755045a0d4c0678b75097222cc5c440cf970e555c5c68207014103265c58b8704460a8454280cf16ea03245c0814f15aa01b407083e1171a03945b840c987c22e340678b7505422a140a78ad50ec259245b8875123c2032493c8b690d4211e480c43e18a0e59f2067c95b2cfa033c33c85e90bde18dc1edc9af0a4d033e05080cf1719088e5c3955717162e1c5c68223029e2b545b8822d07ca5922111cb8907b62e32067c20717060a84299967d0ec62a1411184df09e22dc45c2833f0ea223ac368872b102620542e488a30f6e197c06794a30c0623fc5c5420787c22e2415095790a6659f43b18a8502aa2dc410384df09e223ac19f8751170a204c36883eb02ca180c06743eb8d1212b423683d087c30bf45c08b7107c22b542eb822d110a2a14b2d83e589be) (q (ReplayFast.packedGroup 6 0x1f2c3e991871052017c83e80550712096412d912105ce14f42c6858b01823fb40429155099a1c5c20d814ba8de17f2042d07d00aa395c2ba803704a61f4444587d30f0e025c07f866d0cd64524375874d0dda1abc3298765010a1b542ca867c818307d415182890046013c2ba803704a61f2c8c3805f20fa015412d858104b20b9c3e9882901060b7c0ca8e791f2a455424a96a3214643fc2dd88fd052a44142bd841f097a0c3202fc02303ea0a8c144804f0aea00dc12987d310521f2c429918727fa0304831805f09763f0473c907b0296065420d96731ea9052e83d81d908ea41d43c8907680bf017c2dd809703ea0a8c1448023009e15d401b82530f96461c9fe80c120c6190c6e087d111161f4c3d187f70b920c1416f91811f8204cc08e830f04ee493c7178f5520ea01e40a5866d0cd636f41ad87f90e9a071c1c6405f8046025c0fa82a30512013c2ba803704a61f2c8c393fd20ba017c18282df009a09ec7aa93ef0931017e04b81f505460a249fe805e8183008c04b81f505460a240278575006e094c3e5918727fa0b4c1be805fa0ba017c13d8bac80bf4ff47aa8c2d27de0ef420d404fa102411c8ae8c511e25008e0fa82a305120b1c060837d0046069c8234023804607d415182c701820df4144804f0406017c7af90a320ba17cc84f4203a7de113c0eb8203059e3f5ca818fc084074024a81902680bf013c01181f5012e017c80490431e8e17cc81f405f80be4124545405f85460a24545827b1eaa080c7ca404f804607d404b82a3058e03041be8eb9059e3a8c0ca832b1515008e0fa82a3058e03041be910705120bbc0d382cf00463b0c7518ed1032a04ac7458439092a013c02f8efd074a203431f41a7a102457478990a700aa4ff424a87db1f3220a40d3437d8632138c717802501ad069e9f781a722060ffc73f402385de030416381f505461724167802320fa3f040ca812b1eaa035c271910720ba09ec1be83bf20f1008e17780c103ea0a8c1448055095a4ff40119187111a056a256c2c70512075c0ca812b1f2a035c24a84e32145008e02a82ef0aea0b3c06082c703ea0a8c144858927fa461c446802319a637fc88f90fb1fd24fbc0ec812b08ea3e448d580d7092a42a4256909e804707d4151828927fa1f6c43c882900aa0bbc01b84a9059e198c46890fb1fd24fbc0ec84cd08ea3e44899914d1b72451c053802289c70a54256c6c125790bbe0fa82a30512411c80490431d724ff48c3888d207e056e35b84ac81830b1c0fa82a305123aac0ad81951cf212bc060803303b211d43fa84e305de4074804904120721dc481e44e380664354840915922761dc48a542ef859643448318203877e1adc3b640c1895e056c163803f05de379c1018503059603042714503a10245747338ed489c7434483190cf018659ca101c2ef2756411c80490410406410a123c241048e4072257cf99121a3d1a24cc1f520320b1c15182891f0a00d423582530f9650ec8c3841a88d740fc75c8fb3208e410c2579008883743fc83593fd1de106560f38195083510f650b830c87bf1c4c21e41f580321c4c00c82e10879025e0fa85052cb6025a1edc5890c550e9e06188be812f07d4282852b0a5a1cc410480971d3d07d6aab85fc83cb15ec93e4197a29e40fcaf0877720f1048e0fa81e5261619ec3ac808306160c1c18082a3032e55841d39019185a0f6c0f393f902450f6e33d8a070106065c98581e503ea0a8c1d3901919420cb428a92dd08d60f94245801d0cb50e9e9f7857b0a2a0f94734436b9d723c4c167815b2a2e3a8a158c4e3009a3c2a0fac67b147a52ba0f2c08306d6140c28b84df0cf61d640fa86170c6e1864197832d03d607b40f283df06020ac4b0d8eab173907d60fa969686d7020c28386370a1507d62f785e907b504be4ae8120819f04bc786408d80420e9a023c5210a3a08c431b8047019e5bac0fa808d1211033e24c851d0a42149c31b8231275e1a4c0678e1c808f18dc31c80470a3a4adc118830b060a0bfc24c836b23d65aa475594df0f7257846164527893248e2290c51d0a3f02b404189a0808f0c2c1828713008e4dba28ec1350a35126609a84988a370c1419d45198e2617fc2da820785c21c4c6078206858715c40c682c32721142e2f785e90d510ac615885ea89e708b47c19472860751a4a7b915a828f4a8c40c88ab102a1fac40d88450f32029c39187570bb20c0cb088f7f25063dcc317860501b6051cb1a883b082912d62a485590b723852235c3ff1eb90ac615e846b0dcd09ce02a8d7504b1073e0e7915e833b06743698264839f1fc41408f6483974f24a3440a197d2555c05081bd039612d4546851901a60ac45f0827315ce073c5f784b717b22fc42738f9f09e22f9c9e08bbe896b073c5f7801904e62b9c1588be10cbe064c5df41cf83962f640508bf109ce06f41398ae70d2e2a341838519175e073c5df40a181424adc5f441cb97d24bd45f884b517de142cb2480a1177e13cc0e58be6896b2efc97a8bf10e9a0ac45f0827315ce12dc25a8bcd02da064c32f8d9506e6146a25ac2b117c209cc5738bbf0fca25645f741cb8ea209cc573822506a62054451881b106e1eec0cf84e5100a581c0e5865f08a604ec3ff4273977e2fa4b778bf1256e02840568a8d2e0e59d428c84f104e5117627387928563) (ReplayFast.packedGroup 6 0x1b443a6868d0c1e05a4073826481a3409c13e830f059e21fc01e87d30f4646ec87c80d12352114485b40d1a04e4dd408e82d3216d03062fb90fa817b000404bceb905023c4204ac52b096614b2044cbcb177a4a844598bea810f0edc2204085a2023c4427f904480cf3c4475c828104fa553474540638092034202fc69100ad016691c80ad0106019c4c9813880af112ca3e9472809b08bc54540478ae234aa012c4711f61008e74e82c91db5006e9028090802f144465040138f56217c46184f32582015c3a8833f2cba55640c9868f0ace51542c38661111a223c41687c506be22b430681e88003000431386390c6e005c1e880130e2e39e480c80e912160ccc0de927f0a2613f410389cd0036008c6168f85118e3f3c3d4855f0ee63fc2011c7971859006e37191e48027005c000829d0c6e18e409a804d060e0c0401280012cfa006c09a804d060e0ccc00982a1002e0f440239181203218dc31c80830b92197c2bc820709de008c36286350d9e10bc365838107a631ec02c8ad9069a0e6455b881b195a213c21f404d800259f400d8135002e0f4402386370c720134170865c809b4924245812d05be10f4186831d2db500962408da92d2a04b427a8c1704363c6a00dc01b00270004150844f0026005c31b86390cde0ff4245401b80020a8400b83d1008e59f480c829d1ad2328477a801a802f000409a8025002e15ec00082a101060cdc19d830705f20b4c0269499145e3874a0582eb13d606c43568211036a060c71c404d86e6009600082a1002e011c012823d073a04d4b3f857b066e39cc19d82e1060e03a424292a5009a000414e86370c720a8404185bb23fa272c35983e0809b006c4e88323271d009600b8025000204d419d4025800203a4b3e401d855e581c260872a803701347854017800218e493f801d008e4fbc14e86370542189c09a839d002e0b1c18382f901d2057c19481911e5e17d45d884f52d4a006c17592bf0ca6009435382e9055a36e4158893306462ae405584e0804b49240cb401b80020e7414e801d27de005c07483291762057c2fa80990c6e18e40c884f505f24fdc18382c724fe011c0de857b0542020c39b85b7145e2f8c2b1837b05e649245cd8fe9023a433200bc001073a00749f782a10106005c00d96a501f603dc2fa4017800204d400e857b0c6e18e41508083084a18b470e949906fe14a400b849c8037000409a863924fe0074023829d0c6e0a84313801b0cba0c34173805f070200948158a350dc646a2012d03f1e16453c83c856b004a297a02fd5db2bc2454c66183c91859006e00081350c7215ec31b82a101060c0402f8381097e006c36b89ef1b5216eca76405f800218e400e93ef00c615ec02f406398da5a5423f94dc80bf000431c927f008e0a7402f8301000204d431c927f008e0a7431b82a10106172419981ad00c61b3c4d786c50b761b5c8654063854246041d08a370d96272c32f8059009b390c02640599df62b6402c8cc280bf3bf478583a11a7e272c1954025a30200944b28aa4804b0d3440d884f004a4b9455f806d164d00965778a91064a304a00ec001026a0eac0de857b000218dc31c82a10106189c1c2815300be10940f28e1d281618b415694990a5216a4043801d096a5a941c783930412085c23691e90a320bdc35683770d5e0c1c04a811700c60094823915303ae0dac2e083472101009679783ab08d600940eb836b04820b3c2ba8fe71fc63f041ae86410955018e0128bad01562a5200ec3cf00be021c00084251c3a15ec15080830a52526415686390c6e18b40a9829d0c4e47a44a984df075611e427e846d003a018c0ed40259e5e2e8c042846a803b254c8f5918107023cbc0de801d004a5ba424e82c7065211ac0448085810a3e5433b8f54811302f404b808917e502f608380ab1779025e1a9881b109e02245d092e517b90226055827b062d0216042854501121adc2ba8f3b2ada3e6a044cf5b0eee3eb2043c0010c7215ec31b84250c5a0a84495804903c60f3cb42895280bf00042bd86370c720a84041805f125610a43da808701125a1470e83cf0a520ea40f080bc80bf00040a983850af618dc31c82a1010653742fa96a500be0dcc70e940b12da17fc294851905ee163c1e780970db60c1c2078142812f5a542508191061902167d08f490eee3d5a02fc305064101663f48b3880470004150808300364dba000c00107a207d42bd808300be525c2fd84cd054603d438d888707ca07d400083d10af6017ca4b85fb05461c6c10880592c1e1c34266802307f5017e61e800080bb01542544059804600041e881f50af617f422f959102a6109421482a3053217d419d402380020f44487800103ea1a14386870305be0f44266857b05460f3c01189572b2e39a2011c00103ea0a8c34282df07a2133408a959706ee1214b0784670de9003683c914f27fa3c2a000c00107be0b84000c2ef03ea0a8c1448023009e15d402f8ec31e1e000475182df032a39e47458f0d007a094c3e587d3230e4694429882929a65a8c0068ef103b211d478282571e11000604b81f500be3c3c6928ec305460a24011804f0aea14fc3e587d3230e1e8c41494d3001a017402c80851e1a00046de854d038e0704745822327de36fc7784085899a1c5c0a58ef080bf07d415182890046013c2ba803704a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe41ec8072837f12e49e740399e8e00e47cc81bf1f2100e60dc83672ac63a2c1708f9500023e5c7a38577007e00e435781891eaa030c18685891cfe0b9c26a85d914bd00e67c881c31f323a2c0c68f3703723e541dc83671d1600e4000847d1eaa237c1ed41c39e8e06fe00081b90cbe3a2c27f82fb058e2e8c257808f2c3506e67c881b91f3206fc35b8f94837f00047cb800f1e6e06e47cc8f470a7e2e8c7c887d1111606ac7c78f750a721bc42368f9283733d1c0078f3703723d1c0008f95001e3cdc7c882c91ed606fc1df8e8a837f3d1c7ba857d001e3cdc8b984490d5e06fc6d88f54837f009c0da961a837306fc0dc8f74837f3a2c0df818d1f2106fe9e9856b1f2906e608f84731f1d06d618c82db0665023665f95d1015a2acc05487d925ae300c0708cab198a08a4a3988150fd64e048d5823907fe39546ee825f0142493c0dc859d011a0f54663419b8136040c0f7819b03f906c61a28200834f139c1024197844e08bc5b74191abc2174477e83b31e1d060e1d7800f07ee3a8a0b8c367001d05a67008fec82cf36bc851416382ce05a43ba415f877a002a0a9c3bf08da451c27d847922a5052e7a39045082641020a1c20b1e2104e607683bd1be504d69c78088825b09ac15c4117a1b21bca08ac2e10031043e0bd81410191041e056817b05422f6c0508bbb097222cc9f940f792e60f2c4bc40ed812e3a2a074cac906e61af2007c00b001e03a483e847f21021adc804800120fe11d483b864101823d54a3487d11116386c23d907a81d30b7c07b800108ea03b435b8107207a4114320810f0dca224c4458e1b01d1043e08380f7077e3ae2083c0f701da000408380c12c36023c0498037077e056c1c1889721a61f54a348f6a812702f4745408f825639c418c81df011e024c15e410781ee03b435b8001068e11d40608e8b1e123c44a3486410fa2222c23d8e1b1e1903b600080f708fe012c82380ed01ff039c78940ed847609bc0f380ed233503de000847f01ee03046f940f7a2b6395c8ae904308ea452406086411f2a51a43e887cf11162274258847b22aa386c14788e081eb1594822400f8016003c23f9152801f002c07a824708ea000432f914f20f2433481f91510fea159c2c4847b228e0d74321914d0de2003c15a946d226622d401e88530f8a3e44a4185a9083a101207ac2df08ea0004025812b229e41e481f914722a2159c121858901ea03dc23d8163297a45340de8f911d821bc4007803d226609fca55909e81ef162412185670002454423a9147031202b40ab8f0b006e11ec8a6800f226625147c88ec1050205c42cd87fa81eb11d48a38641207e04ac32f80f505be11d48a386410002454423d94bd229a3e440e58e1a81eb00040ab8e71018211ec8a9914d22a23e444ba909e81d311ec82040b7a146429c35b909e808f5a5c1f994a2801703a40009101204e03dc7ba828128d21f4c3c7800b21de47ec05b81010546409c000910101ee3dd4a3480f50f95002e0009101204e03dc7ba94690f96461c005908f008e36ba07bc00b211e409c07b82c702fa42dc164811481ef000488090271de200dc07f81071de203fc0f6910301ee043a08ac0c11fad03de28880f70675043e005908f011643fc8138d4f1fae0b1487d40ff8016423c81390ff1de258d43e8888b0002440487e80ff2206238c32190b705a605f207fc00b211e022c81390ff1de258d43e5918701fe1714000842d1a9e3f5c81390ff1de2043c01390b72362063487d410f81d2000488080f70bc1041e23e8fd721f6406416140ff8016423c023934281f734c440b88c306a903de77880e921fe409c16382e12c6a00643e582a301eb461c02340e9800243fc005908f204e189c1508a5b1de203d4187829d1b5e03a4713828726865a5c18c8db7216e3f5c16496350f961fdc099910305c250fa07ac6270016423c927821f01d3000488090ef0b5e409c7ba91fb1b25011e144841a8017002c000910080173bc40238f750016030616f8194808f409c01b804704fa15c4a58400b9de23f5c02385b1204e09f487f94f70f961f4c8ce878704d2002c06040d18bbe12242cf404781a2011c7ba80e905aa0652074cfd701ea440c0688047061e409c13e80f701d243e207bd02710fe1f4444587d30f460b3c020857101fe46ec4508bfb05a62e9207ac0d1061e409c13e857105ba194487f8fd700820b5c15f906b05ce09443e591871c0a3bc2068c30f204e42dc0688fd70592047407a9027008209f42b882550fa61e8c17091c5066103d681390b701a23f5c020827d0ae20b2412a87cf113a1f4444580471eea0c3c881864311c643f40f683370dd6043c1ff842081a3011c7ba81e7061e0b7c1984047808e440c17090ff204e09f406840e78b120efc26a40d19de241ac2c4901909a9011e187902704fa03447eb8047216e0b549af82e720d63bc468f87cb230e381487f404781a23f5c813803d061e16c413e857105960c443218255118a1f3c44e939521fa07ac813857104aa1f444458e0f05be0cd487d86eb07f2011c333860b0ea60832068c07b204e00f418785b104fa15c4167887f118a1f4444580d1037a06fc0e180e701d242dc9fa82b481d30b4c8d440e7a04e21fc3e8888b0f96214c3ea87d3059e09047078fd121f21904465811f236a22843e187752aca) (ReplayFast.packedGroup 6 0x3fa2023c0450072078c0238413000203d4002961b0086070c0dd800b01023c342368f0908f23c2c0d58f128103078c02280390086070c00080f5000a586c0dd87cb233a011c0678e090682539c04087cd111e1f3c44e800b0482189c07483bf20f23b042c4828d08da03441ae914681d3010c0228001000a586c0a281e2819f010c0228001000a586c0f18ed1213e02de1df81448103011401c81e30826010c0e1800101ea0014b0d81bb0f9a223c00586270a7616c42e785a11da2054c85040478086011401c800101ea0014b0d81bb0f9a223c3e7889d03c6189c6c991c10a763b442d083bf213d011602280470016010ca4487d3105240649e7407985c60652022c2a10002078c021800500f2011c02280d307fe09f400586271da209c482e404584fa002c02280f503da23e4206870b05c2417476895530185011e03c80050086078c00080f506ce020413e800f1f9202dc0de80472ada11cc84e404786ce000400781e3008609f47e4857d0592422c0238448816f0004067847905420e54b1c8049016e020c069814f000211e447c8a5b01d211cc1b98e4f0a020b0491f8442819f11e4b3e40b7810606cc95f931081030d9c03c847905420e54002804303c6000407a8627001e00d412887cf0f9a2274447808107fe4ee41d596bf20ea101c83d4081a38e0d2484c40798102001402181e30c4e02dc08d803500f2002c1a5810280f3046c01a80010e6a010c0f180f52c720a843138049072a047c13e85b104a210d43e587cd019e4674447952509265afc2d0853509b60ffc2c1806300f203acb3e8267172a482c55c411f9f92429c85090990b5e101c13c411b801e010c02281e30542189c081827d16d60ffc7364103a14e428420686f103a502de04080050086078c150862702063a841ff8427001653c44118825111e22741a480b70a69040e040800500860004150810302f209bc26588cf0015040e04080430542132ca8a8dc70015020600282a101020e542658367001e00d402181e3000203d43138103023607cc89d91591e261314203849282370b3c29f87cf113a047c37884450236150c13e85dd080e426208fd0bf1e19046e16782450a861112081c0350086078c00086271fe205e47f18feb0b5e0912040c0430206078caa985b10101040e80a82cf01820772040c043001601140f182a10c4e4054aa983710806354c1ff9514800b02040008e272d2e296c9a1848f0ab2152400282e10d0d001604093d92686000452d848f1c4e5a5c150808b1b6e040c08d85511b5e010c0f1803527221f4c3d18829000a018c00581dd202a0ef490091bc800b0ffc002800b03ba46f480a40058756000471396970116296c1508083009213440de81ad06320ca40f08f89061a06249d780050d26060a08dc0810002022c9ec8a5b2686389cb4b848f0b5236bc1508db70206010c0f1800101ea0a84313803527221ddc3e587d30f9a41d47e08ec310a620a444795230b42002c29e8063084e0ffc83d827928364204239907682070b1ca1f95768103010c0f1800101ea189c01c828103761f3c44e85e3010236bc0a28f04810336bc0218627000203d40f18039050206ec3e7889d0bc60c4c89940439d7207bc040800f1f66002c02180391d7200cc14e800101ea189c081814b1bde0824236888d207a0d7408f8daf2022031cb5c41038102003c7d9804300723ae4019829d03c6000407a86270412223444b8891234a22748e090111b5e402481c824300aa21ac52f91751dda0d6c03e85af07c60044082810302d6184408d81b08103010c75c80390002189cb6682712011010e02180c11f65010e75c82a10406132c005804306ae07f404d800101ea189c804824300aa21ac52f91752d7e3bb4138816b05120b9444a83691b5e046c3ba80812021080e0fe82030016010c00080f506de208c44786270411080e820820308e641040f182a1072a40e420385af040607f400080f50c4e40f410285dd0dd6081c4468209ad7e4022103c4c1234a214ca018791202206d480e42059132226c429888f11ba506a101c1fd03c6000407a82a10c4e411c102800b072a080c81c4205a08e04ec021856f047e16c41638eab02fa4042101c6f10b5e101c2ee889b111e199429a41fd9d7207be1df903e83c70004822800103fa45440f78f11007200f42b5862720fe078c100c00f1fdd07be00091511e2200041df80370ad6189c83f877703c60b1c0f741fd808a15ac000862722a20ee483f8d232d7d07be0ca8fee83c70efc0c68eec828b00e431394690f9a223c2b885a10a76364c3e987870386003c01e81ef03c607f442e8073015205120fec6272d7e07d60c6907883d3070c00781e903df00e4a3487cd111e15c43138fed2d7e3f020f4c03928d21f3444787d30ae2070c005803d0c4e04ec0f181e90b425afc29a853b0a7a364c209907b20f211b43f1907683d33c3c83e861f03cb06348a741e3859e0b240e1803928d21f3444785710016189c0e596bf0a6a420483186af03b315f422441cb800205a48ae83f30afa5a5c22441c386ce00e40e590190385072e14e80010c4e00e4b0d8df3012e0a046d7907f240609c20e1c00108aa456c76a8f1081eb15ac07a40d181a21f120dcc7ad201100fe11b915080733a2c7c8803900aa3d5201cc1b907763d1c2bb8367007e)) (q (ReplayFast.packedGroup 6 0x2a72062c003156d02de0018a88816b000c55840b380062aea056c0031569028e0018a76812f000c53d408d80062b32042c00314cd020e0018a8680f3000c535407580062a9a038c003153d01be0018a7480cf000c0414033800a004a016c197256e31ea009c013197d007608080a901a600e2009c03318fa4adc5bd80131972139400e802d16265c1c651402d84524f04157840b0e550076016801d1955004e65f80130067555c6634013806632fc0fc8cb300de019c9d2801280cf00cc5898071194601bc5bd80a900ce31f2019c071194632fc2789677256e00cc63e4071997e01d40388cc680eb4bd465f4071ae0e01bc65f81f919662564009ccc50e9a2c4c1158a0b141a31f48a18817103a004a037c003156500b65bd822509ca067c3a894f3005a206c559879901c223548e5818b06c500760168ab3045a1d441a9881b0f322dec41b8cbf08ba328c037810d00d2019c05187bb141610dc1f48cb9257600742728801027a0872037c0e101be32ac60183e923560e8c65c406796f608b43a88353103600b4559845d19464b5c03380e11955019e37580b507d232fa01ec13b0316066a019c08d16f500660d686fa8007006401980031d7200f435780010202410c80480f5207e01542c483bf108500f600181011d72006482190090066019c06282e70079019e00181fc8067000c75c803300cd00f6056803c80cf00e403c8034808b05ac34a81650c8a0bb201ec1150619000e08a8019008a41f47878055000606547f6803d0ae20404088811300ce07940374067810a05a2022c003008a019c1d580b320310116001803d022604440ca80350ae204040388fc1008a025c12987d30f0e07d403a40978592418c042c65108562bb2038c0550006065401a80ad0202011406280d500e101160018195005a0eac1de859b077e002c9dc857d10a211243c5850e807b0004788915b20fe00f4000804500060b1c0ca8fef0592434c167915f22b63c4401b8101018a0444173811315d901160009151000201147f7808508fe0062042c001010901160008f11006e456c2b582530fa61e1c0809151031a0efc03a4003800200e400180971be60a0401e80390002000c04b81b900aa37cc2b58281008a02b408080b7018a59e416380d585ce1e2418688970bd9000e00080d500060346788915b007b0efc8a8400381aa00e405681010ae200f400181bd02e603ac06880e9020d03ae1d5802d015a04d4074c81f003103469788115067500f606880d5001600042588019053600f423c83bf1d810356068800f00720114000810100ce0c0c3e9878700e201d402a9079031a3f02068d431007200042fc8142819f0efc72740bfa0560c3418d924880cf033c00080191d720a6c01e8079006a3a8c7618f0f0ad615f405682e100ce54fc6d887cb0d5e1fdc2248473061a3b8478482e70565019e00c82e1000202fc03340b38afa02b48d684732d3e3c2c1708851205500f601c8f11020200f414094690f961f4c8ce878f290a3c146d78ed10b6213e47c6807b08260c3c0598f0d037a5002067c0cf01a2002a067c0cf01aa019e14d80ad000200641868067010216fc13a40d581aa002a067c0cf0016034406ac02d01aa17640008f1081ab0b1ca288eb8819f002c06780d1a8623ae2067c001017f0a6c00c80930602044c08880bf01010316a808e04805b0a84050829b005a000400c80c51c9e40fc8a885bf05024d0c01c40c58542028400c8001053600b408080c50b7e4d0c01c8df301da01140dc80f5077e21aa062c2a10142000401686af0202586c33a808101820efc0bc8535031a05da040c5551e2100b608a802d0222044c00c829b010202b41868449017e031494f872d0e1253b2062c0010542028414d8019005a044c08880ad061a02fc04084492db657a472740bfa686389c352943f05ea03c2016c2a1014200640008081015a040401c80932c3637ccb0a804503720b84224824901ea21ac1b68139077e1c54016800f0f16311a05bc10101a9020600082a101420a6c2a480811b5e4d0c01c8df3003202f42be81b9001647ec138408185420284b0d81110a9e02b400c8115061a54ac06280be80bf08bc7b84053a0463dbc14090e2809b3cec1409000808b00f40198eb88087014c08c8766800b00140008043008a456c33a90431c4e126cb4b80c1009a002c02f81d7053a10cc6d7849080bf022c1708386809b001402280430002456c82180c11fda19d42b882a10c4e132c1ca84d122aa1cf489b81bd0b5e09e48ae81cb08e655b48a44047a08a292c8af4045808600140008df280870a74000800522b6410c2b886271e1e347c3e7889d008644dc6d790a306920114000800522b60a84209840d1f2a0e540054045808a1bac00280010c4e0a748ad90431e1e00dc21a85af0b62059c89b4045800a00041508627053a456c82191550ae23c3c83e80371a3e1f3c44e8043226e36bc85185b1069210d4022804723c259ec3a58bbd15162e84572828b00da4b5c04d81e8808f001489b8daf21460a840238bbd15162e845ee95ff0ea2450c1468d72808f0ffc0008a5b0ec60fd427b8a44808b0014150830b05fe0c14abc8bbd009a2fac5da8bad0cc6017a021c001000a456c31383d30e7a471a002c29d008601140e1800f0086011400080052c36078c0238ea3016e) (q (ReplayFast.packedGroup 6 0xfb4015839b027600bc170820a807b2f440628b7f014e00cc64087570022330c18082f9199230bc25b81412b8e32d40cf81f9197900a695b8cc280230044062803319021d5c0864011990200440628069142a284c0198757114e205c42f88c3007a0b1c0228cc900d632d40c984f302da04849cd965d0c820274014406b808a332401e8033002203144538813102e230c401875701be0d14035822b198607e417c8cbd18b60d540b5955b017236540fb8567033e04c2022c307007b00cc008860b018a229c40987ef119a205c401922b0eae0d141158a1514260f1cb0985650b1216c401e86af043201149a2403d80660314008922b0456182cb0985b1114e204c3f788cd078e16242b280df10361e64085807b185e205440b875700d201ac6618a1514263324a96812f18b6381465a87db231607e4b6d877502c61f1c65e82a5027e068c22c8124802332040088cc9007a0c1c617403d80661d5c661830118b605acac393a516fd004606280331902229c40d88170eae3014034806b0456330c50a8a131f0e165c1048b7f046a2f4404f820d185e54b462d803d25ae084c0ff88331b2a04fc008403d99862f4411a80330eae0cfc062822b0156329c286803d01c20a7c07e82111ca9084e0198757018a4b5c39180d9195a0e2c72a84f304231bdc65a420d818a00cc64088a7102e200c3ab806900d6285450982c7042236543cf811d2ab6083204fc09f01b64b5a104c0330b32031464088a7102e230c401806904120b1c10882f918b61a441aa82ed272656143bd94d2842305ac106c2f918b5082606280331902229c40d87bb102e1eac61782092a31082e1bd848a8413029c5e8410d845a0d4c40b87ab13ae4b0a070c22d06a6038408680c481c308b41a988191156204c3f7881b109e1e6440b880310be06f41928a15142632b407091cb0e1e1ef494a965f25ae01ac03483810b32165c2d7827f00fa3b5c1038831196a4e4c9ae8c5a840f12dc0b6819327363adc148420596d6002a063d5a1001608145b580c71d7108160058b6b06c23ae2002c005064d028600280a08407001422d41fd800a130a0e5c005039506de00281b683eb001420041f3800a14c20cdc0050335065e002819683df001470641ed800a57a208ac005022907a60028b2883cf001459a41e5800a311a0eec0051609071e0028b3c830f0014a4781972c52066a0c2c0550bed05de296911b0a5505ce48084bc82bb3d441648f30804300840174153a7560a0418a410d8b3612e431940c9804e0cea01dc1c70076519200cc33b00320cca038c07102a60322038c071037a04345dd4153a56e32220a4c00122a1043606980a7007102a628a814f25f9007661180a9003a4bd4614401d82ba2d840868005184a0074070860918322e92054c10d02ba2d84113801d000a309460e80a91846555c0a98c2881c71f84532401d81c6308c9d2801d12b2308a08dc0050235038e60f850f02e605245788177021a00048a8830d1e160b9c81f914f20f201ac0718e0482ef12dc61182fd184105ce2878005184a043460d817302922bc20b9c59b0ea612e40b988b1119259a445441738f361ebc1ba81ff26d5052661181492e0e30720a4c15d16c2043405483ff0291057695b8c22803b3074086801d16c1054e0708e7c829f055c118819902ee004a033c26d00cd053633d87590ab9052606980388287034c12e8038805b08bc016407f806e01fa09cc6c5072104c6166814c819b1bbc284409d82ba0272048c2cf0889020e0418305000a4adc0ab96a906160eac3dc809081070eac182823102ae147c185923923d65aa40c880210d2605d404185470aa64bf4b8584168123143c62395e511660d3c6114083a0320644024813080ef084c7db406396f2029c05a401b829e006c0ee40259ef240a4012910b01e641b2012cf79164a40a200dc22f0105005623b81870049004e06981e702e60014009801b065a0cbc1e78139002a19ec01386ff0e1216441d496a909d5005600280d3000207b400d8013023652ec00a806307a1006e00983d10026001408d814302e6034c0f681e703c201240318153081203e400a8739079e377c2518185019a1212009c0050236034c0f681e7000207a400d804900c64ee48d68409002a151c24280770c0652ec0c886470292004a00dc00501a6079c0de80012b42002c80c801b0c8e3fbc788855f22a1006e00280d3000207b4196813903d2406409183590026079c01a811b01362f2c65085d90122006c2f385510e3644a40f241e981a607b40f0852c83cb568433a800b1fde3c4435c9122819b0b842e183328007000c06640638006018a091c0030245019e033879c83c7000c26841dd800612320e9c0030729072e00190d68387000c1f541b7800611320d9c06705e506c6001824a82ab000c0aa41ad8006132a0cdc0031d3d065e00191068317000c8c0418380ce35420bcc0671ed105de0338f3e82e7000c3da416780062a2a0b2c067036d0186001806082a7000ca83414f800615320a2c0671381050e00193f8827b019c4d7413980064b7208fc0670c01034e00180d28237000c1514119800608f208ac00314f1044e00189068223000c482410d80062a4a083c003152900be033802e8207000c534410180ce158a076c00314e103ae0018a7c81d3000c56340d58006) (ReplayFast.packedGroup 6 0x1a7c0934065811e030408d829502720a4c01e800106760ccc24f81d504d602bc51d8065077a00bc0258df88103001408d8295027200f404092bd0f2d0206002811b052a04e401e8123248a1e5a028c307000900fe000803f0071011e788815f22b500160038047000a046c04182ff060a00f419886df002e0a541498319120209b425e805f0e1213bc0c88051203101d61de83bf1c0d014602886da80bf231c3d483bf0f2d0146384857d02c9011e00280070106146a002c0070322019c02f809f010206dc08d8289000e01440368b07045e0d3440a88a3166e0004aab8085000a011a028c11b0512000403a8051045a0d3440a88a301d2555c002808d008f598c32f804680bf0204003805f166e01b4074405f810206dc0039557000a021c0d883bf00da017c5834087800e02040db9557000a0522040c0072032019c040811b010e024a04fc2df011e13aa040c3670236019c14a8381000e00040c58081017e24cc16382df05c20b4c1a68817106a0f143c2809f06f6046c049846b1d463b840e181bd29a9027e0098092810f0a540098049260e070a040c18b078620e440e81ef1931019e0038017800219d40678080800b175c002806d0119001e00b9557008a00040338f291d8e3afc2b5811b0512001c163846880cf019c05680172aae00440228033000231fc0168203103222ac710907f01ea025a033c017060e555c9d2833a802f000466080170246011408d828900ce3afc806905700aa025c9fe87bf2b421f6c23f878710e64142033ccc1002e048c1838333007a0114000824d010e019c060809f0cbe0b2c0528365257a1d02052c00101464af4029809720d1027e08d8001013e028c14a813922e2025c84440a3800214dc04b80f6813f00048af83650d8e1b14096408799820c1c01e824d002e048c08d8301008a000416482cf010e028c04b915f013e3baa051c001211241a404fc6c70d8a19643108338810f0ccc08d800121c645c495e86591b3e14dc31a81e1052e5542033c0011d52400404b8fc6802f021c660800106160c1c180811b007a0a2419d83310e2a1d6400b8067013e011c0b7409f8e2a00f401985d9013e144408740678002030423d80670a6d027eabe8076802f330419d8033013e176400b409f80020cec38a87850eb200f404f80971d7e1d048af9245059e0d940ca8ea8813f00f4000900d21120b3c1658fc7018a41a204bc11b05121624a5c4087998200041838079829a0cea039d11904fa425a037d10d1c9240a200ec1370909003e0bd80098012079c00480a12aae071c2ed80510156046c0fe81dd06a2206c40a87990fd64cb414281e904be3952004c05100de01e40078009065a4adc3a985d900a202ac0c58b0316720d440b0929927060f5cb09881710362cc426f872510be1e649d486f315b204242298463010e1adc24b8b2c801301e400787530bb20144055801d2aae24dc49d818b16062be404f84a5114e584c7b892d70012204c2cd859901ba01cc15388090f02068488e401d803a4adc57c401d80f2003c08d801d0ea6176402880ab0da64adc49b893b03162c0c184931b06a2058494c86f32706584c56c80db1036165c2cd8599287618143308845082a1f2441f83e6803b1d4c2ec805116122bec1178f7f2286584c40987250c062024269400f80a2025c04280a316062ce43ab914302460cbc1968813003a003c1808af910122cc49b08af68147025c9d28084812f025c95b8b36812f4e9402880790bb202ac0c58b032c264c6c1a8860301b220543f5828504be066a042cb3f2aae2cda03cd2b715c901be1ff814280a30294042805102f6040c06980b1007101460518959017a025c08a8079014a01440378085039a53ca05ec0a32aae03aa028c115014602f41f480ed0c120294081955700a201e40aa9612817b040c051955700a203ac052808502f6034c00080b1034d029695b80a2807b00f400e8057aaae0cea01ed2b70039003e007956a803b2eb40f2810700ae007408d822f114e584c40a86090fd630e472a825f050a0794083801d045e015cb0986091872229c40b885f0c0a181c7b88757013e046c01e83ab136a26e4000809b014a59548228093037203d461f843b275a01541034057807a07942ec8c3106e60f4401ecbad007a0794083801d017a129201ecc2d03ca041c0368af305fe0c2c60a850f003a020c34887530b3608bc4538b651ee20f1c02b88171036204c39286030c1615b440187bb10122fd45d6871f007a05840fd81ff09a607241d894e0818b45dcab081a481734ff402a8976813b1cfc14a9594812b083c7ed400f8a2a027405380010756003c04a896908fe0e5c37f8473224a061a04ac001037a237cad0800b0072586c5b580950551003e08d8289014e0eac05c8367000252ec053800f0bea066a05cc00111be002c1f8961b16d5029e196924e813b074c1e8409580f64042048c3ef208901ae37880410122150c3824047a0fe011c730915a80d3190c048405181d6175c08a40458022175c019403da212041a015c8bf10561e240a081c503823c6402880728023330c0088b17256e146a014c2890235004601483b5005200f40628bd1006632045bf80a70e4632b4453881b0f76004411581891986332418684b7058e32d40a381f9194e32f4aae8505033e05dc39780950392)))) (q (q (ReplayFast.packedGroup 6 0x231c3d48ff11f9e244c00982cb07fe0e9c7de401f803a007c020c3d100cd00960ab8172803f000400e8d7f010a1f4c414801f203250c401e8007004a0b2c052809c803f0004263803d000e450489e95df003e1044aa1804709ba420a00fc0072282577c45f83bd0e0e405200ec171007a4394003c01f003a15f4328800705a6009c0ec80450d8e1b1408d865904c60ce200ec0070236007c0d682d302fa0004024819500820114a5d801d0de9010600f8007035a0b4c0ca90e6800f0b4c003801f03b20c0432c86350c42046a003c00105a6007c08d8007009604ac23d808f01f21bd439895612976108c199815703be1be4186400782360a2400084c705a600f405383ab00820b9c045816f011a0b3c003916b0352421a046cf3b1f8a013413981ba81170b4c08d8289014e010417880010116023404981ce811b3cbc00080850f96461c04a408b85a6046c14480a700820bc41d58001098e00f4045808d012707c4922829303b61212045c2cf1e5e000404287cb230e024c35b808a81273a949fe8fc280830eac7978001098e00f48f2809f011a02143e587d3233a1e1c0208093059e3cec80094e71f99010679780010756131c04680850f96461c0208095812a0142053c11b05a60014053830105fe006404840a79e5e000408d8005010a1f2c8c3828905a600f48f2809f001a075c020809480a342149fe8f2280831f3444787cb230e4674000803d059e014402094e721724ff47984019aaae006204fc3190575025607f908081273fc48b5816f075a421a045c3ab1e5e0b3c0eb8db11f810206798815b1e710146167805100df3f1c0ad8ff880833eec7e580e71db23a640d58ed2805734fc0404025a21e445c77c80e720e1007e00f82d90256035c000802522ee45ec8f295c10afe156408d848103d639cc0c18699061a0a5c25e402587a20c0417f82f1003e0b64033811b0122555c19d814503a9007e037802705b6007c02295390905007e1e8806f05b6009c00f8651004a541418691eb12390096033806f05b6009c00f82ff013d007e037802b0ca20b6c00086af06021b1c6cf93e323ca196470c801f061e0f4403385611dde50c4012809b032e02d2012c0152b4209443e5919d1dde022c01280411c1242348488ecb067a4252045cf7d1d1213747a9406f815a004c1ff82d3013605f40cb806f00e60f4405a40738756024a037c03d00020aac05380b1015e025426e8073011601ba05ac03300ce02dc5e28723177102b605a83ab015a0b4c00082ab2862023495e81f108ad02d605a8067286202b205ac067015a0b4c01e8001016a0ef40eb40b5a3ee2722058c0a7012a129c1df82cf1fb102b616980ad075600f40538015012a02bc26e802100be046c0c68289017102b603380ac815f41c41678fbe815b0b4c01e8095002a029c05782cf015a41c2057c2d3007a02540538fbf002a02b602a80290951029e74e82cf1df1029686a86b7217901067ee911520de01046d8409f803202460c58090813b42f47b380f320c1024e03389c8812304d4050408d86ca073c7b085370d6e028a045c6b7012d016637f80270e1219ec2be8473011659b4096826d04d60a4c14a864b02f212f436d837700b1022e1309238810f0b84198811b0dfe009c384867b02320c342758523013a03c417a8087079a15f4239847f14360ddc42640878236255c0e58901044102162638250810302840b38ae517962fb40728bbc80cf001408d4063ab3a0402028d15f1d520b3c75f404585e20b4c00983330676046c15b80cb01f21b0a01fc2c91dc9005e1648ee0800b005c002803e805b01448104005802e00046f98005002e0efc049402b804e06d200bc005203200140e991ab002e064402482930116078c47a86c28023104c05d40078002378482c4005800e0a2400880050002454483f915b1e22024435b80b922be1a0c170846e8023018c0088033000a00ac4538819115600b4003875305120004318862f0e4e1664022947920fe457c01382e11e22411404890d3007a030c05c82c9037e0802022c033000a00ac45388191156001c31780010089018e0038033000a00ac4538815103222ac45180010c5e598c022c6b722a100ae0038005006603540898111016a555c0088d31103222ac40a88a30ea60004318862f022e598c2cc803d0d6e198488e82d30f961362003c0452aae00cc2ec80071942026c0008511086200ac053961a8057555c0314007808a555c01985d91942144402295570056001c05a80452aae00140198753005a229c9798ca88057001c02295571caa46ac95580b500660114aab80a700364a8440a87eb10361eec12f80050ea632dc5bc819f05060724a458041067e17642e984a50072074c005802b2875001e022955718f5001600280072aae0ed400393a500090196096826d0279001e002830b000d017e000910d1cba40a2028c00121ba0a047b6402180023cd47ee82811f61001e003811b000a0c1c03382950271001e0288005000e0004183803d00ce020402f80af09da00840a995628043046c1498001009611ec09480e306760ccc0ef849f04d60082028c005060e01440324081800a4af4091924480cb001c040801680a3014400084ed0991014608d8005000e0004028801706020a4c14a8139010201943ac81230aba1a6408c8901031e) (ReplayFast.packedGroup 6 0x1456f81f3208500260038a431d71001e0058009000e0b1c80c943a8017002c003c0090002001c16f82e1002206b408d8289001a004c7538ee91e523cac0348f2480273c4478980071d4614fc3e8888b0026504c7704013800e3b940348f1c801b00241638007006e11843e987d10f46222c006915d0052002416380070026005426788e4802b001c86d806922c5004e0038fd5088e3ff2006c009058e00dc23087d30f0e1f2c8c393fd001a420c00c82c51f8d00363e59187006e0024163800d1fe201441df82c2801b1f2c8c393fd1f820b1400640118002002417082df058e3cbc23087cb0fa2222c0098015002212c40038989002a005c209840b1e26214c3fb8ea3282604cc7628f1d0b1211b478a91b5042a03ba00ac00722be3ca47548eeb28263c82008c01300120b84163800105be3cbc23080151d4e3a4478f8f2b002206ac792846d1e2d0056009800905c23c4c00482df05c20b1c0008f2f08c21f444458013002e0a043e587f7060a0074008801f0c86504c32b8ec51e3a00542c4841913be3c1a00fc009058e001c7728ee700b611b42ad401d8502001c74d8ea50d6e248a00bc0071d2a3a0474394131d190056038896b02f5004e00482e1058e000416f8f2f08c21f3444787d30f0e1e8c3e59187000e004c014800905be0b84000801680270054258801500120b84163800105be3cbc23087cd111e1f4c3c387cb230e001c00e84131ac6004c7f89081230e01549fe85f7051235ec8b3846d1b5e4584856807b08c9004e0098fc1058a41e200ec00905c20b7c011800905be0b840108007003a4352009d1870025005600482e1058e000416f8f2f08c21f4c3d18007002a007c014d16921c654ec800401f802a002417082c700020b7c79784610f9a223c3e987870f96461c00bc017003342247f8818522d9005e03782c50026420a00ac00905c20b1c00082df1e5e11843e59187002a046c033828105120eac00b804d058628ea00bd3fd1eae3d6c1cf8f30802b005400482e1058e000416f8f2f08c21f4c3d180171fda0474472914e802f001c868401580120b84163800105be3cbc23087cb230e0c1418380151fe2005c038817b031a421480f80fb1b6201b4059401780120b8416f80151fe20b1c0008f2f08c21f2c8c387d30f0e1f34447801f005a1e3c00c8016802b002416f82e1058e000479784610f96461c3fb801f060a0c1c01d8657002a01c40bd802927fa23045ed401580120b84163800105be3cbc23087cb003e00ec03591870fa61e1c3e6888f005a005400cc00905c20b1c00084610f9e22743e584c70832006201dc00905c20b1c00084610f9a223c16f8fe902b63f02016c02100473fc47d281851eb50086040941f00263d5a00fc00905c20b1c00082df1e5e11843e6888f0f96461c00390d5003e0b140099064803f3f4c0ad8fbc803b001c79982c51ed9006600482e105be0b1c00c811d003a4204127913a803b002416382df05c2006408e87f7230e09043218657026603341a1801d06b61e842f183c100fa16bc4ef804300fe041431492b10b0a067200ec01320e900667f88fc11a2a3f8a00bc009058e4564218804f00760a246d790a6802b41ec009c02927f9002600c803d0182005c00c801307fe0304004801d007a001c00a902500422daca7888211056461c3c4801f007a001c0608ff702360a24000805505a2096433e818905ce400418680771c4e04e2010c03d000e01cc81240158032046c144801307fe0024060803d002a00840208b6a804300f400480190182046c1448015000e361c02084dc802b005400383ab077a019c02e8d868033002400e801908fa0084020800109d240641024021803a002400c847d004601040008931203200849de800a804700240208009000235fcad082510fa620a446880090015008600095a10466008451d8b6b221500866bf80010042017c73f882b01861f5484194691ead00865b584dd20d90066000803d000e008400c8023005a1154022402d807a008c04583b9007d008e003802280430004ad0803d000e00b4024804b00c2008402982c900990186003815d05023752010c11b051235fc05c8097018606340df8020809700f40248d7f0002568400382510fa61e1c025805501ce19f4812904d2779012e6bf82510fa620a40038d87277a4f7c7a64049800e0eec1df9024805b00f40038ff700ea00b2004c009007a030400b800903a6046c00991ab0182026c01e804900960dcc05a404b800e012a024c0070f15002600e847f007a002400b40459d020b247434019800e52da004c045003a15f401e8007009200b4046811b049a0024357867b0d8e028c032833280130004275801900c2291c0f680ab001217640d7408d807a001c0b4803d01ce023a016c001007a001c04686fd059200b2024c049003a000417f923908f24ab402cc33b02360164198408f800e418c1648fc08093011400e806700922f2a046c03d000e3fdc26e9544808b00f400e847f008a005e00380171d45022e00381d0810b019c19d811b06621dfc37f870904da059201fc007007e3a92025c3bf02d1012623f8018808b007423f8044808f0cec08d80a106621bfc384808904da05943bf4045807a001c0b4803d000e0efc3c5401f9f8a0b24833401d803a007c0ca8001098e00f400394d1002a)) (q (ReplayFast.packedGroup 4 0x3c0054011801a00240338091001f4adc001400d8006020c00492b70017019c5e54003800e0014163800b000600349d5847b00f10036001800b01820024007801501c60f7423d80111941002e00180150cf6002a001c0030012019c00780908007001c0048067000a0b1c001815102b20304009800d275600440c480c68027005c012400d800611fc23d8005058e05640a8833b29761bd40fa4003800a0b1c00680c9000e003c00d800d0012000c9d5803324720c2c0338005058e0cec47980890d020212008c0071b89003e0078004801b000c17f8005058e121c8f28eaa8007001c185800303b211aa001c30b0012019c00282c7002615f400180570036011c0038f2f0afa11e491c800d0dd600441bd904306fe0ffc0038fb301ea404482280390f2a09fa009ceab0009003e163805680130f440b8801306e6002400740138026053c00282c7002608c40ab819902ea4b14054851f09ae2424018802f0462046c0c38333063e026200bc0f90235004e1e8817100260f4200ace6b0009000e19d86ff004e000c19840138016004c00282c70676555c0434013800a0b1c17f805900150046003904100723ecc0a58180801b48f419a400b800e11aa002c03d05be00f4004811b000e0c1c182800507560a2401a8eb9208602e48044005800e) (q (ReplayFast.packedGroup 1 0x1c00580d1149a4eac00180090022048c0068067000a0b1c9d2811b014200ac199862117da05fc29285d517ae0de41bd811f1bf606cc031400b8012) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33790 : (runProg 6 (evenMask 217) (s33790,get4 s33790 0) p33790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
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
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h48 h84 h86 h88 h92 h94 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u94 (R u92 (R u88 Z1643 88) 92) 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R Z7170 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z739 15),Z4560,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1929,(R Z5469 u48 48),Z1929,Z1929⟩,⟨(R Z2805 u86 86),Z6436,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3765,(R (R (R Z7382 u40 40) u83 83) u104 104),(R u1 Z211 1)⟩,⟨Z1095,(R Z4757 u96 96),Z1095,Z1095⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5716 u96 96),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3008 106),(R Z6713 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z353,Z4002,(R (R Z7752 u40 40) u104 104),Z353⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5006 u96 96),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2383,(R Z5870 u48 48),Z2383,Z2383⟩,⟨Z3211,(R Z6854 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R Z4282 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,Z5157,Z1765,Z1765⟩,⟨Z2594,(R (R Z6143 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7222 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4604,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1959,(R Z5536 u96 96),Z1959,Z1959⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z256,Z3817,(R (R Z7470 u40 40) u104 104),Z256⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4851 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2229,(R Z5757 u48 48),Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6740 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4064,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z424 1)⟩,⟨(R u94 Z1482 94),Z5027,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5992 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6876 u68 68) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4356 u48 48),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,(R (R Z5323 u48 48) u86 86),Z1812,Z1812⟩,⟨(R Z2670 u20 20),(R Z6204 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3417,(R (R Z7028 u108 108) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4680 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u40 40),Z5574,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6626,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z277,Z3858,Z7597,Z277⟩,⟨Z1285,(R Z4890 u48 48),Z1285,Z1285⟩,⟨Z2300,(R Z5784 u48 48),Z2300,Z2300⟩,⟨(R Z3096 u28 28),(R (R Z6763 u68 68) u82 82),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z471,Z4116,(R Z7811 u108 108),Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5073 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2517 49),(R Z6034 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),(R Z6902 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z678,Z4420,Z678,Z678⟩,⟨(R Z1839 u40 40),(R (R Z5371 u86 86) u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2743 113),(R (R (R Z6265 u40 40) u83 83) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3722,(R Z7322 u83 83),Z113⟩,⟨Z1025,Z4726,Z1025,Z1025⟩,⟨(R Z2108 u42 42),(R Z5648 u48 48),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,(R (R Z6648 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z3883,Z7628,(R u15 Z309 15)⟩,⟨(R u94 (R u92 Z1327 92) 94),(R Z4943 u86 86),(R u94 (R u92 Z1327 92) 94),(R u94 (R u92 Z1327 92) 94)⟩,⟨Z2356,(R Z5828 u48 48),Z2356,Z2356⟩,⟨(R u127 Z3162 127),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4168,(R Z7836 u108 108),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6090 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R Z6941 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4478,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1893,(R Z5405 u86 86),Z1893,Z1893⟩,⟨Z2776,(R Z6332 u108 108),Z2776,Z2776⟩,⟨Z3519,(R (R Z7138 u40 40) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4576 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1933,(R Z5484 u48 48),Z1933,Z1933⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R Z7397 u83 83),(R u65 Z225 65)⟩,⟨Z1129,(R Z4789 u86 86),Z1129,Z1129⟩,⟨(R u106 Z2187 106),(R (R Z5721 u48 48) u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3018,(R Z6721 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4012,(R Z7759 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 Z1436 92),(R Z5011 u96 96),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u106 Z2387 106),(R Z5956 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3216 94),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z565,(R (R Z4298 u48 48) u86 86),Z565,Z565⟩,⟨Z1785,Z5162,Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z6154,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7010,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7252 u82 82) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z4608 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1969,(R Z5541 u96 96),Z1969,Z1969⟩,⟨Z2860,(R (R Z6576 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z262,Z3828,(R Z7479 u108 108),Z262⟩,⟨Z1238,(R Z4858 u96 96),Z1238,Z1238⟩,⟨(R Z2236 u108 108),(R Z5764 u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6746 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4086,(R (R Z7788 u108 108) u116 116),(R u65 Z437 65)⟩,⟨(R u94 Z1532 94),Z5033,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4378 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,(R Z5332 u86 86),Z1817,Z1817⟩,⟨Z2700,(R Z6212 u82 82),Z2700,Z2700⟩,⟨Z3433,Z7032,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R (R Z7278 u82 82) u108 108),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4694 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),(R Z5582 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2935,(R (R Z6632 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨Z288,Z3864,Z7604,Z288⟩,⟨Z1296,(R Z4900 u48 48),Z1296,Z1296⟩,⟨Z2318,Z5788,Z2318,Z2318⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6780 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4126 u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116),(R Z482 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5079 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6044,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4432,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5377 u86 86),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2753,(R (R Z6276 u83 83) u108 108),Z2753,Z2753⟩,⟨Z3467,(R (R Z7075 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3733,(R Z7330 u83 83),Z146⟩,⟨Z1048,(R Z4735 u86 86),Z1048,Z1048⟩,⟨(R u106 Z2115 106),(R Z5676 u48 48),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),(R Z6656 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z3895,(R (R Z7734 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1355,(R Z4950 u86 86),Z1355,Z1355⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z5833 u48 48),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3166 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4176 u48 48),(R (R Z7846 u108 108) u116 116),(R u15 Z517 15)⟩,⟨(R Z1733 u42 42),Z5118,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),Z6100,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩,⟨⟨Z715,(R Z4498 u48 48),Z715,Z715⟩,⟨Z1899,(R (R Z5412 u48 48) u86 86),Z1899,Z1899⟩,⟨Z2781,Z6346,Z2781,Z2781⟩,⟨Z3527,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4584,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1943,(R Z5503 u48 48),Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R Z6542 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,Z7447,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z4809 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,(R (R Z5739 u48 48) u96 96),Z2193,Z2193⟩,⟨(R u63 Z3025 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4030,(R Z7763 u116 116),(R u88 Z382 88)⟩,⟨Z1465,(R Z5017 u48 48),Z1465,Z1465⟩,⟨(R u106 Z2391 106),(R Z5960 u68 68),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3220,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z588 u28 28),(R Z4310 u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1797,(R Z5179 u48 48),Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6164,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R (R (R Z7258 u40 40) u82 82) u104 104),Z35⟩,⟨(R u79 Z785 79),Z4618,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1974 u104 104),(R Z5555 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6602 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z267,Z3832,(R Z7487 u116 116),Z267⟩,⟨Z1254,(R Z4864 u48 48),Z1254,Z1254⟩,⟨Z2241,(R Z5775 u48 48),Z2241,Z2241⟩,⟨Z3074,(R (R Z6751 u68 68) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R Z7795 u116 116),(R u65 Z447 65)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5047 u48 48),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R Z2504 u104 104),(R (R Z6012 u68 68) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3250 127),(R Z6885 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4402,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1822,(R Z5338 u86 86),Z1822,Z1822⟩,⟨(R u49 Z2707 49),(R Z6228 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3445,(R Z7043 u82 82),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R Z7285 u82 82) u108 108),(R u1 Z89 1)⟩,⟨(R Z887 u20 20),Z4708,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2029,(R Z5594 u48 48),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3874,(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z296 u86 86)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4910 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2328,(R Z5807 u48 48),Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4138,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u106 Z489 106)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5084 u48 48) u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u113 Z2530 113),Z6064,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z6919 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4452,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z5381 u86 86),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2765,Z6300,Z2765,Z2765⟩,⟨Z3493,(R (R Z7100 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,(R Z7361 u83 83),(R Z164 u20 20)⟩,⟨(R Z1070 u86 86),Z4743,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2169 106),(R Z5703 u48 48),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2992,Z6672,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),Z3974,Z7742,(R u79 Z334 79)⟩,⟨(R u92 Z1370 92),(R Z4968 u96 96),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u106 Z2375 106),(R Z5857 u48 48),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z530 15),Z4186,(R Z7852 u116 116),(R u15 Z530 15)⟩,⟨(R Z1737 u42 42),(R Z5139 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2548 49),Z6110,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,Z6992,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z726 15),(R Z4516 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1906,(R Z5416 u86 86),Z1906,Z1906⟩,⟨Z2791,Z6416,Z2791,Z2791⟩,⟨Z3538,(R (R Z7157 u40 40) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7217 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4590,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1955,Z5530,Z1955,Z1955⟩,⟨(R u127 Z2841 127),(R Z6552 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3810,(R (R Z7461 u40 40) u104 104),Z244⟩,⟨(R Z1181 u83 83),(R Z4838 u96 96),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2211,(R (R Z5748 u48 48) u96 96),Z2211,Z2211⟩,⟨(R u63 Z3037 63),(R Z6733 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4046,Z7768,(R u1 Z408 1)⟩,⟨(R u94 Z1478 94),Z5023,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2398,(R Z5970 u68 68),Z2398,Z2398⟩,⟨Z3224,(R Z6872 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4334,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1808,(R Z5188 u48 48),Z1808,Z1808⟩,⟨Z2658,(R Z6176 u82 82),Z2658,Z2658⟩,⟨Z3397,(R (R Z7021 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4638,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1989,(R Z5562 u48 48),Z1989,Z1989⟩,⟨(R u88 Z2900 88),(R Z6612 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z271,Z3847,Z7591,Z271⟩,⟨Z1274,(R Z4872 u48 48),Z1274,Z1274⟩,⟨Z2262,Z5780,Z2262,Z2262⟩,⟨Z3088,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z455,(R Z4106 u48 48),(R (R Z7801 u40 40) u104 104),Z455⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5053 u48 48),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2511 49),(R Z6026 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6896 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4407 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1832,(R (R Z5363 u86 86) u96 96),Z1832,Z1832⟩,⟨(R u113 Z2732 113),(R Z6244 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3455,(R Z7051 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R (R Z7291 u82 82) u116 116),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),(R Z4716 u48 48),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2102,(R Z5613 u48 48),Z2102,Z2102⟩,⟨(R u113 Z2956 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z3879,(R Z7620 u116 116),Z300⟩,⟨(R u94 Z1320 94),(R Z4917 u48 48),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2344,(R Z5813 u48 48),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6792 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4152,(R (R Z7829 u40 40) u104 104),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z6930 u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,Z4466,Z706,Z706⟩,⟨Z1879,(R Z5387 u86 86),Z1879,Z1879⟩,⟨Z2769,(R (R Z6322 u40 40) u104 104),Z2769,Z2769⟩,⟨Z3500,(R Z7132 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z194,Z3747,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z194⟩,⟨Z1075,Z4748,Z1075,Z1075⟩,⟨(R u106 Z2179 106),(R Z5712 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),Z3990,(R (R Z7748 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4998 u48 48),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u106 Z2379 106),(R Z5863 u48 48),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3202 u30 30),(R Z6847 u68 68),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4262 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1755 106),(R Z5153 u48 48),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2572 113),Z6130,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R Z6996 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4538 u48 48) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,Z5429,Z1920,Z1920⟩,⟨(R Z2801 u86 86),(R (R Z6424 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3559,(R Z7165 u108 108),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7171 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4568,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1930,Z5470,Z1930,Z1930⟩,⟨Z2806,(R Z6438 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z212 1),Z3767,(R (R Z7390 u83 83) u108 108),(R u1 Z212 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4758,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5717 u96 96),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3009,(R (R Z6714 u68 68) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z354,(R Z4006 u96 96),(R (R Z7753 u40 40) u104 104),Z354⟩,⟨(R u92 Z1430 92),(R (R Z5008 u48 48) u96 96),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2384,(R Z5871 u48 48),Z2384,Z2384⟩,⟨(R u94 Z3212 94),(R Z6855 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4290 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1770,Z5159,Z1770,Z1770⟩,⟨(R u49 Z2595 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z7004 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7224 u82 82) u116 116),(R u65 Z27 65)⟩,⟨Z758,(R Z4605 u48 48),Z758,Z758⟩,⟨Z1960,(R (R Z5538 u48 48) u96 96),Z1960,Z1960⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z3823,(R (R (R Z7471 u40 40) u104 104) u116 116),Z258⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4854 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2230,Z5758,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4068,(R (R Z7780 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u94 Z1483 94),Z5028,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z6877 u68 68) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4358,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1813,(R Z5328 u86 86),Z1813,Z1813⟩,⟨(R Z2671 u20 20),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3418,(R Z7029 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5577 u48 48),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z282,Z3860,Z7599,Z282⟩,⟨Z1286,Z4892,Z1286,Z1286⟩,⟨Z2304,(R Z5785 u48 48),Z2304,Z2304⟩,⟨(R Z3097 u28 28),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z473,Z4118,Z7813,Z473⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5074 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6036 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6907 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨(R Z1840 u40 40),(R Z5373 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2744 113),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R (R Z7063 u83 83) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R (R (R Z7325 u40 40) u83 83) u104 104),(R u65 Z127 65)⟩,⟨Z1031,Z4730,Z1031,Z1031⟩,⟨(R u106 Z2110 106),(R (R Z5659 u48 48) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2978,(R (R Z6650 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z314 15),Z3884,(R Z7630 u116 116),(R u15 Z314 15)⟩,⟨(R u92 Z1330 92),(R Z4946 u86 86),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2357,Z5829,Z2357,Z2357⟩,⟨(R u127 Z3163 127),(R Z6812 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z506,Z4170,(R (R Z7843 u108 108) u116 116),Z506⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5106,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6092 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R Z6943 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z712,Z4482,Z712,Z712⟩,⟨Z1894,(R Z5406 u86 86),Z1894,Z1894⟩,⟨Z2777,Z6334,Z2777,Z2777⟩,⟨Z3521,(R (R Z7145 u40 40) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R (R (R Z7183 u82 82) u83 83) u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z4577,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1934,Z5494,Z1934,Z1934⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R (R Z7416 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z4795 u48 48) u86 86),Z1141,Z1141⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5722 u96 96),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4014,(R (R Z7760 u108 108) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5012,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2388,(R Z5957 u68 68),Z2388,Z2388⟩,⟨Z3217,(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z567,(R (R Z4299 u48 48) u86 86),Z567,Z567⟩,⟨Z1788,Z5163,Z1788,Z1788⟩,⟨(R u49 Z2607 49),Z6156,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7254 u82 82) u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4610,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,Z5542,Z1970,Z1970⟩,⟨Z2870,(R Z6584 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z263,Z3829,(R Z7481 u108 108),Z263⟩,⟨Z1239,Z4859,Z1239,Z1239⟩,⟨(R Z2237 u108 108),Z5765,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6747 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R Z7789 u108 108),(R u65 Z440 65)⟩,⟨(R u94 Z1533 94),Z5042,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6004 u40 40) u68 68) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4384,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1818,(R Z5335 u86 86),Z1818,Z1818⟩,⟨(R u49 Z2701 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3434,(R Z7034 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3683,(R Z7281 u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4696 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z5584,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z291,Z3866,(R (R Z7612 u40 40) u104 104),Z291⟩,⟨Z1297,Z4901,Z1297,Z1297⟩,⟨Z2319,(R Z5792 u48 48),Z2319,Z2319⟩,⟨Z3124,(R Z6783 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u42 42),(R Z4127 u86 86),(R (R Z7822 u40 40) u104 104),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5080 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R (R Z6914 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z694 u30 30),Z4436,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5378 u48 48) u86 86),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2756,(R Z6288 u83 83),Z2756,Z2756⟩,⟨Z3488,(R Z7077 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3735,(R (R (R Z7355 u40 40) u83 83) u104 104),Z152⟩,⟨Z1063,(R Z4740 u96 96),Z1063,Z1063⟩,⟨Z2135,(R Z5694 u48 48),Z2135,Z2135⟩,⟨(R Z2989 u42 42),Z6660,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3915,(R Z7736 u108 108),(R u15 Z320 15)⟩,⟨Z1361,Z4957,Z1361,Z1361⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5834 u48 48),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3177,(R Z6816 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R (R Z7847 u108 108) u116 116),(R u15 Z518 15)⟩,⟨(R Z1734 u42 42),(R Z5123 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2545 49),(R Z6102 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R (R Z6964 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z716 94),(R Z4500 u48 48),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1900,(R (R Z5413 u48 48) u86 86),Z1900,Z1900⟩,⟨Z2782,Z6348,Z2782,Z2782⟩,⟨Z3528,(R (R Z7154 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7197 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4585,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1944,(R Z5504 u48 48),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R (R Z6543 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,(R Z7448 u108 108),(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R Z4815 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2203,(R Z5741 u96 96),Z2203,Z2203⟩,⟨(R u63 Z3030 63),(R Z6729 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4034 u48 48),Z7764,(R u88 Z393 88)⟩,⟨Z1467,Z5018,Z1467,Z1467⟩,⟨(R u106 Z2392 106),(R (R Z5962 u68 68) u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u94 Z3221 94),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z590 u28 28),Z4322,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1798,Z5181,Z1798,Z1798⟩,⟨(R u113 Z2634 113),Z6166,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R Z7018 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R (R Z7260 u82 82) u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4620,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1975,Z5556,Z1975,Z1975⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6603 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z268,Z3835,Z7488,Z268⟩,⟨Z1259,Z4865,Z1259,Z1259⟩,⟨Z2250,Z5776,Z2250,Z2250⟩,⟨Z3082,(R (R Z6754 u68 68) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4102,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u65 Z449 65)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5049,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6018 u68 68) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3251 127),Z6888,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4404,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1826,(R Z5339 u86 86),Z1826,Z1826⟩,⟨(R u49 Z2719 49),(R Z6230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3451,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,(R (R Z7286 u82 82) u108 108),(R u1 Z90 1)⟩,⟨(R Z888 u20 20),(R Z4710 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,(R Z5598 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3875,(R (R Z7616 u40 40) u104 104),(R Z297 u86 86)⟩,⟨(R u94 (R u92 Z1315 92) 94),Z4911,(R u94 (R u92 Z1315 92) 94),(R u94 (R u92 Z1315 92) 94)⟩,⟨Z2330,Z5809,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6787 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4140,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u106 Z492 106)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5085 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6922 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z702,(R Z4454 u48 48),Z702,Z702⟩,⟨Z1871,(R Z5382 u86 86),Z1871,Z1871⟩,⟨Z2766,Z6310,Z2766,Z2766⟩,⟨Z3495,(R Z7102 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3742,(R Z7368 u83 83),(R Z165 u20 20)⟩,⟨(R Z1071 u86 86),Z4745,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2170 106),(R Z5708 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2994 106),(R Z6676 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3976,(R Z7743 u108 108),(R u79 Z335 79)⟩,⟨(R u92 Z1371 92),(R Z4975 u48 48),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2376,(R Z5858 u48 48),Z2376,Z2376⟩,⟨(R Z3199 u30 30),(R (R Z6843 u68 68) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 Z1749 106),(R (R Z5144 u48 48) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2549 49),Z6112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z6993,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z4518 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,(R Z5417 u86 86),Z1917,Z1917⟩,⟨Z2793,Z6420,Z2793,Z2793⟩,⟨Z3540,(R Z7158 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7218 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4592,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1956,(R Z5532 u96 96),Z1956,Z1956⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3811,Z7467,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4845 u48 48),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2212,Z5753,Z2212,Z2212⟩,⟨(R u127 Z3045 127),(R Z6735 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4052,(R Z7771 u108 108),(R u1 Z411 1)⟩,⟨(R u94 Z1479 94),Z5024,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2401,(R Z5978 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z6873 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z4336,Z618,Z618⟩,⟨Z1809,(R Z5189 u48 48),Z1809,Z1809⟩,⟨Z2664,(R Z6184 u82 82),Z2664,Z2664⟩,⟨Z3399,(R Z7024 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R (R Z7267 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4646,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,Z5563,Z1990,Z1990⟩,⟨(R (R Z2906 u104 104) u116 116),Z6616,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z272,Z3848,(R Z7592 u108 108),Z272⟩,⟨Z1280,Z4874,Z1280,Z1280⟩,⟨(R (R Z2263 u42 42) u48 48),Z5781,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3093 u28 28),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z459,(R Z4107 u48 48),(R (R Z7802 u40 40) u104 104),Z459⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),Z5054,(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6028 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6898 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z4408 u48 48),Z669,Z669⟩,⟨Z1833,(R (R Z5364 u86 86) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2733 113),(R Z6256 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,(R Z7053 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R Z7292 u82 82),(R u1 Z101 1)⟩,⟨(R Z940 u20 20),(R Z4718 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2104 u42 42),Z5616,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,(R (R Z7624 u108 108) u116 116),(R u15 Z302 15)⟩,⟨(R u94 Z1321 94),Z4919,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2345,Z5814,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6808 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4154,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u106 Z501 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5093,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R Z6931 u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4468,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1885,(R Z5388 u86 86),Z1885,Z1885⟩,⟨Z2773,(R (R Z6323 u40 40) u104 104),Z2773,Z2773⟩,⟨Z3505,(R Z7134 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3749,(R (R (R Z7379 u40 40) u83 83) u104 104),(R u1 Z200 1)⟩,⟨Z1082,Z4749,Z1082,Z1082⟩,⟨(R u106 Z2180 106),(R (R Z5713 u48 48) u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3003 106),(R Z6706 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3994,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z344 79)⟩,⟨(R u92 Z1423 92),Z5001,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u106 Z2380 106),(R Z5864 u48 48),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3203 u30 30),(R Z6848 u68 68),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4266 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u106 Z1756 106),Z5154,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2573 113),Z6132,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,Z6997,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),(R Z4542 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,(R (R Z5460 u48 48) u96 96),Z1922,Z1922⟩,⟨(R Z2802 u86 86),Z6428,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3560,(R Z7166 u108 108),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R (R Z7173 u82 82) u83 83),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4572,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨(R u63 Z2808 63),Z6442,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R (R Z7391 u83 83) u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4759,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5719 u96 96),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3010 106),(R Z6716 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z364,Z4009,(R Z7754 u108 108),Z364⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5009 u96 96),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u106 Z2385 106),Z5872,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u94 Z3213 94),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4294 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1773,Z5160,Z1773,Z1773⟩,⟨(R u49 Z2596 49),Z6148,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,Z7007,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7249 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4606 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1967,(R Z5539 u96 96),Z1967,Z1967⟩,⟨Z2855,Z6568,Z2855,Z2855⟩⟩,⟨⟨Z259,Z3826,(R (R Z7472 u40 40) u104 104),Z259⟩,⟨Z1235,(R (R Z4855 u48 48) u96 96),Z1235,Z1235⟩,⟨Z2231,Z5759,Z2231,Z2231⟩,⟨(R u127 Z3057 127),(R (R Z6743 u68 68) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z429,Z4074,(R Z7782 u108 108),Z429⟩,⟨Z1490,Z5031,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6001 u40 40) u68 68) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4366,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1814,(R (R Z5329 u86 86) u96 96),Z1814,Z1814⟩,⟨(R Z2672 u20 20),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3420,(R Z7030 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z5579,Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z284,Z3861,(R Z7600 u108 108),Z284⟩,⟨Z1287,(R Z4894 u48 48),Z1287,Z1287⟩,⟨Z2314,Z5786,Z2314,Z2314⟩,⟨(R u92 Z3101 92),(R (R (R Z6774 u68 68) u83 83) u108 108),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z480,Z4120,Z7817,Z480⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5077 u86 86) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6040 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z6909 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z684,Z4424,Z684,Z684⟩,⟨(R Z1841 u40 40),(R Z5374 u86 86),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2745 113),(R (R (R Z6268 u40 40) u83 83) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3464,(R (R Z7065 u83 83) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R (R Z7327 u83 83) u108 108),(R u65 Z129 65)⟩,⟨Z1032,Z4732,Z1032,Z1032⟩,⟨(R u106 Z2112 106),Z5663,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),(R (R Z6651 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R Z7631 u116 116),(R u15 Z315 15)⟩,⟨(R u94 Z1333 94),(R (R Z4948 u48 48) u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2358,Z5830,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4172,(R Z7844 u108 108),Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5111 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u96 96),Z6945,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u94 Z713 94),Z4492,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1896,(R (R Z5408 u48 48) u86 86),Z1896,Z1896⟩,⟨Z2778,Z6336,Z2778,Z2778⟩,⟨Z3524,(R Z7147 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R (R Z7186 u82 82) u83 83),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4579,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1941,(R Z5495 u48 48),Z1941,Z1941⟩,⟨(R u63 Z2820 63),Z6540,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7444,(R u65 Z227 65)⟩,⟨Z1142,(R Z4796 u86 86),Z1142,Z1142⟩,⟨Z2189,(R Z5723 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R (R Z6726 u68 68) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4016,(R Z7761 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u92 Z1443 92) u96 96),Z5015,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨Z2389,(R Z5958 u68 68),Z2389,Z2389⟩,⟨(R u94 Z3218 94),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z580,(R (R Z4300 u48 48) u86 86),Z580,Z580⟩,⟨Z1789,Z5164,Z1789,Z1789⟩,⟨(R u49 Z2609 49),(R Z6158 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3376,Z7014,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7255 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4612,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z5547 u48 48),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2880 u40 40),Z6588,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z264,Z3830,(R Z7482 u108 108),Z264⟩,⟨Z1247,Z4862,Z1247,Z1247⟩,⟨(R Z2238 u108 108),Z5767,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3068,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z441 65),Z4092,(R Z7790 u108 108),(R u65 Z441 65)⟩,⟨(R u94 Z1536 94),(R Z5043 u48 48),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6008 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3248 127),(R Z6883 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4386,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1820,(R (R Z5336 u48 48) u86 86),Z1820,Z1820⟩,⟨(R u49 Z2705 49),(R Z6220 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3437,(R Z7035 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3684,(R (R Z7283 u82 82) u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨Z882,Z4704,Z882,Z882⟩,⟨(R Z2027 u104 104),Z5585,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3868,(R (R (R Z7613 u40 40) u104 104) u108 108),(R Z294 u86 86)⟩,⟨Z1298,Z4903,Z1298,Z1298⟩,⟨Z2321,(R Z5803 u48 48),Z2321,Z2321⟩,⟨(R u63 Z3125 63),(R Z6784 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4130,(R (R (R Z7823 u40 40) u104 104) u108 108),(R Z484 u42 42)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5082 u86 86),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2528 113),Z6052,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6916 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4448,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5379 u86 86),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨Z2757,(R Z6292 u83 83),Z2757,Z2757⟩,⟨Z3489,(R Z7079 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3738,(R (R Z7357 u83 83) u108 108),Z159⟩,⟨Z1064,Z4741,Z1064,Z1064⟩,⟨(R u106 Z2167 106),(R Z5698 u48 48),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2990 u42 42),Z6668,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3934,Z7739,(R u79 Z328 79)⟩,⟨(R Z1364 u28 28),Z4961,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2373 u42 42),(R Z5853 u48 48),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3183,(R Z6817 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z519 15),Z4182,(R Z7848 u108 108),(R u15 Z519 15)⟩,⟨Z1735,(R Z5134 u48 48),Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R Z6104 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z6966 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z717 94),Z4508,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1901,(R (R Z5414 u48 48) u86 86),Z1901,Z1901⟩,⟨Z2787,Z6410,Z2787,Z2787⟩,⟨Z3531,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z7199 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4587,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1947 u40 40),(R Z5517 u48 48),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z6544 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7450 u116 116),(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R Z4822 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2204,(R (R Z5743 u48 48) u96 96),Z2204,Z2204⟩,⟨(R u63 Z3031 63),(R Z6730 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4036 u48 48),(R Z7766 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1470 u30 30),Z5019,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2393 106),(R (R Z5964 u68 68) u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u94 Z3222 94),(R (R Z6869 u68 68) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4326 u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1799,(R Z5183 u48 48),Z1799,Z1799⟩,⟨(R (R Z2645 u83 83) u116 116),Z6168,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3393,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R (R Z7262 u82 82) u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4634 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1976 u104 104),Z5557,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6604 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3842,Z7588,Z269⟩,⟨Z1260,Z4866,Z1260,Z1260⟩,⟨Z2251,Z5778,Z2251,Z2251⟩,⟨Z3083,(R (R Z6755 u68 68) u82 82),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z450 65),Z4104,(R (R Z7799 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5051 u48 48),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z6891,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4405 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1827,(R (R Z5348 u48 48) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2727 113),(R Z6232 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3452,(R (R Z7048 u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z7288 u82 82),(R u1 Z91 1)⟩,⟨Z889,(R Z4712 u48 48),Z889,Z889⟩,⟨Z2095,(R (R Z5604 u48 48) u96 96),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3876,(R (R Z7617 u40 40) u104 104),(R Z298 u86 86)⟩,⟨(R u92 Z1317 92),Z4912,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2342,(R Z5811 u48 48),Z2342,Z2342⟩,⟨(R u63 Z3137 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4142,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u106 Z495 106)⟩,⟨Z1659,(R Z5086 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2532 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4456 u48 48),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1873,(R Z5384 u86 86),Z1873,Z1873⟩,⟨Z2767,Z6312,Z2767,Z2767⟩,⟨Z3496,(R Z7104 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3745,(R (R (R Z7370 u40 40) u83 83) u104 104),(R Z166 u20 20)⟩,⟨(R Z1072 u86 86),Z4746,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2171 106),(R Z5709 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),(R Z6684 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,Z7744,(R u79 Z340 79)⟩,⟨(R u92 Z1377 92),Z4981,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2377,(R Z5859 u48 48),Z2377,Z2377⟩,⟨(R Z3200 u30 30),(R Z6844 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4254 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 Z1752 106),Z5148,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2550 49),Z6118,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,(R (R Z6994 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z728 15),(R Z4520 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,(R Z5427 u48 48),Z1918,Z1918⟩,⟨Z2796,(R (R Z6422 u40 40) u104 104),Z2796,Z2796⟩,⟨Z3542,(R Z7163 u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4597,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1957,(R Z5533 u96 96),Z1957,Z1957⟩,⟨(R u127 Z2847 127),(R Z6558 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z3813,(R (R Z7468 u40 40) u104 104),Z249⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4849 u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2214,Z5755,Z2214,Z2214⟩,⟨(R u127 Z3049 127),(R Z6738 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4058 u86 86),Z7774,(R u1 Z414 1)⟩,⟨(R u94 Z1480 94),(R Z5025 u48 48),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6874 u68 68) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1810,(R Z5313 u86 86),Z1810,Z1810⟩,⟨Z2668,(R Z6194 u82 82),Z2668,Z2668⟩,⟨Z3403,Z7025,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),Z4676,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1993,Z5564,Z1993,Z1993⟩,⟨Z2912,(R Z6618 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z273,Z3849,(R Z7594 u116 116),Z273⟩,⟨Z1282,Z4878,Z1282,Z1282⟩,⟨(R (R Z2264 u42 42) u48 48),Z5782,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3094 u28 28),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z460,(R Z4108 u48 48),Z7806,Z460⟩,⟨Z1553,Z5055,Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6030,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z6899,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨Z1834,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R Z6260 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,(R Z7055 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R (R (R Z7300 u40 40) u83 83) u104 104),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R Z4720 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2105 u42 42),(R Z5621 u48 48),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),Z3881,(R Z7625 u108 108),(R u15 Z305 15)⟩,⟨Z1324,(R (R Z4941 u86 86) u96 96),Z1324,Z1324⟩,⟨Z2347,Z5816,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6809 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4156,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6084 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),Z6933,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z708,(R Z4470 u96 96),Z708,Z708⟩,⟨Z1886,(R (R Z5393 u48 48) u86 86),Z1886,Z1886⟩,⟨Z2774,(R (R Z6324 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3506,Z7135,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u1 Z201 1)⟩,⟨Z1083,Z4750,Z1083,Z1083⟩,⟨(R u106 Z2181 106),(R Z5714 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3005 106),Z6710,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R (R Z7750 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R u92 Z1424 92),(R Z5002 u96 96),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u106 Z2381 106),(R Z5865 u48 48),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3208,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u86 86) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1758 106),Z5155,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3342,(R Z6998 u116 116),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z734 15),(R Z4550 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,Z5464,Z1923,Z1923⟩,⟨(R Z2803 u86 86),(R Z6432 u108 108),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3566,(R Z7167 u116 116),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R (R Z7179 u82 82) u83 83),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4574 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1932,(R Z5477 u48 48),Z1932,Z1932⟩,⟨(R u63 Z2811 63),Z6444,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R (R Z7396 u83 83) u116 116),(R u65 Z221 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4764 u48 48),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5720 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3013,(R Z6718 u68 68),Z3013,Z3013⟩⟩,⟨⟨(R Z374 u24 24),Z4011,Z7757,(R Z374 u24 24)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5010 u96 96),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u106 Z2386 106),(R Z5954 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3214,(R (R Z6858 u68 68) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z562,(R (R Z4297 u48 48) u86 86),Z562,Z562⟩,⟨Z1782,(R Z5161 u48 48),Z1782,Z1782⟩,⟨(R u49 Z2597 49),(R Z6152 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z7009 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4607 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1968,(R Z5540 u96 96),Z1968,Z1968⟩,⟨Z2859,Z6572,Z2859,Z2859⟩⟩,⟨⟨Z261,Z3827,(R (R Z7473 u40 40) u104 104),Z261⟩,⟨Z1236,(R Z4857 u96 96),Z1236,Z1236⟩,⟨Z2235,Z5760,Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R Z7787 u108 108),(R u65 Z434 65)⟩,⟨Z1499,(R Z5032 u48 48),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6879 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z643,Z4374,Z643,Z643⟩,⟨Z1815,(R Z5331 u86 86),Z1815,Z1815⟩,⟨(R Z2673 u20 20),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3432,(R Z7031 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,(R Z5581 u48 48),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z286,Z3863,(R Z7602 u116 116),Z286⟩,⟨Z1288,(R Z4899 u48 48),Z1288,Z1288⟩,⟨Z2317,Z5787,Z2317,Z2317⟩,⟨(R u92 Z3110 92),(R (R Z6777 u68 68) u83 83),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4125 u86 86),(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z481 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5078 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6043,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4426 u96 96),Z689,Z689⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5376 u86 86),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2750,(R Z6272 u83 83),Z2750,Z2750⟩,⟨Z3465,(R Z7066 u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3729,(R (R Z7329 u83 83) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨Z1046,Z4733,Z1046,Z1046⟩,⟨(R u106 Z2113 106),(R Z5668 u48 48),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,(R (R Z6652 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z317 15),Z3886,Z7733,(R u15 Z317 15)⟩,⟨Z1341,(R Z4949 u86 86),Z1341,Z1341⟩,⟨Z2368,(R Z5832 u48 48),Z2368,Z2368⟩,⟨(R u127 Z3165 127),(R Z6814 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4174 u48 48),(R Z7845 u108 108),(R u15 Z513 15)⟩,⟨Z1712,Z5113,Z1712,Z1712⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z714 94),Z4494,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1897,(R Z5409 u86 86),Z1897,Z1897⟩,⟨Z2779,Z6344,Z2779,Z2779⟩,⟨Z3525,(R (R Z7152 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z7194 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4580,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1942,Z5501,Z1942,Z1942⟩,⟨(R u63 Z2824 63),(R (R Z6541 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R Z7446 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z4802 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R (R Z5728 u48 48) u96 96),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6727 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4018,(R Z7762 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,Z5016,Z1447,Z1447⟩,⟨Z2390,(R Z5959 u68 68),Z2390,Z2390⟩,⟨(R u94 Z3219 94),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z583,(R Z4302 u86 86),Z583,Z583⟩,⟨Z1796,(R Z5168 u48 48),Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R (R Z7016 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7256 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4616,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),Z5550,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6600,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z265,Z3831,(R Z7486 u116 116),Z265⟩,⟨Z1248,Z4863,Z1248,Z1248⟩,⟨(R Z2240 u108 108),Z5774,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3071,(R (R Z6749 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R Z7794 u116 116),(R u65 Z446 65)⟩,⟨(R u94 Z1545 94),Z5046,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R Z2503 u108 108),(R (R Z6009 u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6884 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4400,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1821,(R Z5337 u86 86),Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,Z7036,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R (R Z7284 u82 82) u108 108) u116 116),Z88⟩,⟨(R Z885 u20 20),Z4706,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2028 u104 104),Z5586,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,Z3873,(R (R Z7614 u40 40) u104 104),Z295⟩,⟨Z1308,(R Z4905 u86 86),Z1308,Z1308⟩,⟨Z2326,Z5805,Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6785 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4134,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R Z485 u42 42)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5083 u86 86),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u113 Z2529 113),Z6062,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6917 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4450,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R Z5380 u86 86),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨Z2761,Z6298,Z2761,Z2761⟩,⟨Z3491,Z7097,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,(R Z7360 u83 83),(R Z162 u20 20)⟩,⟨Z1065,Z4742,Z1065,Z1065⟩,⟨(R u106 Z2168 106),(R Z5702 u48 48),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2991 u42 42),Z6670,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3959 u48 48),(R (R Z7741 u40 40) u104 104),(R u79 Z331 79)⟩,⟨(R Z1366 u28 28),(R Z4962 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2374 u42 42) u48 48),Z5855,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3188,(R Z6839 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z524 15),Z4184,(R Z7849 u116 116),(R u15 Z524 15)⟩,⟨(R Z1736 u42 42),(R Z5138 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6108 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R Z6968 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z719,Z4510,Z719,Z719⟩,⟨Z1905,(R Z5415 u86 86),Z1905,Z1905⟩,⟨Z2790,Z6412,Z2790,Z2790⟩,⟨Z3536,(R (R Z7156 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7201 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4588,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1950 u40 40),Z5518,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,Z7452,(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),Z4824,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,(R (R Z5747 u48 48) u96 96),Z2210,Z2210⟩,⟨(R u63 Z3035 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z406,Z4038,(R Z7767 u116 116),Z406⟩,⟨(R Z1471 u30 30),Z5020,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2394,(R (R Z5968 u68 68) u83 83),Z2394,Z2394⟩,⟨(R u94 Z3223 94),(R (R Z6871 u68 68) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u92 Z603 92),Z4332,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1800,(R Z5187 u48 48),Z1800,Z1800⟩,⟨Z2652,(R (R Z6172 u82 82) u83 83),Z2652,Z2652⟩,⟨Z3395,(R (R Z7020 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R Z7263 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R Z4636 u48 48),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R u88 Z2889 88),Z6608,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z270,Z3843,(R (R Z7590 u40 40) u104 104),Z270⟩,⟨Z1273,Z4867,Z1273,Z1273⟩,⟨Z2252,(R Z5779 u48 48),Z2252,Z2252⟩,⟨Z3085,(R (R Z6756 u68 68) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z452 65),(R Z4105 u48 48),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z452 65)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5052 u48 48),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6024 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4406 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,(R (R Z5359 u48 48) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2731 113),(R Z6236 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3454,(R (R Z7050 u82 82) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R (R Z7290 u82 82) u116 116),(R u1 Z92 1)⟩,⟨Z936,(R Z4714 u48 48),Z936,Z936⟩,⟨Z2096,Z5611,Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3878,(R Z7618 u108 108),(R Z299 u86 86)⟩,⟨(R u92 Z1318 92),Z4915,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2343,(R Z5812 u48 48),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6791 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4146 u96 96),(R (R Z7828 u40 40) u104 104),(R u106 Z498 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z6927 u83 83) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4460,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1874,(R (R Z5386 u48 48) u86 86),Z1874,Z1874⟩,⟨Z2768,Z6320,Z2768,Z2768⟩,⟨Z3498,(R (R Z7130 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3746,(R (R (R Z7377 u40 40) u83 83) u104 104),(R Z167 u20 20)⟩,⟨(R Z1074 u86 86),(R Z4747 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2172 106),(R Z5711 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),(R Z6688 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3986 u86 86),Z7746,(R u79 Z341 79)⟩,⟨(R Z1393 u83 83),(R Z4987 u48 48),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2378,Z5862,Z2378,Z2378⟩,⟨(R Z3201 u30 30),(R Z6846 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4258 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u106 Z1753 106),Z5151,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2551 49),Z6120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3326,Z6995,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z730 15),(R Z4534 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1919,Z5428,Z1919,Z1919⟩,⟨Z2800,(R (R Z6423 u40 40) u104 104),Z2800,Z2800⟩,⟨Z3553,(R (R Z7164 u108 108) u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7221 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z4600,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1958,(R Z5534 u96 96),Z1958,Z1958⟩,⟨(R u127 Z2849 127),Z6562,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z250,Z3814,(R (R (R Z7469 u40 40) u104 104) u108 108),Z250⟩,⟨(R u88 Z1218 88),(R Z4850 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2215,Z5756,Z2215,Z2215⟩,⟨(R u127 Z3050 127),(R Z6739 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4062,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u1 Z415 1)⟩,⟨(R u94 Z1481 94),Z5026,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5990 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4354 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1811,(R Z5317 u86 86),Z1811,Z1811⟩,⟨(R Z2669 u20 20),(R Z6196 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3412,(R Z7027 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z811,(R Z4678 u48 48),Z811,Z811⟩,⟨(R Z1999 u40 40),(R Z5573 u48 48),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2917 49),Z6624,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z275,Z3854,Z7596,Z275⟩,⟨Z1283,(R Z4879 u48 48),Z1283,Z1283⟩,⟨Z2295,(R Z5783 u48 48),Z2295,Z2295⟩,⟨(R Z3095 u28 28),(R (R Z6762 u68 68) u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z462,Z4112,(R (R Z7809 u108 108) u116 116),Z462⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5056,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2516 49),Z6032,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4418,Z676,Z676⟩,⟨Z1838,(R (R Z5370 u86 86) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2739 113),(R Z6264 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R Z7058 u83 83),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7305 u83 83),(R u1 Z104 1)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R Z5647 u48 48),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R (R Z6647 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7626 u108 108),(R u15 Z308 15)⟩,⟨(R u94 (R u92 Z1326 92) 94),(R Z4942 u86 86),(R u94 (R u92 Z1326 92) 94),(R u94 (R u92 Z1326 92) 94)⟩,⟨Z2348,(R Z5824 u48 48),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6810 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4158,(R (R Z7832 u40 40) u104 104),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5098 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4476,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1892,(R (R Z5404 u48 48) u86 86),Z1892,Z1892⟩,⟨Z2775,Z6328,Z2775,Z2775⟩,⟨Z3517,Z7136,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3763,(R (R (R Z7381 u40 40) u83 83) u104 104),(R u1 Z207 1)⟩,⟨Z1086,(R Z4752 u86 86),Z1086,Z1086⟩,⟨(R u106 Z2182 106),(R Z5715 u96 96),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3007 106),Z6712,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z349,Z4000,(R (R (R Z7751 u40 40) u104 104) u116 116),Z349⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5003 u96 96),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2382,(R Z5869 u48 48),Z2382,Z2382⟩,⟨(R u94 Z3210 94),(R (R Z6851 u68 68) u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4278 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1761,Z5156,Z1761,Z1761⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6142 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3345,Z6999,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z735 15),Z4556,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1924,Z5467,Z1924,Z1924⟩,⟨(R Z2804 u86 86),Z6434,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3572,Z7168,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33790 ok33790)
