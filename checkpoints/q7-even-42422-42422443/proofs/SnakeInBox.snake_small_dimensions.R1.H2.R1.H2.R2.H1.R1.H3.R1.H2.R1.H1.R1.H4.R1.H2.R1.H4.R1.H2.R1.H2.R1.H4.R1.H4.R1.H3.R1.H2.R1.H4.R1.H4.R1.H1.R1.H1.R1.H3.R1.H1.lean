import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s29269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260637044752) (lf 936857580318883910) (lf 57349)) (node (lf 6509830173) (lf 9298086838244058185752) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300615) (lf 860290892048072712) (lf 114912858300615) (lf 114912858300615)) (node (lf 140754200477880) (lf 909804095509135372) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1006739467) (lf 138550546030716) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 113261777895470) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999919527894007962) (lf 882798991828877354) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067569) (lf 97866467393556) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 83570400100368) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 1116994974249844794) (lf 16711622837) (lf 16711622837)) (node (lf 15906676933) (lf 14966980688) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 127550328897572) (lf 3309867) (lf 3309867))) (node (node (lf 828750302635278472) (lf 1008926169741606928) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1026932878448541828) (lf 9298167921729048674362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927727) (lf 7453250292487068925960) (lf 7449927727) (lf 7449927727)) (node (lf 3408225) (lf 7453331383668640809016) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 1134996726496591896) (lf 13959397456) (lf 1204363)) (node (lf 1368227) (lf 981870486713909276) (lf 1368227) (lf 1368227)) (node (lf 53331750412305) (lf 765688908842614796) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 7674674273965792755724) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 102265521045562) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 981886979388424238) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 1004417078058942514) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 111060607123476) (lf 3252619) (lf 3252619))) (node (node (lf 99516339658901) (lf 13690585104) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816351084699) (lf 138552156782716) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1564764) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 108862791794726) (lf 3359035) (lf 3359035))) (node (node (lf 12550627467) (lf 9297861658262689251352) (lf 12550627467) (lf 12550627467)) (node (lf 7047094343) (lf 136347495825472) (lf 7047094343) (lf 7047094343)) (node (lf 7852679251) (lf 103363220307976) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 1062950674377703480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 12080930862) (lf 15838642284) (lf 9463472261)) (node (lf 1035927981061849222) (lf 819740898383806492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 1004417076045676564) (lf 14698602707) (lf 14698602707)) (node (lf 114852675792889672658288700) (lf 882782500563746828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171471) (lf 123158993854560) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 123158993305646) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 11408850980) (lf 3490065) (lf 3490065))) (node (node (lf 5838659603) (lf 12080513040) (lf 5838659603) (lf 5838659603)) (node (lf 103916399665309) (lf 138550545711216) (lf 103916399665309) (lf 103916399665309)) (node (lf 8255283307) (lf 1062977068226936936) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973))) (node (node (lf 103914386137229) (lf 927840489486008344) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509478091) (lf 1135030265090900064) (lf 129206509478091) (lf 129206509478091)) (node (lf 1675405039932162148) (lf 909801897694150664) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3187075) (lf 114361826410556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 138549404860462) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 981896879422521372) (lf 15771984011) (lf 15771984011)) (node (lf 12618104422856248573974) (lf 122609505796132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105591) (lf 828743699055018004) (lf 2105591) (lf 2105591))) (node (node (lf 10035389081661512728584) (lf 1117015863829921888) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 1135030259721961518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 13288333382) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1044942872669356068) (lf 3490079) (lf 3490079))) (node (node (lf 31337759285257) (lf 138546787123216) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 9150566945342316298294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 7231790284410349322248) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539279) (lf 6936804531906789441586) (lf 3539279) (lf 3539279))) (node (node (lf 1319063) (lf 918836588765986840) (lf 1319063) (lf 1319063)) (node (lf 112713566560397) (lf 9298140915524447191126) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 8707908112678497615880) (lf 16577880247) (lf 16577880247)) (node (lf 10939293760) (lf 891820484533469252) (lf 10939293760) (lf 10939293760))))) (node (node (node (node (lf 155655) (lf 10939662352) (lf 129755660517446) (lf 155655)) (node (lf 4362346513) (lf 9150593950447406153752) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 76971988254732) (lf 2056315) (lf 2056315))) (node (node (lf 2885902347) (lf 112162401181750) (lf 2885902347) (lf 2885902347)) (node (lf 63225878470707) (lf 138550545711150) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 936842187357421610) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034785) (lf 828743701471100948) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182728842672787832836) (lf 98966515712016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 117659824472128) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 1044949475577888848) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 6936741474914936373286) (lf 3506479) (lf 3506479))) (node (node (lf 1946378251) (lf 138546787516432) (lf 1946378251) (lf 1946378251)) (node (lf 127008023109831) (lf 119860458373184) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407344877774) (lf 6936777487219280986120) (lf 131407344877774) (lf 131407344877774)) (node (lf 3514795) (lf 846777892800528440) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 98966516031516) (lf 1044949469739319376) (lf 7158066364012550996100)) (node (lf 160535408844834) (lf 1134992876326207516) (lf 160535408844834) (lf 160535408844834)) (node (lf 7583965201) (lf 909804096918732812) (lf 7583965201) (lf 7583965201)) (node (lf 9298289549712696230074) (lf 8707691942095406694412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 13691805760) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 1135009369000722478) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827023) (lf 12819300408) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 9932865556) (lf 3318163) (lf 3318163))) (node (node (lf 12147957909) (lf 123151745138704) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029098) (lf 1117005969366122574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 15570108511) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 11140825126) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 83567179055128) (lf 1286173) (lf 1286173)) (node (lf 5436383241) (lf 1008919579919646798) (lf 5436383241) (lf 5436383241)) (node (lf 7718199347) (lf 7305793433487435923464) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 8560172059089269456956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 10939269166) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 918836589034422300) (lf 15637733513) (lf 15637733513)) (node (lf 14698569875) (lf 81370236551188) (lf 14698569875) (lf 14698569875)) (node (lf 140754468946108) (lf 114358605185036) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 3154239499) (lf 1008919577168183374) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508503) (lf 963883575726948398) (lf 65424767508503) (lf 65424767508503)) (node (lf 942115) (lf 13154115652) (lf 942115) (lf 942115)) (node (lf 3293461) (lf 846777889042399268) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 112162400288784) (lf 10268893319) (lf 10268893319)) (node (lf 16980091061) (lf 9150422830154240180278) (lf 16980091061) (lf 16980091061)) (node (lf 16040960235) (lf 630578717038575624) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 8560181056392919564330) (lf 3342663) (lf 3342663))) (node (node (lf 846764701413228684) (lf 98966247964696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 129206375243915) (lf 8043744299713359953998) (lf 129206375243915) (lf 129206375243915)) (node (lf 8121147479) (lf 936823495458422792) (lf 8121147479) (lf 8121147479)) (node (lf 3416479) (lf 936852084371357756) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 13691682979) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 1135019266753396764) (lf 1400973) (lf 1400973)) (node (lf 1108007568553951430) (lf 1826852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 9932406804) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 1135043456478969976) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 100067638247478) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 1044943978019749958) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 13288128548) (lf 3227941) (lf 3227941))) (node (node (lf 10330428896601853558792) (lf 123158993305616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 581699) (lf 9298276005921082507318) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 8559955857719852957704) (lf 16980484331) (lf 16980484331)) (node (lf 3342675) (lf 8707709977384637136946) (lf 3342675) (lf 3342675))) (node (node (lf 1269911) (lf 927825091357048856) (lf 1269911) (lf 1269911)) (node (lf 130306155323533) (lf 9150593986731289870426) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 6789068428839538032652) (lf 2039929) (lf 2039929)) (node (lf 138549404860483) (lf 114362363281476) (lf 138549404860483) (lf 138549404860483))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151089598488) (lf 114362765934666) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 9298275989428408090648) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125297806) (lf 9127583752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332411) (lf 6936723446222775697420) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 100066497790006) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 1008906378532012078) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567320846489067610) (lf 14966669354) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657838145) (lf 8560136008302017871892) (lf 8657838145) (lf 8657838145))) (node (node (lf 1243008891927830532) (lf 1008892084880637968) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 67624059232283) (lf 136351522422848) (lf 67624059232283) (lf 67624059232283)) (node (lf 7986798631) (lf 122609506091088) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 7231970444888118886438) (lf 3227955) (lf 3227955))) (node (node (lf 3959644171) (lf 6715317487938654404632) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575865442498) (lf 138552156323904) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 70926084186193) (lf 97865662087176) (lf 70926084186193) (lf 70926084186193)) (node (lf 3228003) (lf 8560181064089500958776) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483101701) (lf 112160655302684) (lf 1044949470544724048) (lf 2483101701)) (node (lf 1368103) (lf 112162266906652) (lf 1368103) (lf 1368103)) (node (lf 14027440332) (lf 9396019212) (lf 14027440332) (lf 14027440332)) (node (lf 68727732019261) (lf 103363488743436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1206980094371930116) (lf 123156241842240) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 103915996995733) (lf 119852807749678) (lf 103915996995733) (lf 103915996995733)) (node (lf 106390194929471084095471648) (lf 909830485197799484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 1044916484390486036) (lf 3178765) (lf 3178765))) (node (node (lf 12147925125) (lf 100067638165520) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 1008926175378800730) (lf 1548349) (lf 1548349)) (node (lf 7584161893) (lf 15839518828) (lf 7584161893) (lf 7584161893)) (node (lf 3375425) (lf 6936804527508742930474) (lf 3375425) (lf 3375425))) (node (node (lf 51129237020685) (lf 1008889885857529880) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 117661435297878) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 8560172030501967134728) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 891816086486958140) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617319431) (lf 113254932701230) (lf 2617319431) (lf 2617319431)) (node (lf 127555698213000) (lf 112160655540252) (lf 127555698213000) (lf 127555698213000)) (node (lf 14161584277) (lf 103360468844580) (lf 14161584277) (lf 14161584277)) (node (lf 1056891) (lf 9395994636) (lf 1056891) (lf 1056891))) (node (node (lf 5301985295) (lf 1008923975214694486) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 1117005965339246638) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1044942878508122180) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 909830483788398628) (lf 3473689) (lf 3473689))) (node (node (lf 14429642899) (lf 1135007169977434128) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 981884780365217846) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 7305541231908302716936) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 114360618450986) (lf 3260747) (lf 3260747))) (node (node (lf 270359) (lf 819738699360550936) (lf 270359) (lf 270359)) (node (lf 8043708269824413548682) (lf 8265123242996786741326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 945830696323792904) (lf 7986798679) (lf 7986798679)) (node (lf 3408255) (lf 129754989428796) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1140924423) (lf 113261777895491) (lf 1140924423) (lf 1140924423)) (node (lf 1941693) (lf 1008892085954936860) (lf 1941693) (lf 1941693)) (node (lf 9076798001593970114710) (lf 127550328922148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 7453232284685629177876) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 819738698689216528) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058262908952) (lf 1008906384169500726) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7852630117) (lf 13556596799) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 114355383959588) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462613) (lf 963883575726948368) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630403) (lf 1008908577555349562) (lf 1630403) (lf 1630403)) (node (lf 15906676941) (lf 936823494652755976) (lf 15906676941) (lf 15906676941)) (node (lf 3490139) (lf 114361155321906) (lf 3490139) (lf 3490139))) (node (node (lf 1237135) (lf 1116976278525181976) (lf 1237135) (lf 1237135)) (node (lf 8707800064226900869260) (lf 1117015860944175200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13872528070710259515496) (lf 7674512144379207122956) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 89620666875920) (lf 13154287684) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1335429) (lf 927831143637172248) (lf 13556940874) (lf 1335429)) (node (lf 303139) (lf 85766202310684) (lf 303139) (lf 303139)) (node (lf 6510223439) (lf 1044940126038065160) (lf 6510223439) (lf 6510223439)) (node (lf 16980599019) (lf 6936777489418304241676) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 927843788759089210) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 102258876825646) (lf 133603213615283) (lf 133603213615283)) (node (lf 1826911) (lf 1062972119015325738) (lf 1826911) (lf 1826911)) (node (lf 141304157634784) (lf 7674728321559367811092) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 99516339626131) (lf 12079972368) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 119860459110490) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 115455097012306) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 8707709970787567370278) (lf 3506487) (lf 3506487))) (node (node (lf 12550643867) (lf 8043483061248158040088) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 1117012562409111616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323209296) (lf 101164197019656) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3178861) (lf 12348784696) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630618117) (lf 981874339434151964) (lf 15838576732) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1008905283047260188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1062926485121916940) (lf 1728595) (lf 1728595)) (node (lf 68727329366077) (lf 7453367388276404027404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 112710479093893) (lf 136347495456832) (lf 112710479093893) (lf 112710479093893)) (node (lf 101167217918100) (lf 138546787123246) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709957996704) (lf 14966816828) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326221) (lf 828753594659684388) (lf 3326221) (lf 3326221))) (node (node (lf 1677910023) (lf 113261777895440) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 123157382824032) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016101) (lf 127556167467100) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 7674692304856976687146) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736280084) (lf 819754098428919832) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328513094792527882) (lf 1117012568046501978) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867109) (lf 891787499184635912) (lf 68727597867109) (lf 68727597867109)) (node (lf 3424633) (lf 111063291478076) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597689991) (lf 10939662382) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 1116978477548437532) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14094467220) (lf 122608700391460) (lf 14094467220) (lf 14094467220)) (node (lf 974959) (lf 1062926485121892364) (lf 974959) (lf 974959))) (node (node (lf 44531361882121) (lf 1117012562409111587) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 1117012562409111598) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 909835989198389318) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 1044938474622779428) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 13690732560) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 1135007169977516086) (lf 1564859) (lf 1564859)) (node (lf 68727060930667) (lf 8707493781512778776584) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 129753781469226) (lf 3408207) (lf 3408207))) (node (node (lf 778267) (lf 8264961083723387158552) (lf 778267) (lf 778267)) (node (lf 114912724082885) (lf 1117005965339525198) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 9127755784) (lf 16712130791) (lf 16712130791)) (node (lf 3539327) (lf 8707908141265799938108) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10268778631) (lf 12080930928) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810471) (lf 100067638165550) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398212635) (lf 12819152934) (lf 51133398212635) (lf 51133398212635)) (node (lf 1958079) (lf 6789167512429386874900) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 927825091356721168) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 102266661503034) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 111057050501194) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 753700) (lf 3326247) (lf 3326247))) (node (node (lf 6789122479188201341064) (lf 1117005965339246608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1459221259480481796) (lf 1008918479200059450) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211047) (lf 74774575611912) (lf 7584211047) (lf 7584211047)) (node (lf 3293533) (lf 11946328114) (lf 3293533) (lf 3293533))) (node (node (lf 8191210140627507527822) (lf 112160387498008) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 860264503768612872) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 8707529812508821061644) (lf 136905775456441) (lf 136905775456441)) (node (lf 100066497314832) (lf 1044942873474957380) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 90117) (lf 117658683621392) (lf 8560226107782356140102) (lf 90117)) (node (lf 2214797329) (lf 8265123213309972791320) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967755) (lf 882810539452432392) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905708339384) (lf 936825693676011532) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812045835) (lf 138550545711171) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 123157382692910) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1126021967331868826) (lf 1004410480452206634) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067553) (lf 8560090972305744085012) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 1116976278524854288) (lf 15944596496403) (lf 15944596496403)) (node (lf 136901614280857) (lf 1135009372759359546) (lf 136901614280857) (lf 136901614280857)) (node (lf 129757943210180) (lf 114362027835472) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326251) (lf 1062977062656868388) (lf 3326251) (lf 3326251))) (node (node (lf 828750302635262088) (lf 123152819290128) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630279) (lf 1135009369001164858) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 93467615510536) (lf 7449731119) (lf 7449731119)) (node (lf 3440993) (lf 103366441533496) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 89620667023388) (lf 127557308317776) (lf 1335435)) (node (lf 1400995) (lf 1008892084880785436) (lf 1400995) (lf 1400995)) (node (lf 62127843434513) (lf 846753702135431180) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250203) (lf 101164465455116) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 1116994973108994106) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 1008908577555300398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843423) (lf 12819251250) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 114359142055956) (lf 3260675) (lf 3260675))) (node (node (lf 10537345173) (lf 113254932529168) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 963883582035247182) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781927) (lf 778332) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 114360350015526) (lf 3391803) (lf 3391803))) (node (node (lf 14698111115) (lf 98966247424024) (lf 14698111115) (lf 14698111115)) (node (lf 5436399625) (lf 138546787516480) (lf 5436399625) (lf 5436399625)) (node (lf 7852679219) (lf 846751502910849032) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 7305793462074738245692) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 100066497314862) (lf 1062977062656868444) (lf 10000343173)) (node (lf 1515687) (lf 918834390011133980) (lf 1515687) (lf 1515687)) (node (lf 16309215443) (lf 12819005460) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140973575) (lf 13691543664) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796951) (lf 13691125806) (lf 31339772796951) (lf 31339772796951)) (node (lf 876647) (lf 1004417079266902084) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 846774590507466788) (lf 3522833) (lf 3522833))) (node (node (lf 3691175943) (lf 136351522422800) (lf 3691175943) (lf 3691175943)) (node (lf 12685107357) (lf 1135043457619820664) (lf 12685107357) (lf 12685107357)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 882798991627550762) (lf 3260741) (lf 3260741))) (node (node (lf 6936696433977169445004) (lf 963869286505037848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113813212455051) (lf 136353133035632) (lf 113813212455051) (lf 113813212455051)) (node (lf 1675407238955417700) (lf 8707773004689676255240) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3219847) (lf 936852082760745020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 100067639058486) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 1008918477186793500) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116164807) (lf 122609640030244) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 846758097832935444) (lf 2105583) (lf 2105583))) (node (node (lf 10035389081661512712200) (lf 1135030262339436640) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 136347495825454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 14966898758) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1062957271447273508) (lf 3522847) (lf 3522847))) (node (node (lf 84626873552489231146975240) (lf 113263388508176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601568) (lf 1008906379606097974) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441399517284) (lf 7674512142180183867400) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162451) (lf 101167015591986) (lf 3162451) (lf 3162451))) (node (node (lf 1319055) (lf 9150422813661565763608) (lf 1319055) (lf 1319055)) (node (lf 130305886871693) (lf 1008923971792142422) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781975) (lf 1044909888126124040) (lf 16577781975) (lf 16577781975)) (node (lf 13691543619) (lf 8560181070686570725444) (lf 13691543619) (lf 13691543619))))) (node (node (node (node (lf 548871) (lf 136350381572112) (lf 13288505414) (lf 548871)) (node (lf 6509830161) (lf 9298167903037351002136) (lf 6509830161) (lf 6509830161)) (node (lf 113813078204559) (lf 936853734980976648) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615731) (lf 1044912086343516172) (lf 8389615731) (lf 8389615731))) (node (node (lf 5033517067) (lf 927841589735833654) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 100059853537326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555816989) (lf 1004417077522071594) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 8707691946493453205524) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243008891927830546) (lf 837755296490422288) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 33539064487979) (lf 119858847760448) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 1062963868517261392) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 6936777503711955402790) (lf 3522863) (lf 3522863))) (node (node (lf 3959660571) (lf 1135043453861691408) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 123158993305664) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129856946281) (lf 7231925392399170682888) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539297) (lf 7674728341350577111096) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1062963868517236816) (lf 1089541)) (node (lf 1315106069256880132) (lf 819754098697355292) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192721) (lf 936825694683004940) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 1206973497100812292) (lf 113260637044800) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273685835922) (lf 13690732590) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843297) (lf 14966784056) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 127553281785876) (lf 3326211) (lf 3326211))) (node (node (lf 99516339626117) (lf 7516569616) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 1135020367875637326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642343) (lf 15571083368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244349) (lf 127554489745446) (lf 3244349) (lf 3244349))) (node (node (lf 33537051025421) (lf 112160386957336) (lf 33537051025421) (lf 33537051025421)) (node (lf 7046995977) (lf 113263388786766) (lf 7046995977) (lf 7046995977)) (node (lf 16577880275) (lf 7674728314962298044424) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 882808888842813500) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 4496818222) (lf 13221666949) (lf 13221666949)) (node (lf 1515657) (lf 8264979100320919928860) (lf 1515657) (lf 1515657)) (node (lf 16309182611) (lf 93464864047140) (lf 16309182611) (lf 16309182611)) (node (lf 1153060609606910140) (lf 936825694481678348) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5301723147) (lf 1008919579315667022) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 981897974504865838) (lf 30239992635415) (lf 30239992635415)) (node (lf 106994141370981130044981282) (lf 14966882372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 936849882931986468) (lf 3326229) (lf 3326229))) (node (node (lf 12282175639) (lf 1008906378532012048) (lf 12282175639) (lf 12282175639)) (node (lf 16980091037) (lf 112162400370742) (lf 16980091037) (lf 16980091037)) (node (lf 16846266603) (lf 6567671468958578475016) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 7674755355251759988778) (lf 3457353) (lf 3457353))) (node (node (lf 846763051944411276) (lf 1116991673835913240) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314800843) (lf 8265105228598277226574) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8560226073697495678984) (lf 8121147447) (lf 8121147447)) (node (lf 3539325) (lf 115461338054716) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7305658333200028598407) (lf 13691682883) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941675) (lf 9298086840443081441308) (lf 1941675) (lf 1941675)) (node (lf 999917328870719638) (lf 6376095780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 1044916484390027284) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 702645106632753168) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023607) (lf 112162401321014) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 1062958376529264710) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 1044943972181000228) (lf 3260709) (lf 3260709))) (node (node (lf 10330428900450345598984) (lf 13691125776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 614467) (lf 112162668806202) (lf 614467) (lf 614467)) (node (lf 15906726093) (lf 846751500763168776) (lf 15906726093) (lf 15906726093)) (node (lf 3359063) (lf 882803389674061874) (lf 3359063) (lf 3359063))) (node (node (lf 1269903) (lf 981868287690801176) (lf 1269903) (lf 1269903)) (node (lf 130305886822541) (lf 9298167939321234718810) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440295481) (lf 7231790286609372577804) (lf 66528440295481) (lf 66528440295481)) (node (lf 83565232717840) (lf 8560226106682844512324) (lf 83565232717840) (lf 83565232717840))))) (node (node (node (node (lf 1106053) (lf 83567178965016) (lf 936859780952752202) (lf 1106053)) (node (lf 15100813465) (lf 98966515859484) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092566125265038) (lf 14966390792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266875) (lf 7674593209172499939340) (lf 8255266875) (lf 8255266875))) (node (node (lf 13624254603) (lf 1135007172595253302) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 100063074762798) (lf 100617462112403) (lf 100617462112403)) (node (lf 1567305453124927516) (lf 93464864456746) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249050873) (lf 8707709960891962720276) (lf 17249050873) (lf 17249050873))) (node (node (lf 86321931657363) (lf 85769423388688) (lf 86321931657363) (lf 86321931657363)) (node (lf 32439015923739) (lf 138550545711168) (lf 32439015923739) (lf 32439015923739)) (node (lf 6912794663) (lf 14094426194) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 7305757421183091310630) (lf 3277107) (lf 3277107))) (node (node (lf 6107389979) (lf 6862891440528599253016) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 1117005965339246656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161132323242088) (lf 8560090965708674318344) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260771) (lf 111063023042616) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630585349) (lf 112161126055964) (lf 1062963869054238800) (lf 4630585349)) (node (lf 30239724199943) (lf 927840489754443804) (lf 30239724199943) (lf 30239724199943)) (node (lf 123159329751244) (lf 14966423564) (lf 123159329751244) (lf 123159329751244)) (node (lf 70926889558125) (lf 846753701934104588) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537246859) (lf 10939662400) (lf 10537246859) (lf 10537246859)) (node (lf 103916265447573) (lf 123151745286190) (lf 103916265447573) (lf 103916265447573)) (node (lf 12987084341976450596896) (lf 936853738470637628) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244301) (lf 1062930883168403476) (lf 3244301) (lf 3244301))) (node (node (lf 6641530511650192507012) (lf 102266661453840) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 119858847940698) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121032805) (lf 1564788) (lf 8121032805) (lf 8121032805)) (node (lf 3408193) (lf 101166478721066) (lf 3408193) (lf 3408193))) (node (node (lf 51131384569877) (lf 83570400280600) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 1135024767532761174) (lf 50033081278475) (lf 50033081278475)) (node (lf 16309182643) (lf 882780301540491272) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 8560181066288524214332) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4764803079) (lf 119857706909742) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 927827290380304412) (lf 1400875) (lf 1400875)) (node (lf 1720516) (lf 122608163455012) (lf 1720516) (lf 1720516)) (node (lf 1056879) (lf 127552744914956) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 117658683834454) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1135020364117164078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 1062957271447494724) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 936852081955274788) (lf 3490073) (lf 3490073))) (node (node (lf 12282159239) (lf 102258876825616) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1008906378532094006) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 76974940848136) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 936842187156095018) (lf 3293515) (lf 3293515))) (node (node (lf 270351) (lf 918834389742698520) (lf 270351) (lf 270351)) (node (lf 8634004080183119200394) (lf 9150566958536455831630) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798647) (lf 9127559176) (lf 7986798647) (lf 7986798647)) (node (lf 3441023) (lf 12617416764) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13745036271621) (lf 117659825102934) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941645) (lf 9298167905236374257692) (lf 1941645) (lf 1941645)) (node (lf 1794139) (lf 129757338239012) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 7674593213570546450452) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 837753097467133968) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695576) (lf 100067638640694) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7315693637) (lf 13557555274) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1044949469739221028) (lf 3211559) (lf 3211559))) (node (node (lf 88520954912905) (lf 981897974504865808) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 102262098100282) (lf 1663171) (lf 1663171)) (node (lf 16980484301) (lf 9127100424) (lf 16980484301) (lf 16980484301)) (node (lf 3178845) (lf 11946131506) (lf 3178845) (lf 3178845))) (node (node (lf 1564823) (lf 1134990677303099416) (lf 1564823) (lf 1564823)) (node (lf 1062963875027697804) (lf 1135043453861691504) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 113643749955258445950943288) (lf 81373255860236) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 10939121680) (lf 1044942872669552708) (lf 10939121680) (lf 10939121680))))) (node (node (node (node (lf 1138823) (lf 1008895936929988632) (lf 8707908148962381332554) (lf 1138823)) (node (lf 319523) (lf 112160655392796) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 1062954524547579912) (lf 7583965263) (lf 7583965263)) (node (lf 16980599003) (lf 7674647252368028483596) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 963872585778118714) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 112162668757038) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 122606955954218) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 882786896999645204) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 100059182383120) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 123158993993824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831)) (node (lf 3178809) (lf 882796792604295206) (lf 3178809) (lf 3178809))) (node (node (lf 14698127515) (lf 8264843990133075312664) (lf 14698127515) (lf 14698127515)) (node (lf 5436399685) (lf 123152819290176) (lf 5436399685) (lf 5436399685)) (node (lf 13577380161132188991568) (lf 8560117987306438590472) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3244397) (lf 127555697705016) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483200005) (lf 1008895937198424092) (lf 950364) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 98966516400156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668972421186) (lf 81370236092436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329235005) (lf 107761535320076) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13758472325) (lf 138549404860480) (lf 13758472325) (lf 13758472325)) (node (lf 103366241173652) (lf 113263388508206) (lf 103366241173652) (lf 103366241173652)) (node (lf 140752589668512) (lf 122608163913788) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375377) (lf 846767993437601828) (lf 3375377) (lf 3375377))) (node (node (lf 3691192343) (lf 117659824472080) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656064114716) (lf 1117015864970772576) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 136355080093924) (lf 127550328922204) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522881) (lf 103365502009386) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280076) (lf 837768496938434584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519691862294538) (lf 1135026966556016730) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681444) (lf 8560181037701221892104) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3449251) (lf 909830484996472892) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 7516741678) (lf 10134560903) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 1134992876326354972) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1605780) (lf 108864469516324) (lf 1605780) (lf 1605780)) (node (lf 909407) (lf 76973599326220) (lf 909407) (lf 909407))) (node (node (lf 82209907356971112272592904) (lf 1117012565295038554) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 1135026961187029038) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 936857586962661446) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 891820483057057828) (lf 3359007) (lf 3359007))) (node (node (lf 13745439023113) (lf 123151745286160) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 1117004869988712502) (lf 1564855) (lf 1564855)) (node (lf 68727060930661) (lf 630578722407284744) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440975) (lf 11409457194) (lf 3440975) (lf 3440975))) (node (node (lf 188431) (lf 819738702581776408) (lf 188431) (lf 188431)) (node (lf 130306155323595) (lf 1135020364117442638) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130775) (lf 1044909887320719368) (lf 16712130775) (lf 16712130775)) (node (lf 10939293712) (lf 1062952873937961020) (lf 10939293712) (lf 10939293712)))) (node (node (node (lf 10268778629) (lf 136351522422819) (lf 10268778629) (lf 10268778629)) (node (lf 61026049810447) (lf 102266661453870) (lf 61026049810447) (lf 61026049810447)) (node (lf 104576584825608357357961242) (lf 14966636582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445859000902036996286) (lf 7231889370199221420052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 963853888912556048) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 112162669756474) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 1044946177043005514) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 15570108452) (lf 3162411) (lf 3162411))) (node (node (lf 720660063086346376) (lf 1135020364117164048) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369609413) (lf 112162669199418) (lf 15369609413) (lf 15369609413)) (node (lf 7584211023) (lf 6936741458422261956616) (lf 7584211023) (lf 7584211023)) (node (lf 3342685) (lf 1044932977064902706) (lf 3342685) (lf 3342685))) (node (node (lf 2214830105) (lf 1117004867975446552) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 105012487553032) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303956185273) (lf 828739301008506892) (lf 141303956185273) (lf 141303956185273)) (node (lf 102265520603152) (lf 1062957271984472132) (lf 102265520603152) (lf 102265520603152)))))) (node (node (node (node (node (lf 155653) (lf 119857706909712) (lf 13288308806) (lf 155653)) (node (lf 4362346521) (lf 9298140881439586730008) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967751) (lf 882780300131205128) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153058410315186360) (lf 945832893064970252) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885787659) (lf 837769597188259894) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 12080513070) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 891817740988891178) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067521) (lf 6936804515414115024916) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944596496389) (lf 1134990677302771728) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622809) (lf 13691682880) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 114355585384528) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 127551134302244) (lf 3359023) (lf 3359023))) (node (node (lf 1269787) (lf 1117015860944044048) (lf 1269787) (lf 1269787)) (node (lf 5839118407) (lf 9298276008120105762874) (lf 5839118407) (lf 5839118407)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 846777891189915704) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 98966515769372) (lf 129756331606096) (lf 1597579)) (node (lf 1466531) (lf 85769423536156) (lf 1466531) (lf 1466531)) (node (lf 7584096337) (lf 882782499154460684) (lf 7584096337) (lf 7584096337)) (node (lf 16846250171) (lf 828739303424589836) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559941) (lf 1135009371618508858) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 102262098051118) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827035) (lf 1062972119552196658) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 936830092528189460) (lf 3285391) (lf 3285391))) (node (node (lf 99516071190661) (lf 117653515911184) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001260109979) (lf 981897980544761934) (lf 138001260109979) (lf 138001260109979)) (node (lf 15503777959) (lf 1826908) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 936839988132839462) (lf 3473723) (lf 3473723))) (node (node (lf 14698373275) (lf 819738698689396760) (lf 14698373275) (lf 14698373275)) (node (lf 7047012361) (lf 1135043453861691456) (lf 7047012361) (lf 7047012361)) (node (lf 7986896947) (lf 8560136001704948105224) (lf 7986896947) (lf 7986896947)) (node (lf 3441009) (lf 107764756545596) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 102265520603182) (lf 127551134302300) (lf 13221568645)) (node (lf 1368201) (lf 8264961085922410414108) (lf 1368201) (lf 1368201)) (node (lf 14430134419) (lf 9932890132) (lf 14430134419) (lf 14430134419)) (node (lf 140754468946156) (lf 8560181039900245147660) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3154255887) (lf 136353133387896) (lf 3154255887) (lf 3154255887)) (node (lf 31339772698647) (lf 136353133035566) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 945863680263340100) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 936846584397053988) (lf 3178773) (lf 3178773))) (node (node (lf 5838921751) (lf 138550545711120) (lf 5838921751) (lf 5838921751)) (node (lf 16980091067) (lf 837769590544482358) (lf 16980091067) (lf 16980091067)) (node (lf 7315742763) (lf 129757338304620) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 8560172049193664806954) (lf 3293509) (lf 3293509))) (node (node (lf 720662262378037388) (lf 981883685014552600) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314784459) (lf 138552156323952) (lf 129207314784459) (lf 129207314784459)) (node (lf 1675407239156768868) (lf 909801899304763400) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3375485) (lf 8560226102284798001212) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208417415) (lf 102266662314042) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 112160655933468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211661586583) (lf 1564708) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 882786895388770324) (lf 2105567) (lf 2105567))) (node (node (lf 1543675923) (lf 136350381572208) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 138546787516462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 108864469696582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 107759924707364) (lf 3178789) (lf 3178789))) (node (node (lf 10330320810210796666888) (lf 117661435084816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11806492703664705568800) (lf 9150593966940080570422) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441600868452) (lf 81372987424776) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227987) (lf 103366038880306) (lf 3227987) (lf 3227987))) (node (node (lf 1564833) (lf 9297996766251510611992) (lf 1564833) (lf 1564833)) (node (lf 130306155323589) (lf 9298167937122211463254) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 1062924286635638792) (lf 16577781943) (lf 16577781943)) (node (lf 113260637044803) (lf 891820486144081988) (lf 113260637044803) (lf 113260637044803))))) (node (node (node (node (lf 155659) (lf 138549404860432) (lf 1044943972181180486) (lf 155659)) (node (lf 6510092321) (lf 1116976278525575192) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297862) (lf 945830694914506760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615707) (lf 1062926485121433612) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 981884785264377910) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 112162400288814) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718605853) (lf 1004418177033715754) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969249) (lf 7674692292762348781588) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243006692703223812) (lf 85766202163216) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064422427) (lf 123157382692928) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274535) (lf 1062972121565462608) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 6936804525309719674918) (lf 3162419) (lf 3162419))) (node (node (lf 6107144219) (lf 702645107840745496) (lf 6107144219) (lf 6107144219)) (node (lf 127007486173319) (lf 13691125824) (lf 127007486173319) (lf 127007486173319)) (node (lf 70926084186217) (lf 7453286321284087955464) (lf 70926084186217) (lf 70926084186217)) (node (lf 3162467) (lf 107764488110136) (lf 3162467) (lf 3162467)))) (node (node (node (lf 872488965) (lf 837759151358033948) (lf 114356994670672) (lf 872488965)) (node (lf 1315106069256880132) (lf 837768497206870044) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709085573325) (lf 1004417075508805644) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727732084845) (lf 7305757406889440149516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1206980094371930122) (lf 117658683621440) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103916265447603) (lf 113254932676654) (lf 103916265447603) (lf 103916265447603)) (node (lf 12987084341976450695248) (lf 882808887433527356) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 136347495284752) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 117659824685142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7584161895) (lf 15839256684) (lf 7584161895) (lf 7584161895)) (node (lf 3277117) (lf 11141021734) (lf 3277117) (lf 3277117))) (node (node (lf 51129505521677) (lf 927825091356901400) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047094281) (lf 981902380201885782) (lf 7047094281) (lf 7047094281)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 7453376421863937851452) (lf 3539313) (lf 3539313)))) (node (node (node (lf 882786900221427845) (lf 13691543598) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1908921) (lf 837755300114546716) (lf 1908921) (lf 1908921)) (node (lf 133605361377491) (lf 122606955348004) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105000063164) (lf 8560226075896518934540) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 3154239495) (lf 113260637323342) (lf 3154239495) (lf 3154239495)) (node (lf 65424633258023) (lf 1008919572671741998) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 107758515617860) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 12348489764) (lf 3375385) (lf 3375385))) (node (node (lf 14429659287) (lf 100063074762768) (lf 14429659287) (lf 14429659287)) (node (lf 1135011022429913244) (lf 927841584031465526) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726091) (lf 6936606350433440595976) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 111062083518506) (lf 3162443) (lf 3162443))) (node (node (lf 846764701413179532) (lf 1135006072345427992) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 120410416439435) (lf 963883577471844430) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896983) (lf 8707800026287440527368) (lf 7986896983) (lf 7986896983)) (node (lf 3359103) (lf 12617220156) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122313) (lf 113261777895459) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 8043744272225569259548) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553951382) (lf 14966030372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 1062930883167944724) (lf 2056415) (lf 2056415))) (node (node (lf 3422740499) (lf 83565970915344) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 927841590876684342) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 936859785985917002) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 13556596772) (lf 3309861) (lf 3309861))) (node (node (lf 10330428900450345582600) (lf 136353133035536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 680003) (lf 927843783054721082) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 882780298319003656) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424599) (lf 8560172053591711318066) (lf 3424599) (lf 3424599))) (node (node (lf 1564827) (lf 1008889885857677336) (lf 1564827) (lf 1564827)) (node (lf 1062963875027697860) (lf 1135026961187209306) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 70926621122665) (lf 7305577262904345001996) (lf 70926621122665) (lf 70926621122665)) (node (lf 89620398407696) (lf 127556503011396) (lf 89620398407696) (lf 89620398407696))))) (node (node (node (node (lf 1138821) (lf 89620398735384) (lf 13556744266) (lf 1138821)) (node (lf 123156108116120) (lf 819740897712652316) (lf 123156108116120) (lf 123156108116120)) (node (lf 8781650092016033906830) (lf 105012488011784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 6789167508031340363788) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476787339) (lf 102265520652346) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1116992771199516718) (lf 133602945179827) (lf 133602945179827)) (node (lf 12839492374438441861148) (lf 122606955757610) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 7305793440084505690132) (lf 17249050849) (lf 17249050849))) (node (node (lf 99516071190675) (lf 1116978477548142608) (lf 99516071190675) (lf 99516071190675)) (node (lf 67623924949035) (lf 113263389343822) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040927463) (lf 14093639762) (lf 16040927463) (lf 16040927463)) (node (lf 3326259) (lf 7453331373773036159014) (lf 3326259) (lf 3326259))) (node (node (lf 10537361555) (lf 702645109048705048) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 1135020364117164096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577312605488510992464) (lf 8707664918298619166728) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3309923) (lf 114361557975096) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409392645) (lf 112160655564828) (lf 14093811794) (lf 1409392645)) (node (lf 56628540203047) (lf 963869286773473308) (lf 56628540203047) (lf 56628540203047)) (node (lf 15034097870) (lf 76972190040076) (lf 15034097870) (lf 15034097870)) (node (lf 70926889558109) (lf 8707709956493916209164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13758472331) (lf 136347495432227) (lf 13758472331) (lf 13758472331)) (node (lf 846777897163571348) (lf 7516717102) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 141302345375905) (lf 936852082962071612) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260685) (lf 1044916485195890708) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 12080119824) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 1117012566435889242) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098345) (lf 950367) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 828755796099006506) (lf 3440961) (lf 3440961))) (node (node (lf 51131384569869) (lf 1116976278525034520) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 1008926176989413466) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1126035163082014898) (lf 7674737322161552801800) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3342709) (lf 8707755018878469062716) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2617434119) (lf 123156241842222) (lf 2617434119) (lf 2617434119)) (node (lf 32438747488267) (lf 1008892084880932892) (lf 32438747488267) (lf 32438747488267)) (node (lf 1720468) (lf 107764957872164) (lf 1720468) (lf 1720468)) (node (lf 1007735) (lf 129751768203276) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 1008926174237950042) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1135024762163740718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 12616957988) (lf 3391773) (lf 3391773))) (node (node (lf 14429642887) (lf 112162668757008) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 100063074844726) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 630578720796672008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 936842188766707754) (lf 3342667) (lf 3342667))) (node (node (lf 221207) (lf 7600878297068635340824) (lf 221207) (lf 221207)) (node (lf 8634058123378647646346) (lf 9298140911126400680014) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 127552476479496) (lf 7986667575) (lf 7986667575)) (node (lf 3473791) (lf 1044938474623041596) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1677860873) (lf 119858848358490) (lf 1677860873) (lf 1677860873)) (node (lf 129754989936780) (lf 1134992876326748188) (lf 129754989936780) (lf 129754989936780)) (node (lf 51133398278219) (lf 14966226980) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023615) (lf 91269397528596) (lf 2023615) (lf 2023615))) (node (node (lf 10403094675) (lf 83567178874896) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 1116992775226589238) (lf 12416639157) (lf 12416639157)) (node (lf 7315693605) (lf 13556768842) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 1062963868517138468) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349909) (lf 1008919572671741968) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 1116994970222854202) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598604) (lf 1044909887320260616) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3244381) (lf 127555295051826) (lf 3244381) (lf 3244381))) (node (node (lf 1826967) (lf 981896879154085912) (lf 1826967) (lf 1826967)) (node (lf 1062962225558880396) (lf 1826879) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872528070710259515448) (lf 666609716838957068) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 4496670736) (lf 107759924904004) (lf 4496670736) (lf 4496670736))))) (node (node (node (node (lf 1204359) (lf 89620399128600) (lf 115462680232016) (lf 1204359)) (node (lf 352291) (lf 927827290380156956) (lf 352291) (lf 352291)) (node (lf 5436465169) (lf 105012488208392) (lf 5436465169) (lf 5436465169)) (node (lf 16980598971) (lf 97865930522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 981886984287633466) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 927843783054671918) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 846774592856358962) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 102258474074128) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648939) (lf 13691682928) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3211577) (lf 8560172046994641551398) (lf 3211577) (lf 3211577))) (node (node (lf 12550627475) (lf 702645112269930520) (lf 12550627475) (lf 12550627475)) (node (lf 7047012421) (lf 1117015860944044096) (lf 7047012421) (lf 7047012421)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771)) (node (lf 3260781) (lf 129754720993336) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630683653) (lf 89620667564060) (lf 129757942218856) (lf 4630683653)) (node (lf 12282290311) (lf 1116991674104348700) (lf 12282290311) (lf 12282290311)) (node (lf 12470512451469747699730) (lf 882786897200971796) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68726792364093) (lf 882782498953134092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13758603405) (lf 113263389204558) (lf 13758603405) (lf 13758603405)) (node (lf 103366442524820) (lf 117661435084846) (lf 103366442524820) (lf 103366442524820)) (node (lf 1153045214564843680) (lf 891820491177246788) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440913) (lf 11140382756) (lf 3440913) (lf 3440913))) (node (node (lf 5838675991) (lf 119858847760400) (lf 5838675991) (lf 5838675991)) (node (lf 1423205656265465884) (lf 1135030263480287328) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925227) (lf 129749620613212) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 8560136020396645777450) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 98966247571480) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385788735498) (lf 123158993436768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 891787500795248648) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3506553) (lf 909830486607085628) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208302727) (lf 136347495284771) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 927853683893977116) (lf 12550758539) (lf 12550758539)) (node (lf 12617996332616565440534) (lf 111057050353700) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 115457138689183988937637950) (lf 8707908114877520871436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035389073414974177288) (lf 1135026963804553306) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 123152819290158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 945864779774967878) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 936856480001851428) (lf 3440927) (lf 3440927))) (node (node (lf 31337759301641) (lf 7516717072) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 1135019268498227254) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314408036) (lf 666607514057605128) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 1044928579018391594) (lf 3457359) (lf 3457359))) (node (node (lf 86441664369572614215221262) (lf 9297978751853001097240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912724082829) (lf 9298276019115222040654) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 1062924286098636808) (lf 16712130743) (lf 16712130743)) (node (lf 89620667195420) (lf 7674737355146901635140) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 83572078723204) (lf 136351522422851) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142112669538808283150) (lf 12080119854) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 104576584825608357357895706) (lf 91265841201190) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105473) (lf 93468420816916) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 981868287690473488) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 1008908583192756282) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906709733) (lf 1062972121162809418) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 15838576676) (lf 3195179) (lf 3195179))) (node (node (lf 828750302635278484) (lf 1008923970718318608) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13758931077) (lf 1117004870257147962) (lf 13758931077) (lf 13758931077)) (node (lf 7584210991) (lf 7231889363602151653384) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 8707908135768241799218) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 1135019266484961304) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 860280996443275272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140754200477928) (lf 846753699786424332) (lf 140754200477928) (lf 140754200477928)) (node (lf 10939269136) (lf 111063962566726) (lf 10939269136) (lf 10939269136)))))) (node (node (node (node (node (lf 286725) (lf 123156241842192) (lf 127556637229126) (lf 286725)) (node (lf 6509830169) (lf 1008889886931681304) (lf 6509830169) (lf 6509830169)) (node (lf 114912858267791) (lf 891817738707189768) (lf 114912858267791) (lf 114912858267791)) (node (lf 140754200363192) (lf 9395535884) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5033271307) (lf 100066497396790) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 136351522422830) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 1004411579963850794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 101165002326036) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182728842672787832836) (lf 85764994203664) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116994424628740248) (lf 113261777895488) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7449944167) (lf 122609505894480) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 129750157590564) (lf 3457327) (lf 3457327))) (node (node (lf 1946378259) (lf 136347495825424) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 117661435084864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 8707628889501600137224) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 8707709980683172020280) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 98966986522652) (lf 13959594064) (lf 1335443)) (node (lf 160531180961796) (lf 1116978477548290076) (lf 160531180961796) (lf 160531180961796)) (node (lf 6510223377) (lf 891817738975625228) (lf 6510223377) (lf 6510223377)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 13691543616) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 1116994970222805038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827031) (lf 846777891391242296) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443))) (node (node (lf 10268876933) (lf 119852807602192) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 113261778174030) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076870068535266164902) (lf 15570821224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506491) (lf 8560226090190170095654) (lf 3506491) (lf 3506491))) (node (node (lf 8043618171440365453450) (lf 837753097467314200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047094341) (lf 981897982155374670) (lf 7047094341) (lf 7047094341)) (node (lf 8255332403) (lf 846751504521461768) (lf 8255332403) (lf 8255332403)) (node (lf 3457393) (lf 882808887232200764) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 4295344163) (lf 1062977063193772136) (lf 10000375941)) (node (lf 1908903) (lf 9150404801462079504412) (lf 1908903) (lf 1908903)) (node (lf 16309248211) (lf 14966489108) (lf 16309248211) (lf 16309248211)) (node (lf 1153060609606910140) (lf 111060070252556) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5301739535) (lf 138552156643452) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508519) (lf 138552156323886) (lf 65424767508519) (lf 65424767508519)) (node (lf 942187) (lf 13154902084) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 11945787428) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 100059853537296) (lf 10268893331) (lf 10268893331)) (node (lf 12685058205) (lf 918836590779252790) (lf 12685058205) (lf 12685058205)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 882798993238163498) (lf 3342661) (lf 3342661))) (node (node (lf 846764701413228692) (lf 1008905282778824728) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410282221707) (lf 1135043459230433400) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 114358336749576) (lf 2023543) (lf 2023543)) (node (lf 3391869) (lf 8707800054874742849596) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355901063) (lf 12080930880) (lf 13355901063) (lf 13355901063)) (node (lf 1548459) (lf 1117004868243882012) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 778276) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 936830091722522644) (lf 2105535) (lf 2105535))) (node (node (lf 1812111379) (lf 138549404860528) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1135043453861691438) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 108858027245638) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 936857579513495588) (lf 3195173) (lf 3195173))) (node (node (lf 10330428900450345598996) (lf 119860458373136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 1116992771199991862) (lf 565315) (lf 565315)) (node (lf 139104127639757) (lf 666607517815701512) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277139) (lf 8560136024794692288562) (lf 3277139) (lf 3277139))) (node (node (lf 1826977) (lf 112160387104792) (lf 1826977) (lf 1826977)) (node (lf 114912724033677) (lf 1008926170815397978) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577650871) (lf 666609713080860684) (lf 16577650871) (lf 16577650871)) (node (lf 10939662403) (lf 111063828348996) (lf 10939662403) (lf 10939662403))))) (node (node (node (node (lf 286739) (lf 89620398587928) (lf 1044943972986585158) (lf 286739)) (node (lf 10805813401) (lf 1134990677303492632) (lf 10805813401) (lf 10805813401)) (node (lf 8191291231262545068174) (lf 12818907144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389615675) (lf 76973598867468) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 1008906383028650038) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 927841584031383598) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 68725987057693) (lf 12819185706) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 103364025614356) (lf 8657969217) (lf 8657969217))) (node (node (lf 1243008891726479364) (lf 112160655245328) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67624059232299) (lf 12080513088) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986798663) (lf 114362028032080) (lf 7986798663) (lf 7986798663)) (node (lf 3195187) (lf 101166210285606) (lf 3195187) (lf 3195187))) (node (node (lf 3959644179) (lf 810733705034432536) (lf 3959644179) (lf 3959644179)) (node (lf 127008023044231) (lf 136353133035584) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722695761) (lf 7674647250169005228040) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195235) (lf 108863999754296) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409359877) (lf 89620667170844) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 1315106069256880132) (lf 98966516006940) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123159329751244) (lf 12818939916) (lf 123159329751244) (lf 123159329751244)) (node (lf 68727732084829) (lf 7674692288364302270476) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1206980094170578948) (lf 119857706909760) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716973740181) (lf 117653516058670) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 1004410481660166204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3211529) (lf 9933062164) (lf 3211529) (lf 3211529))) (node (node (lf 12147990677) (lf 138546786975760) (lf 12147990677) (lf 12147990677)) (node (lf 9224227823600260169882) (lf 1135024765922148438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8121032807) (lf 15838576735) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 6936777505910978658346) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 981868287690653720) (lf 33537050976269) (lf 33537050976269)) (node (lf 1477237857751433224) (lf 1008923977966157910) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16846315731) (lf 882780299929878536) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 108864268189756) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1105927) (lf 113260637044782) (lf 1105927) (lf 1105927)) (node (lf 1908873) (lf 9150422815860589019164) (lf 1908873) (lf 1908873)) (node (lf 8929206034056095482002) (lf 122607492284452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754468831420) (lf 936825696092291084) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 5301723143) (lf 1135020366734786638) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258007) (lf 113257214492718) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 122608700588100) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 101161244229668) (lf 3424537) (lf 3424537))) (node (node (lf 12282159251) (lf 1116992771199516688) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 963870381587300406) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 7231754255613330292744) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 8560199070791429079082) (lf 3244363) (lf 3244363))) (node (node (lf 270363) (lf 6863008534118911098904) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 9298122896727891165262) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896951) (lf 936823497069035528) (lf 7986896951) (lf 7986896951)) (node (lf 3383707) (lf 127555966140476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271623) (lf 113261778591822) (lf 13745036271623) (lf 13745036271623)) (node (lf 1548429) (lf 8265105201110486532124) (lf 1548429) (lf 1548429)) (node (lf 1108007568553853078) (lf 127556167467044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 7231871355800711905300) (lf 2056383) (lf 2056383))) (node (node (lf 3422773267) (lf 98966247243792) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 963870387895713846) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 13959299108) (lf 3326245) (lf 3326245))) (node (node (lf 84122774184073) (lf 138552156323856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 981886979388473402) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 891787497707962376) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 7748569357542543196210) (lf 3391835) (lf 3391835))) (node (node (lf 1826971) (lf 83570400428056) (lf 1826971) (lf 1826971)) (node (lf 936861435992506508) (lf 9298276025712291807322) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528306077753) (lf 7453151215494289850380) (lf 66528306077753) (lf 66528306077753)) (node (lf 83567380201488) (lf 129755526299716) (lf 83567380201488) (lf 83567380201488))))) (node (node (node (node (lf 1204357) (lf 83567380529176) (lf 129755928952906) (lf 1204357)) (node (lf 1335331) (lf 837755296490569756) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 74773166784520) (lf 1712209) (lf 1712209)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 112162669617210) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 1135007169977434158) (lf 102816485367955) (lf 102816485367955)) (node (lf 1567320846287716380) (lf 1044940128319766570) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 17249018081) (lf 7453367392674450538516) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876947) (lf 1134992876326060048) (lf 10268876947) (lf 10268876947)) (node (lf 67623924883483) (lf 117661435854934) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577798375) (lf 14966997074) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 103365233573926) (lf 3424567) (lf 3424567))) (node (node (lf 10537361547) (lf 918820096091324440) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 1117010363385823296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242064) (lf 7305739390291907379208) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342691) (lf 115461069619256) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2483134469) (lf 927831143905607708) (lf 15570108508) (lf 2483134469)) (node (lf 56628540137479) (lf 981883685282988060) (lf 56628540137479) (lf 56628540137479)) (node (lf 15034097868) (lf 1044940126306500620) (lf 15034097868) (lf 15034097868)) (node (lf 68727329366109) (lf 7305793435686459179020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246853) (lf 136350381572160) (lf 10537246853) (lf 10537246853)) (node (lf 103366442524850) (lf 136347495432238) (lf 103366442524850) (lf 103366442524850)) (node (lf 140752589668560) (lf 12819333180) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293453) (lf 801731996492808228) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 13691682832) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 1135026964945403994) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016103) (lf 1826932) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 7453331375972059414570) (lf 3473729) (lf 3473729))) (node (node (lf 85835946946058649289785356) (lf 1134990677302951960) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 119860458553434) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 108860778528776) (lf 68727597867123) (lf 68727597867123)) (node (lf 3252619) (lf 7674755365147364638780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 7516569635) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 85769423683612) (lf 58827831894059) (lf 58827831894059)) (node (lf 14094467220) (lf 107758515421220) (lf 14094467220) (lf 14094467220)) (node (lf 1007727) (lf 9396191244) (lf 1007727) (lf 1007727))) (node (node (lf 18143082815497) (lf 119857707090010) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 1008926169741606958) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 122608700784708) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 103360267517988) (lf 3490077) (lf 3490077))) (node (node (lf 14429905047) (lf 1135009369000722448) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1116992771199598646) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 8559919828922833928200) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 11409260586) (lf 3359055) (lf 3359055))) (node (node (lf 221199) (lf 8043600154838469885976) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1008919573745631310) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 129751499767816) (lf 16712130803) (lf 16712130803)) (node (lf 3506559) (lf 1062952873400959036) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9739988966106397196292) (lf 123157383241824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 9298275991627431346204) (lf 25841409253391) (lf 25841409253391)) (node (lf 67626206978123) (lf 846767995786592294) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958111) (lf 747678908178284564) (lf 1958111) (lf 1958111))) (node (node (lf 12013707411) (lf 112160386777104) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1135007173736103990) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 14966931530) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 114356994572324) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 113257214492688) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 1135009369000771642) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 1062924286098178056) (lf 7584211051) (lf 7584211051)) (node (lf 3277149) (lf 129754318340146) (lf 3277149) (lf 3277149))) (node (node (lf 1826959) (lf 1008918476918358040) (lf 1826959) (lf 1826959)) (node (lf 1062963875027648652) (lf 1564767) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13872528070710259417144) (lf 8559955859918876213260) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 12080930832) (lf 8707908145663846449220) (lf 12080930832) (lf 12080930832))))) (node (node (node (node (lf 1335431) (lf 1116982327987077144) (lf 945870278742392912) (lf 1335431)) (node (lf 417827) (lf 963856087935991836) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 76972189581324) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315739) (lf 6936804511016068513804) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 1008908582051905594) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 963872580610506798) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 891794096254402580) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657349) (lf 4295344144) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 136353133527160) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 7674737338654227218470) (lf 3277113) (lf 3277113))) (node (node (lf 14698111123) (lf 9150287705672744402968) (lf 14698111123) (lf 14698111123)) (node (lf 4765294601) (lf 1135030259721961536) (lf 4765294601) (lf 4765294601)) (node (lf 7986913395) (lf 7305757404690416893960) (lf 7986913395) (lf 7986913395)) (node (lf 3342701) (lf 12348981304) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630814725) (lf 1134996726765027356) (lf 15570206824) (lf 4630814725)) (node (lf 15503646887) (lf 1135006072613863452) (lf 15503646887) (lf 15503646887)) (node (lf 12470512453668770955282) (lf 909808494965243924) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 114852675792889672658419804) (lf 8560172032700990390284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 918820095354028164) (lf 117661435715670) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 119860458373166) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 846770192460890148) (lf 3457297) (lf 3457297))) (node (node (lf 3691175955) (lf 123157382692880) (lf 3691175955) (lf 3691175955)) (node (lf 12685107381) (lf 136351522422896) (lf 12685107381) (lf 12685107381)) (node (lf 7449976939) (lf 14966227036) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 7305793452179133595690) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 112162266873880) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416455883) (lf 1117015866581385312) (lf 120410416455883) (lf 120410416455883)) (node (lf 1675407239156768882) (lf 111059801817096) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3539321) (lf 7748569363040101335100) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355786375) (lf 136350381572142) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 963882480913006620) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 114355585286180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 1044912087149379596) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512728588) (lf 123156241973344) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 1117015860944044078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 13289119814) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 13153894436) (lf 3473695) (lf 3473695))) (node (node (lf 18143619751945) (lf 136347495432208) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705601592) (lf 9150512902146787754038) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639371844329750628) (lf 6936642379230459625480) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 8707908131370195288106) (lf 3490127) (lf 3490127))) (node (node (lf 1319067) (lf 837753097870065688) (lf 1319067) (lf 1319067)) (node (lf 130305886871749) (lf 8265123247394833252438) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880279) (lf 74774576070664) (lf 16577880279) (lf 16577880279)) (node (lf 10939293742) (lf 108864805060676) (lf 10939293742) (lf 10939293742)))) (node (node (node (lf 1138699) (lf 138550545711139) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 13691682862) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1126021967331868874) (lf 846770194809847850) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067577) (lf 7231925398996240449556) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 1008889885857349648) (lf 14161436819) (lf 14161436819)) (node (lf 12416622745) (lf 102266661896250) (lf 12416622745) (lf 12416622745)) (node (lf 15638241477) (lf 13959422032) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 950308) (lf 3244331) (lf 3244331))) (node (node (lf 828746454143238280) (lf 117655261069328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369543813) (lf 1135019268766662714) (lf 15369543813) (lf 15369543813)) (node (lf 7449960495) (lf 7305676339897124077576) (lf 7449960495) (lf 7449960495)) (node (lf 3375457) (lf 7231970454783723536440) (lf 3375457) (lf 3375457))) (node (node (lf 4362346525) (lf 9150512885654113337368) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929432590) (lf 860285394489851912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153058410315186360) (lf 882782497342259212) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 13691543568) (lf 114362497499206) (lf 13691543568) (lf 13691543568)))))))
set_option maxRecDepth 524288 in
private def p29269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435e3c086d58f921b5286ac14d0301434e2cc90890ead434630c861709c943360eb80dea173186c32550b381260f52858c61f088e120a857c34b0c9942b624d820d0f3612c4435c7390f0f1e243c3479b841a0d9237dc61503260c62357c4a309751aa60258380839b16cc07f82a68397072c0ef81cc8d43132c43585628c0f03a4087422d89de08b2264c6e70f861aba012c4e7004a3e6c27f8ecd1f1a00fc82986ed0d521d140128f9b09fe3e341b38ecd007e42c2231c041017d00960128d991d9a13242318f9309ce181c2808f9d20a61ba4350879b211e181c2808f9d215a3e7a303c02508ca3662301c6070cc2180a264c0311d99118e23180251b323e7c27384d3099e13247c685011d9a3e7437d83d3216642bc7ca50b3804a0eb46cc50af88020e947c746fb87b23e647ca86370b1e1bc682986a58ac21a7686286e8899300941d58d9888c700946cc846308cb0eac7c64463804a36640498e23005a02747998f9f09ce14047668f9d0a8a414c37486a10f3642ba115c02d01b202aa012cf9f09aa134c26884cd195208ac00d802100fe1a9426284c7099216842d18f971ec63b340128f93013a024c7998e23006e42e4372869d0de21bec12d824506123c3c15582bf0476015c7c7839708ca118c1714025845642cc7c68501004a3e72859c3770a5242cc28150b784e6388a352c6a51f3a42ce115850121663e32352c6a51d9942ae31c85628d4b155c11585290a060094352486b8f321f043c640258a860092352cf930d4a091478746a58456024c7118037013a3ccc2a285290aae140c10c807f0042006c27384d509a61344266850d20a61b9434e86f10df61e3412d84cb0612002c1b4836d04763e3c7cb82bf072a0aac1e18451057221aa115cf9f09ce1354269822b1d9a42dc7c68501008a3e7401490cd1d0e00ec86882451e1e1a9485550d18b42168c7cb80ff1ec5433e31b85c2a19b3e7c1158ecd09aa134c85b8f8d008a00a407b8f630b46139c2808f9d0d4a08a610c8228a197086401b822e8d4b1bac35287b1215a170a864c5430abd42de766803f216d431e82c87450d521bb485fc03f20a541661b383788e2715142af422b84563b3401b8e2320b23e74389826f1f0541662808ecd007e3e32389d0591e6608ac02f8f8f0a160174787804f003a3b342a2800304363e7c27384d509a208a4372869d0de21bec386823b04b61c4c15f830905563d8a82cc22b00ba3c3c10d84e71d9a00fc7c685011f3a42fc114422ba0b208ac76650c58f6e1e6a115c05d1e1e086c273822aa157086c8555059803a013c02f8f8f073a3e342808f9d0dca1a743c686fb0de20174787821b0a160da40098f9f09ce135426984d1099e32a411d82bf218a3ccc2a284cb0b463d8c15582a70612096c042808b1c463e4c1f080bf07aa41641a386270659431602f8f8f217e3e7428090c3873a3e3285fc4cf09aa017c7c7850b00ba3c3c372869d0de2013c10d826504760afc37586a50f623e7c29484e70aae140c85f90c104ce3e0a860c6390b8542fe00e8f9f09aa13442d085a31f2e3d8c18e82a708a20af285ec6ed20a542ee35287b10b8542e62739052a16f0864273822f06ce139c37686a90e8a0de2855c4e7215542d62f3815705c142ce85a84e721661d1435486ed20a63b3285acca9195600e401e80331c463a1c6cc90a5811e4292859c3672163139c1bc474d8e9a1f0439f50af8ac642b631b8f98a15708ac76650a9874e0ea47cd9097849e3662012c5011f3a13fc7cd84e7099a01fc1b590971f2a163c012855f20f20ee2012c02500360fe41fd83951f1d425e766807f212e3a1c2808f9d0a860dac7cf84e708a23e647cb863708ea423c83c83baa12f14047ce8f9f00fe086401d90971c460f9c84f86e50d3a1d342a1836b07720fe421850978a023e742a1807f212d429e3a687c10dc9429600d8015011a428e03e90a182e605bc0fc509f89f208ba84ec5e702ae11b284dc10f21331bac363c7a10d8d425e27a803704320dac11786e50dd21a74350874d0d661e6c1dd80af0ac612347cc5095815e424e3a687c10d61424602483808acb17dc36987890f7912f625184bc8ac3159425f8560a11f150c2b1504b86de0f941c046f98c4a0ca207ac007000a1be2079c0f501e607e2327c1bd037e02cc0fc80f320951936326865f0c9d412e11080bf005206f4825508da0c20602825c1bf20951be62d1828a882312a420846ad8d5a1be2845c65d0b321f34844c7cf0f45421e3e0874c8e27001c0028712a10b1f0437d50838c6e158a840c54521011d9e3528766a0e713fc83947138616168c146470f8d4a1c4a379c6f30f861c3a840c7990ac541fe1dc907d8ea61c0283dc56320f31d343e08798a0ef1a042cc50758f861bca839c36f07ce0e023a9c6a90ea541c66ff84ff1c1541be3e086f0a0db1bc43e0871a8e231c44835c7b70dfd41a63c290678f521afa832c15102aa00a2831c153029e00a2830c149028e00a282fc0c501c11f1639087cf0f890d8e1a88362a0bb0abc07b82a6a0b707840f481c8a0b3065c0cd83d4a0af078c0f581c8a0ab0e741d58db6a0a7086411550518442136414e8240a09f199c32f825d06594136030904b80ca07e26f3d04b209a00b40188de6a09b412c6ae80371a8d412e017803500763522824c20d06c1) (ReplayFast.packedGroup 6 0x44f6258913b8f0e1eaa89cd04901c144de3ab86baa26b1d9c3a151338c1a11ea898c10f225f0034057512d83e20602895c6430f621e02894d0e5223f41a407047038e061b8a883c0292203045c0be50e7827a059a867c7930efd42b6355877ea13f016402d81f8a1071a9c370507f83ba1e5a82fc0df0b2e412636187ac9dc7083c88f47d9818e0382394c7290f151f5e07f85b305511f5632084f10c851afe1ac86be8c9f011c32747d3843a441a14fc35b053d1ab610d86ac8f9f13c486747c989e2420a3e3c35121591f0e045907e8f830d5c88047bb86a2439a1bcc36706f11ede2a38ee28f5300ec84f478989f2414a116c2190459181e01e86068efb1a4c32442278432089a1b2c35106c90a061ab828084b7087412d4259843a09621dec36b07791dc6104905e8963126c25842d586aa0b5211dc21b047508e610d823885070d5c141427d86ae09f21dcc36b077109fe1ab827e851f087c147428d843e0a3239ec35120910d861a8836086bf0d441af435d86a20d7221ec36d08790e1e1b4838688770db421d447d893a11f21fec4a107f91b7639e86dc8e771cf439d47298e7a1ca2385c73d0e151b0e39e86c283bb1e240ee46d78f121b5a3afc7890ebd1cbe3c487708d831e2436046d38f121b4a008c72f00211bbe39786ee8d731cbc35c47158e5e1c52353c77d0d4d1de63be87788d6f1df435b47a78f521e9a3aec7a90eb91d2e3d4874a8e0f1ea4383476d8f761db23d8c7c90f8d1dbe3e4876e8e471f2439147938f9e1e4a355c7cf0d551dae3e7876a8eaf1f3c3ab47218f9e1c823d0c7a10f611dde3d087768e5b1e84396471f8f421c7a3bac7b70ee91d3e3db874e8e571edc39546b38f6e1aca38ec7c30e391e363e0878c8d371f0434d47638f821d8a32ec7d50cb91f463ec865c8f9b1f4432e47978fae19723cac7d30cb91e4e3e6865c89971e4c26547918f22132a3c7c78f09951e363c684ca8dc71e5c26546e18f2a132a0eec6e103b91b7e36f81dc8dbb1b8c0ee46db8dba0772355c6db03b9004635580108d4f1a9c00846a38d46004234fc69f00211a6e34d8010845f0864278822e86330d4c18c431b86a60c6a23dc49d08f5117e24f845e88bb127c22e4461893e11821ffc4a107fd0ede1b583b687770dac1dd43b586d60ed221fc36d087d12b624d84ac895f08342574da386b2368a884c4a3221143c625390f0a21b088c88650e5841643923cdc6910f3543ae2a390eaa1bb16cc86e50b386e642ca893c4f52195449610886ae8df70d4c37d46a986de1aa2848c36f212142c625290b08df30d6437c4415895210521c0c36f070111fe252847e87af0dcc1eb43d186e60f421e7c373079d4176112905c881f12a4207440d89521032209c4a908250b7e1ad82de85c70d6c17142e586b60b92197c359065d0ca61ac8328864f0d64193424184420902151c22505450a9e11282a6889f0dd4227439786e20e5a238c4a708e111be253846e88db129c23642dd86b60b72170c35b05c10aae11282aa854b089415242a9844a0aa2132c22304c90e561b8839487230dc41c8439386e20e4a1e9c37307a50f561b983d488d3129c234446b894e11aa243c4a5090d120e2528482890312942404485894a121225cc4a3097112de25184b687330dc41cc509d894e42720e6c225039942d61ad90b4a0e70124839512382ce44863c186cf8f761b3a88fc12302f51c5e3dd8716a237446c2e0511d8332070a88dc7450f650e66034852507314466112861d0c2e0aaa257c49b0d2212ba827c1a1209d445e0ff8333222b062c0dc511384021e2c0dc86d98e7a1b626d1c61d065112ce24d84b29acf0d6c0a582dc9abf1e0c3dcc7bb0f7135366a68d479abe06cc0da8d469abf359c0d78d549a9b357c6a681b11b45444633086690c89443e0cb80b3038544361b9855309c912ee25182130d2a12ea195c3590655442e0ef81e902f1442610984baa20f151404284cb04b21e5c381c72f0e05148e882820f03d2071a28fc5230a3e19ea145c21f05154416107817896fb2e3c533833316f9440e2a2821d0d4142262cc8705a1121c12880c0c505051ab628885a5059a132c11d86ad0f2d0cb61ac832ca1ff0d6430e832ca1fb06640e450fb843a021412d50f9a1f23fb41d28fdea1f30eac1cf9006a1ef388c0b08df295eb43dc87c8ae905de2bd287cc2e905da2c4287bc9cb13720bac4de50f58cd2197c30250f38d021902878c14d08d941fe1b5854720fe43aa877c03906f143b60ef81e902f543ae10e808b04b50de627983788e8b1df43a246ff83be07a40c046c98efa1b22365c72f0d951afe215820b0d1a126c2be8357018a0c243bf87850f9e1ea436d87050f9a1afc3d390e90506037c07085970b32094c2868051010a00b42a284e904b61c0437f877d0f6e1a9c3c886f50022132c11d813f0b9e077432e81850c120cb2874c57d06ae031414050e78d0a0d82872c49b0d1a10ac258464f817a02cc32780610051438e27890e18062414a86fc085045542ae27890aa9ff713d42a2821d010a432c12c8ee5a10a1b922fdc3710952129c1cc45f98bf217ec33d4ee381160962386c7c10e19060e0c184f909ea3fea0c1cee309e23b920bfc17f03c2060a86ec0ff089d0b4e1aa82d28f370d443cd429f8052418c14f82e0a1b71cc486cc7cf0e09)) (q (ReplayFast.packedGroup 6 0x1b8a917c285057548b6831802905260b825f6c42517d948ae176813b0b960b52914c1b3036a37ca913c15708e1489624489a0a44711042345221891a0eea90fc359033207e25ecc199065925e64bc841d08522f624bcc987083625e28d8c07523614576069915ca43b14ec128521b863648663918732a2a708348a9447d8c2a11f25dfc41723be486c90c8bbf08562f0a90dc96d24330d2c8ed5217841243a434790d90e620d92594c793165143360fe86c10dae433290ad06901bd1c660a285d503ba1c641695213822e049c0144b35966a037a8cfc20b233e0382908c44108d942b624d813d215a12ca903d207033e0a8a907c0510475483603a816aa40f073490382a4a417183432151e9a3d206e2904cbbf091e299a903c5b109054816021807ca407053c16e43fd87fa1d763ae8784a40302f41a190fca3ff03dc15151fd82ae11ba895c683225547de8fb844123f719a4241437386ea0dcc24051f98332071a8fbc441090211b41e39064a3eb0f1c0d18484a20f441c0c0817f024e4182883c07900f6418488351f3803a04ca8b4d1690eb547c60a285d520fd47be03680e0a3db44dc07051eb83d6104236cc6d9037547a636b8726a3cf01442869082a38f0ffc1fe850b238e0eea8f2c25b00a22d0e3538700967f084425c4b3b8086427c0144b1f8d9e1cd41b249438a420e5a43dc94310f62cfa51ec3bf097212dc0ef865f090921ee214887a9397052c0be487d83360722387c25d0e1d21ee43d89cb163d21ee5a18a3d10f62cec108887d0971478e1b181bb23c31b5c39c4b11818e037a51ecb1f147a2d0c4e5c57313952a1e34a84b69397272c3264a3d962228f459f8685067221f44e591e123022a1a8f0cfc30c6e3f228efc69522e91c3e14d80288d4704e409b828b0e1e1a8a8dbc18b236d47760ca8197005146de19b91b6a36304ec0b5487d90fa2c7a59ad0670dbd2ca63d1859690fb250c8d88b3f10fa2cd44e580bd23b62d0c5948b10a3b715cc32651d9841e048c0be51d3832a046c0e3487d90fa2cec59f8943166a2a1c588868d041606a48e984b2a3af094c13a51d58cc219a432551d38afa1dfc3c290d920ce1e9c87491bd0ee2165c2cc80850a8a00b427480af0ac6474635c879e9603099413a487d967621ee59f868d1286082c4e5887d10f62a1c58884b30f161afc39d8b01066a454a8e7c5df0cf547362c183fca39716b433d51c98b060a028e3c7530dc1471602f807c8aa3154413251c38c4a0cb2594c68f166a08444a189cb16520d8c87e83351601470634d86e520a546fe34a86aea0bf03142be905ea2ef0ce48bb4b35966a2c7a2c0c3370b0146f606280de966b2cd451e51bb891e1a0c2584b3592862cd45888b3f03fa272c3478b2922ae0ccc19c8b01168615cc8d5c61d0d2a192a59ac94316762c440fe89cb10fa21ec59f9193168646ac1998b351601464e19c9192966b2a1c06286bf21ca06d424580df166a1aec0d290d9237343fc12990e8a357250c59f8b3b0d2207f48d551b78c1e0c6a8dac68523670d8c321811f8f621cca089c11f022600a24e5c9cb163d46b63ca91698eda11824e5d169139608448d68417097146b68b48b3f13960cc48d6869522ea2c444a1868f04122ca48ab51ad928646b48d8c209162146be03a80e0a35b272c8b48211167e2d0c34083311622455c25c8b298e6e1e9c39c875f0d822ca28b4cb3f167645a48d651678336459a8a7c20d229d450e8a18596a35b2cfc59d868d0662250c1058b11235746948ab51a7888243c28cac20b00ea12cc890816a817302e409681c493972cfc4a19195234e2cec34a89cb227f105c25b49cb963e469c59d91950d2a28f4588868f0662456439c86c10ebe1cdc3d3913f097a084c4e58a87235301d43b8513f83fa2ca6594913ea34f2cfc8b48a3d0d1a08041988b1122b2469639c8787096545fe347917ea3471b3c35e51a180ea038c8cfd0690965467686c86baa3370d848a0816aa333418c171519781a20ffa8cacb43147a2c441a68943150e2cfc18484290662464c59d857d018a456439890d905060a0439b87a70e721d7c36081ff0d0a0d4443e887b22fe461c2cc87710ab2156c87d850d00a22c7c37e908520d62ca483a86e50f2208ec114860b0b9e317c3c9519383fe123c8c65191870a463e2ea814508c11606307818b06a6123c341820109361dfc3c087210daa1ec418d8319037206ec32186410faa02142a285a301d2157c3cc90850e1a1e3412c828b0ba616043c9518d8856453a8c5c14b05c145362bd914c965310b4594857b2313031c1ff83a50b31461e0629182a30b011c05f518386c6455406f51818afa45fe8ac91450b2d1b6636c87ca88fb064c23e517d83c607c40bd517b82960b8a8bcc3bf090144ae89584b0a19b43340dd51778d0a0d8a8bac211097945ce28c840ca2e315ec1fe516f8a4a0e5a8b6c18d091a45ae306847ca2d310ac4a15167877e12128b2c4f522c7449c8b0c69d0ac5457e1078123038945761e1809ea2b71eac2cc4653877e166e0d28627090916562cd86530b2945660ff91578d1e0d8a8aac6c10e71454e3488362a2a31e1c384514f8d220d8c43584b0a29b031c1fe514ba0ce03828a4c7a70b31451e2bd838507fd451639d87aca28744ec25951418da61ce289fc41701c2031c594842d163d) (ReplayFast.packedGroup 6 0x42f627a9052a1371adc85e5089810e150c95146c78a320e5235ac6c70d6941ee84d91269dcb426c8294d418aa60f52693c0d90161343e04380aa9a13150c2afc58f0abd124631b84909a07021c67dc543077133b61d2900899d714349074ce99dca43ea672c5e7244d336e26784cd08020e541e9c01b07a53366043854320f60ee2395d05306761cac3744cd1806e00c46a74cbd84ba06841934cb3a0a608ec64bd0750dcd321634884b098f313ec85f4c6fa2ee1aac3984c5b83fe478a62ac0f10b5210fa61bc00d05191efe39d87be984f1e843ce4c1d8d160d925a3ca4316960ccc5a34c1b868e0af260cc4d909a214ea60ac041254d302e27e853a934b0bac17789a49813005c00e807c9807005c01080be980315143e44bfb810e11d41dd4bf98dde08a21fdc2290d3a157a02ecbfb07f613bc02e8c0318322fe41f383e11812414c37490c518020e846768d03211e18dc6874c01983201745fc83eb1801302660c805d17f20f841f383eb18062fec1fd84ef18f24abc6758cdb19b2163c2a18c078abe2ff692e879e97f30fec63c824517f22ff41d083a518152ff61fd8c79048a2fe49578c07075a336a5fccbfd1832300c5fd83fb09de017463c92af07b2414c5fc86e50dda1ba46138cd919ca421c35b90c518392fe663c824517fa300c5fd83fb09de414c60d8bf90dd2431437686b70dca421c02e8c1907b2300c5fd83fb09de30546048c1da11e150c9104c1b874a0fea5fecbfd18030fec63c92af19d609141d28c1a97fb306402e83e518f209141358bfd18062fec1fd84ef255e09c482986ed0d6e4acc8e0927f183a036460a81b51801307668181b519652ff61fd8c79255e32141d28bfc983331e460c92c507f631e49578cbc9833349c1fd4c0398f209145fd8031006e00fc1fd8c79255e2fe46018c0687f731e412292c100ba306460e83fb1a820fac62d43fba582306462d92c118de307461b8c79255e33a460c8bfb006201741f383e11a1233ec1fd8cd1192e022c62a83b899a309a460e4c5597f649743aa4c3797f64b0402e8c5509ea0fac6a04c1da582306460e8d4121124b0460e8d411832017461b826b192e151c67d83df18b7316c6685089a58231e49578ce900ba31541f283a31a1130de9608c1d1a8230dc5fd8c190062414c9608c79255e33a402e86e5210e316c66883e507be342467d83fb1a73021c1dc4c1da58230dc5fd8c19006213d46378c1d19f6021c84486e50dda1ba484386b7218a0eec0578563091a34e2844cbfb09ea438260ed2c118de2fec61b84f5183200c460e8c9720a6021437286ed0dd2421435b90c504b202ac115855f0ac615f434090890f8131be2a28543192e307467d4c0380ba31e49578c03074a0e841f38c0a97f74b046378c79255e2fea969c0af23a2423a601cc03197b0e9465e52d18e021adc93f4d279a4e31e262dd2c118b631e2967c63d2555017663c824700b94b3626e8264a597151c38190ea98ab4b2c27784ed18a94b2e66884fb18dd337e26b857480bb31e402e8cdea59303dc15552c7a4b61c143e04c5b873e4abc1d58ce897f7316c12283a517f5349e957839d0756349a66fccdf19a2091460c92af073e33a28e0c0850155337e66f91c1258b091460151c1a55e0e74693c245180d337e95783a5075632f260ec35917ff154c04e826480bb31e495791c109ce13fc280835b099a090402e8359099e006c13284d1003a0aac5ff8d27074a337a5ffcc1d1836301c60c8bfb17fa2ffc2a283690a1608642d1878d0dca08a2960c24718f147068e092c118f14b0e2a383b8a583091460751c1a38231e295ec9fb256b4af45ad51c180da4abc1ac835b0d5242441c08013002a005c015824109ae136428d826505564ad46938cdf18ca310c6478ca306d2014c10c84ef010a03a48e052bf89ae0f4a95ec2e905da2e3a95dc6a902f54a1e31d9286a57300c411652b7894203440ee48f191e20bac47a52b5986e4ace61383a517f14ac635386eca55f0d6c956c52500d20902955c4f520a61a748475221810e488405752a989fe1aa2953c07d254b006c05f52a38dca1bb437490870d6e43141dc80ab0846157a8f0d1e103714a86043929f8dda1adc057529d80be0e5a94dc08b0a8e0eea94cc087015d4a5e37592958f4216f2949ca8b05da26a2948c35906b64a3e07f85b305554a362a68574a51701141c0528984de0af2943d0bb0dd54a161139283a4f202aa940c3eb07012d565d082ed16a92c0e1998b02a4ff0214057527d861649ee2a290faa4f31acc3744a2d945e28b419a8a3ea4ef06c4087527589f6431e01f90c6a4e71bb43a29058a4e314641cb526f938e27164e28489139949b62e0926b8f421baa934c6c724cf1bac82952658b461702931c4f90b4649862e0925f8f6a49763779052a4b715f42cb525986a6183c3c952578d1e460e1049182a39716c48e552558c1e190a929c213029a1abc330846ea4a315f42148598a49f078c208448783d2121a8e6c0d123990ff610580c707fa12ca264c4c920a549360d286270905492e3498600a4931a5c30052478d2e44928aad15506c949160c592438c1e0c62920c34521fd48fe34a8573068a192a91ec5e505c948ee3418489096148e634b86aea46f1a4491a4b118416108458852358416109c2595233827a172422f52318dde))) (q (q (ReplayFast.packedGroup 6 0xe746d952cb8b9604ec83f52c78d124ade10384b2a3fb00548fe52b39ae63b7c1cf8ee8a5030e7c773402f805e35b2939c2011abd448e89184b2a4bb0e14230524581ee0a9a39ec0f3026512be257886b0e7948fe09482bc9abf357c25940b18b9617da056c0b1000602b2363c05f0d8d1e563ca85f6a42b1ee43d24f7d86163df28fec01b00f9478e02f8394a37b168c074828ca37703a45e9464f8442193a03bc03100ed326e2148c9a87f713d41fd507b806e41ea8d0c36b25951c6624f8718a15b081c85644e18406468214fc4e1053d46c604292ee8abf13c42af4d27805a349a1fec42107f946b62be92c6a32b080c8d851818d1e46028c3c209230d463621391949a8b14546a24c95841632525fac48b17e9462601c90589a1313a4684517786ae4ada8a3c209237943be20d9146a1cf082c8c64d3f82a634fa86ac14b23c5334601f8cd0a17f0cdc92250038c3a48fa7f5c1ff22ed21f6108887c9fc708048dd4fdd84264352779c36721dd1ede10e87b68f5308643d4473d8d221cf251ec42d14793b96042854504b1372e1e180d3081d36c62f391fc9b5713fc94542d38b960b4a6d4c4b10eba0ffa5e8c19b090525ce4b98427083a2f424b9c981083225ca5ebc0670725260e4c183a907463f7a4c1cdb7073636b24bbc1e903c207124bac97712ea10742148bd692eb25dc4ba841b130535162a484fd09c925de2138425083225da5dec06303f125a64b48427084a25aa4b4c96908522ef269fc23d05c513266d484c91a8a0e9469f44c99b5213246d583a11b6136a66d48d451b9634fa6d4c4c91b51372e6a283ad1fb936ee77983a31dd534fe69f8fea9a8b0ea46a24db581d22ee211cc50d047135161d5839f200534fe1d683a31fc513262648dcb073a36d2264c3a7073636ea03bc4c900ed341e8e582a899fb08140b34ccf83fe082410288ea99771dd43b24caf866628e264dc57b018e1ce439b86c10ebe1e9c8c480e0993316142724c95818a10ac90a90e48f8f1a443e34c8d818e108c2bd83fe9917198c3358644990f1a4c2fe4c6d8af64b625fac18d17bd2fa610081b897bf08040dd40cf818e033c35880aa94130bac1748a0897a7168c1454433886634025dcc03b1dc9236663681b318a51bc623a90bf17f50e66285850d073118d62808049250117ee6a28d3f0c7a32ea2ddccfd08ea347a007c00f18d1157e31b85ba8a6716842e0400f8a66003c69843d1804204ca1e7c545006e13bc1e8400f801e128c25484350a8a00dc69584ef079e0f465fe855e879f00dc2778d0717fa3004688400f801e14cc9728d2b09de086425284a90c6a4b9c1e883cf191a006c29e84d706da17ec643850b25ea1b943c685a1193518d69728037193234ac64a863509de23641ec8c8b0b1e1bc425184a5091a123c5f348d9806e13bc641927325e918d601b84ef094a12a497a86ed0dd21adc86280af00fe0f5c29e92e5094612a42af8435191514ce00792b307b634ac0a085328c5f13bc92e4533894a003c254854d07ae01fc95983df006e34ac2778ccf213600dc05781b504e232ba297c0f7026514269769058835b1434028823882830e9c680400f988e349497b8cf7001e114469586650ce617f42518499094a12a45fa8d371a2e11d45f48bb917a623640a08543083234c41f28d00801f349497b8cf708a234ac25384a50a0e34dc27585ed1a2e11d42d08509001e06b42998bad0a5e12ca299c4a5095210645d3452f894a06b417387830f161b3c39d852f21ce27d2297c4a5035a0b9c0918a61036a0d845c441ad835a081c530812313e9003e695852f001e14cc2a192af1a62338c1f283a11a01142625184a7094a12a45ef8bd1070a338c95785328a0f34dc2f78caa801f11d41b58bfb0ea21d4c3b386e1001e10fa0a0c4750b4213ac1b58bfb0ea21d4c3d087670dc216ec21d843f0a0e1424285862f0c6a05048d652f7999634ac276803920b21d1c377822d18d10e6625384a918f60e6467152c1894e129496052f589de432a979c47518a94bc618590eaa5df06d405752ed8e8e1ae40574bed808201f23cac7b90f292fae5f68beaa5d71a7c3a78d029abf357c2fb474d8e9a0de284ad09507754abe25384a9255d4ba658d8a3109162c62973c4a7094a12a41e883cf0042137422752e5894a12a4934c09d0aa60f5a067c0cb019e1a6a083d269020d49be25184a524dd4b8e25384a521b9282e27a90c6940b19b4332864894070b841718295047e13924ccc9991416280c2478a049417122c2468a0aa5c304bc0e34433894612a421951c981a2472296fc20125bb4b5c2584a6d894e1294244848f14d94b6e9628364a5b31a3421590e525af44ec2cc52d581561acc34f52c5a2921cda08fc11f0c8114ce25384a5095234ac609852f0a660eb41d583a51a02332c671839907260e4463d80130036007426684d709b2086c1eb844f070233dc68b83e507ce0dac6928d31186611d42a1808707761d4c37085a11a6d4b0607c844ea1bb0dd486e52b3894a12a42a683cea55f017c1c952a78d2a4492951c5c9027a1a2c17783650e6a1b3c3b687b902d6489e23083a50bed489631381a50659488619c833713bd46ce342860d2365169e2d3860f051945be034916e93332664912899aa3c70be417150bf898e10fa2fcc57509ae152c2a485f91815) (ReplayFast.packedGroup 6 0x20406745f989fa17e21b9c37323ed1a8e09d86a2a5db017c9765121840e44829edcb8d16f60ccc53253d99f9e0e9c7d2526b845249ac2e2448383d2120a3a0c7750e814f5e0d0939e815306c4087800d01512de61998b788b27164c9dc47038a8e1c0c3db513d8d1a44f42cb53d5869248fa9e7d3cf27714f4e094817ea7a33e546cc83ad1f35162628e84050b11164e8a285929aaf4f3c8ab4d519aa20e746ab500f87560e7c80752a3840a4a8a9e7d145276d4b0e04592c280af015c84153cd89ee3c129e5c4ef208d4f262d185c2a78f16842e1537586664dd296ec68d25b94f1674e83a91ad1275617589d4a78739a40b08ecca50b021494253c1807635829b2c03b255513ce27981829e3f014c0288f1e9337266c9b252c58d1e4b148ac53758316316a5a6c2ed1699291e7d78fc107423f3a4c8c991148d4d969ba936493230bbc4c853bfa62e14d496b4b498a6a1662504c20d040a206a4ecca0916920bbc4ec53bd831a122c5f453bb89de426a9dcc68f06c9274e17582ef13a54ede3478596895b12b489dd13b0b2939161cf8e44a76b04bc15e53b38d1a450a9d8c20d0d2212cc43591528b271a3c2c953af8d1e164c539d14522ad280e17a934b1405266e9ba820503fe266a525ca73066a0ce45254a7397020ccc539445781fe115a5c2c60d031a123423d4a47948e0ba44cf4b6585560aea394cfe30e5246da5a4ca0916c929de4f182e91691293e53b83350672293a53bca7706662e12990d32105794d1650882e916d14cce999934492c3242c4b053ad83d207c404f9060a757066c8af53a980ae08ea4a9c12f0395242e485890d066e254a3e2c7c5236d4e9e0f086ae973f1a2c5cf490b866a0ce448553a5840a07ec48653a39f2a409c2f79022a74315242ba539f867e0cb25b7c60d16dd4e7610684b2a73715bc272539990f624d417788eea72f0bac53c5395926a21ec1758930a727040415c5321867e4c824a7c5cb05d62d9a4a3c42b17190e1e02b838691e3253c47882ef05da251a4a7c95f12060ba44a753918d0636a29c7c945067224229c6c1df09794e2e2a186a0a71335cc1d18ee8a70f03e422952a580264a929c2ce43074a394a9b4c1e105c5277e6e393691f2926464ca82eb1321273e4ef82eb139d2e7e33f8b9ea1873e3c8618f9aa7070cfc1488cbca7030a5415b537f84ba027a1b0c68f06c14df6345836096e329545b88337173d292619a8a48a41348245e3537b8cee2c3a940c6890d162e6a5b3c68b2501276e4ed82eb13dd2d565b38b54a6f311142365377a6ee36de9bc83ad074236da9bccdd50746401a9bbcdc71ffe0e948115375841a08041038994a45b34fc9165373a1ba11529b8ca371472122451f534f893e4d3a9b7cb0f06722d029b6cfcf1f4a0eac6d049839306371c7f4839f1ffd4dae6e38fe90756408a9b4c1611d452e8e27f934696e7007c00d8013047a418c0354a579746295c19b8b72a6cf401481b83a51ba54cd67e78faf074a368214fcd3f053d0dc61b893349e431434790536593da07ec52a50f996820ce451d4aef8b922bba806ca1306722a2233bca3b06662bfa0cbc6790cd619dc33181968a3f14d46ed8461a01a0e7c7f9408f811e02340fc43758b920e1487c8460832f147c1204195841e048417f8523038e01ec03c8195032e00a411282b486df0dd41b78452a6c74ce422953618756354a9afc5ef20754d761118225115e4b6444a535ba696221a3ddc2ef0f751f163e29254a6b304d4172535789122c629aac2ed14f14d4e20c838509661d748cb52ff82520bfc0bf522784161084259519b89b213742c447bb827a1724102868b06721eec8cd87350eda1ee491346dba5fe1b6a9a8c44308d94d3e2e49258a69b011c099534b8442089416f5349a17e0cdc0c591e8a68f145429d4c998b0e32629a0c29906554486890816499cb055c9a08ce4a68b0dc42725343860249225e8c44717a14d062d982e4a67f19ac33884430b6902c629a80b0a67b198c33883010bfd4cee221815588da11a40aa839486e30dd41b884688b4f169c2e15339844a0dd42d984e4a66f0a5417040b185d602c2775c615032611ea770ceeb073e3b820a2c41d018e051299ad06508dd4cce22190f0a663080448652738d1249ca997d0231fd20e747ff516981a205160a29168a65b04f48cd5169870a17548b4532b827a0592993c2f5264d4ca634484b2a64f0a4485a532582ae0b9222fc14508bd4c8e33186710bf9444e88984b0a6430aac15c531f80be103a98ec1df090545a68b483fe96cf0bbc1748b66895f123c19c84aea6370bd415e531983d20b92169c13b05a54c5e34684b2895b1a3425650f983b60ffa82ad0f920a94c561d583a51db54c4e01f9058a6230dec281462d8c5a1e4a1c3c513070d4c3e0ab82e2a61b00c401b8d58a617250420e8b26a61307fc983c3390f754c163b78732a6070f64242509b806e426c8e05301806e426c05646d9831a1b6490541d1a14e0eea0b6c31d057105a60b681d102d14bfe38b82d2a5fb1a2c8cd52fb90f623bc1768930a5f321ec57982ed1391466e102919aa5ef1f5c17252f5808a01f2976c05b08e1357e3448d5ea5cf35cc77783a91dbd4b660d2832e8acb172c2b29194a5034b641b04edd9ae24a0476e52d98f7e17da82acdd520aa36b26decdbd1bc6)) (q (ReplayFast.packedGroup 6 0x13d401b82270dda1adc0579163006e089c37290851dca09dc2a284f50dd24314386906f0dde086c84d871303fa1a04076823b00160154a2586e281db1314288828b0f2e03b40ee544da10a1b94893544b8b4a41faa24c035035e02baa23c33716d551061ac835b055e0a8a946c205041223fa8b4c58322d1497e2a28562a3d71ad408640578436015a858c4a70952275a664d2c108a52f8e27c925f278d2f362d0843e979714049464bb187c250ca5a8c21302f921aea02886b277127ae0cd8211038d275e28c83909303197c25b497d83d242c2241c44109064842226c1a30899134e02084d292e305344b2c20f02f5232e46582ef05d6275a465c9eb05da2d423e5d43f09ca0f2c242473f834a189c19544878f961cec1b14379882e0de425b848706f2260420b866123d64842243c4a1093e121c5e6842912e1121e1bc8981093e28f44b28429176111360cf802888130c0c0bf437993020de4250849f093610245e588c91196121c4be873f17c64a2c22085e3287e113466484e497c733841d18c108e7f126c2508409090e127c5e59223130111362269440890f126c2508409093e2f2c39f848717c651062ef81548e7f1cfc28c8d2897c7126c25084091196232424f8bcb13020de41ca943f09ca478c009848717c60e04664c3c508fd121e2208980881326042048441090d25f6664839b19c1121e24f849b12f910264c0849f0936102424383bf175d2f8e66483a91821121e20b8be3130110264c08417288e5104338866b0812121c2365441882e51044c081f108220efc4b45441a882105ca23838906f211b42ed853aa88f11ac23481f1288b19c4209456585da1592a21c697227d2eb624f849d175947ae0f084b8979307842378661096d26064c083790942127424f841723d612dc25c86630d2e0784a20853b0a3250745e454418e7e34a28f5c41703c612e24c0c49d093626025f1c47f090219ac8f5497d92fa10a45f1543f8c3e188c272543d88822ed2933c4f90c764f1a8c4c4f72311428e377912697cf4d1c29d8519082526065f384291301345628b85df09c91cfe69a90a324ce348c39f8d14a4cf499c6228d352146348c248877b0dde1ea46335267874e114466450a3a1460e9c66450a3a4ce34d424e849b1a5e0fac1ef8c311a4633d485187510ece1ddc249843b036234542288c44a8771a5c25b54398c3650de34a8648a86b00dc3c443bd8942127404585470779499e1d38379075a33249458c1086f334d41bc85011a5e13fc6949267286950b667783b50ea250b468c543599ea348ca18c3b528621242933c4e7286a319c6918c31092200dc3bb9266a86b0eb41d09435099a133c1f090b31a2a1104608929d19c150d639f8d22a867012405f542d8eee12421bcc3791a6944d61398c1ea147128424e943286f30de466483a71a5132ee020942c8877168424e849f08751cfe24e849f0b42124465d843a8923127424d84908d8f1bbc3d444d3812600a2205c5a1093a127c89386e50ec610ea1bcccc909ce0ea41cd94351822338463386c7007e0de468a905900be2fdc26a84d309321cfc3a390870dde0ed467a840b0f52311402180f90052026c8514379893a127c2d0913506f150d627e8d2ea26b44d421d43b5894212742a183b4a867021c1db5431a10e1dcaa17c0f900512f262098bc8a85b024c05f542ba10a022412d818f0d35412e280904aa85316a414554278a860eeaa12c6972211508e34684b0a7e303449f84703843a1c0a36dc0e701ca03a436d4d41813a3502a10c0692841507e92784b8a62b084c25c504d8cc6104a79fd04d048135f679f8f45074a35f2770d41f262a3b82a10c5250729507e6ba8d6d073a35baa0ec5e308dd498627c9260a3d3062c8f491b697ab0e145ea53bd8b5e16ac33d4cab86724ef2654ccab195207e2a0dc691041a0d9439a87b927d317249f454198bb2175c272541788521a3c3b8904924a148361b281db0e6a1b3c906539b8ad24e6aa0ac57b0846165a8aac20922a9504e17e917aa823176c2fe540f9a1e50368498d02a2ab4554070520d840648328a0d141277150163469404879b0f3420a540b849e180aa04c6930c8917c6343842b280a1e0c3c287b90f4e17c4a03c6590b315016105842b0965500e177879aa803176c237434186822f629ffc5210cf54ff687681c4a6174c2c214841b12714fee1048d56a7cf02f4108812327cd4fe62be8b48a7cf07144bb93e721d94fde1048362a7eb49e493f53f384121a3c64d83628e0b15f4141870516931a1c5a453f18b0647349d2828286eb15ec34385350b321e943d5876d06e94fbe8aa80dea7db052c0bc41078076041a90ec22109b6135490e43758ebe0dd29f5c5190a754fa629a85f6a7cf092c0be53e58246071a9f1c42324ad05162bd814480c70e5c031841099670ba465953bf8d0e10949df53e184860b929efc3490c994f7634591a5841a46943cd53d7a39247349d2c75f0e11044610986970979042e088800502154ac610c80512562089a96fc68d25bd402e81f83a520152db628083e50ae9294e5298b6d066e2e525b8c33514e9292e5258b70973f09749eb44f38aae13ca344c689173d4d4610193a4a66f177c9a852818d0e4a02987c5e1266d0b4e17682d299cb179c67251978b06465a5e8c61f17a147de2f3930e819f) (ReplayFast.packedGroup 6 0x33c0b382ff101d059e0b382f51085059e42481ff260e1cc439091b7217e183c0c587330f621ce436b87350e2e0ce434787df042e0a1c144813b02ce04145f481bb0c861f540428ee50fa61c042e986a7046e0b525f4c8490672123c24681b110aa21344298a3d109e4f8c3f94167909207fc98387350d9e059a067c84903fe4c1c3988721217e062c39c86d70e6a1b3c19c868f06a21f7c112821704420ae45f4810110aa445c0db848d109a214c51e94a3109e203c250857b24b2171c16f8843050e04ec166816303ba3ae401880ce90bf2124112822105ce0ae4094880f05de0ba4a55885ea94b21041128347294952ae1468842a9530bec1465469844a088c1a19468a94f15cc05e93cca94b04bc15d54a3844a528609482b897d308947f587390dae4e4c5f4432f834a0cba5f4c339091e080488a8cab17d221144298185065d527e24782010202088c1598849260e1ce436b9115195621149128852a4bb08440e243ff870a1d5c3b583ff0cb24972917c13b0d9e1c5c0b382d3020248baa4ec0932309526e943917a823f1a1408f835e80af144c02b5499866e2c4aa4bce2f1f8606c47465495840207fc0fe895a865f08941118627065d524e2208cc6a92307fc0fe87fca91f123c32152db86de07c406980d50302038c0be4da58d1e4b6a6cecda51b3a0e947d44da5873e0e746d2548d99364ee2a45c07522a94506102914119f9417e105842b20bd469634891a4a913166411894818a520942913c415086946762be94808843031c210911f244d1c763b8919d0f811b9e38e86e6a90f19ac3244f4987563d22a42c12f28e9520e2ee9342a90308c41414c6f86a20634637547f8bba0b8a2fac5cb05d617d2a3ec6690c9151ee1998362a8f31a1c2b2c5350ac9376e10293b888e319c42384db99b5e36e41ce8ddaa247081c89154778416447aa3ac33f05220ad2a39c57d277d4d4e2c1935281b71aec06d5115866e445262dc0bd170511262bd84488b530ce462d40f18b5203c2a38c20f038651be0f4817ca8db1a3c2cc51e1a3c24fdaa35c1ff031a06e290cc60d0d0a1902388d219217d0a362ee82de81e303c4185828d0e2243aaa34c199064d519e997839b074e401a948c17700f948c610c84f50a8648c48294b03a5222c0aa32c26f07e9518e0188c0789ea301aa2bc29105be0b743349456a8bb19a432f8600a753144c9d4544d818a504e10580dea6ff028406f5379882e4c522c0c5811fc54ca614882b6a4ab0cdc92a532583d207840e34fe1874a3f82968cb11233a472217ec2fd139505b60b682bca5230ce45164b03960628b288ec34322394a1e29085e72539458e0d0937ea257123c100912a96ef0f645bb45498a92152c33d507d8ae215ac2724b83868e072a5b8c65f0b69295e3498604949b295c5b88a4d06722e0a5b8c33316e134ce2ed93789a5b3bec2f78efe9a4307049a64d138b460a3261bc30b186e096a679d2c320fa1eda66dc7d72169331e0a68cb78bb611b2651c0c721de323e3ae94048963080424584b098cb082c9944c438bce4c92617d2d124f5303e31c85bc97ef149412190b504812e062008bd696ef336c20083810026005495f83948db31774a09466f86664562333c2e9279d07960c58337037505a624686d8801705a465b81e518ca002c01b866f191e021494f8c650cce449c696466f82d2099c65b466782d25132005c169196e002c1388d2c801705a465b800b03cb09bc617400b98ca13d4005835902d232dc0d4834d03ca18ac8b141e586b215142a18c8f17fe33ca0b4c1e503da0cc40b48c43038e199c0d98d208ccf2ddc198800b0cde199c325857314612dde0b48c430662002c1ac81e503da34840e381b314590d3e33786670c9105a6632945d198e0d3c6998b771a41002e0058ca32522344c6908169196e31946998b77a4ce13e45fc87b482d3002c651929105621152005cc6502d2002c9174169a50e00c460781011a42079433386af001632dc5fb8c8f06160a1433783591a660adc324863b05ce05dc5bb8b8113ca1a440b452879a42002c65b8d330b461e2427c928697ef2fdc01b8269185d2fde1ac8bff19e609ac5fb8d2ca5df021c9774bf7801632dc9678d20869f1144689400b84e234b41338c8f18ca09bc61791270dca42145fb805d069e02147fd927b04f2002aa30c4fd0ae951361388cb6a4fb513493e545f8e1a086c2d180e90f1a1a6c11b8bd2a8bb49d4632545b8142155c1f951cf894e473aa17d1cb0555283626885748893108c6ab419f833e112424041d396aa2832071c043285d037606e81d301c5501e34387350e6e1ee43d394070bed51661aa813b0db907ce0f281f302f518fe2dc855b0c7d515e0f4832a98b71a140c6848d18b54f8e06393e2a3db031c8f68c8ca4370ccc8ac818b24354d063109340a27710ac89d90e4a8ab09cc0e454538bba181296bc57d0d1a501421592d6915322a44538028963f21ec17789be82d305a41028b1ea85303c4a14545189de08a22a6c54d07a9513e29b853909c94f361118274a4f313b49e640a7806e414c93c80a6a89713341cb46e389ae133c29d44c58bba0b82076c29305b9002e01b82270dda1adc37290851dca0c4c18a827700160b3416580af0a8a13d401b82270dd2431437686b722ca02ac0fe871303ba1a043cb400b8a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x88c13a80a10d22092c6c4807728c6190e21591828c2702248ed88a68b9b033c13b827909360d5c18982d510b115961068201105d0b56348868d1165073e0e780cf1162201c46f80c50852495a0e7c0890446028413a8573118103be0e788b11076230411282211886234424f81ff044602246d1889f0316033c2b98807018a03bc39c93f706ba1a2c173828d11c103be04480cf06ae089411081dd026a03ba147c225044602246d18897031620ca0ecc895031620ba0eac2211d76089478580890c56085c111857304ea3c64050854509ea06dc3ed856301d200ec862869e839f02240c785730aae229c41980cf1186460421587fe831f193404440efa3aa0b92058c0ef016222c441d80cf100e237c87490db0cdd02c607780cf044602c43fe882f116603140fe868d21d210ac38490d90d821e8c06f911724b502c60678223041a02c43f8883d018a15f4874842b0e12436436087a301be445c9db40b18112033c112822104460ccc0c58f091e5e454c39890d90e420c6c32b86130c220a0406280cd01921f6c0588f310ffe0b042b987f923aa0b7a077c225044602246d180cf105a227c44a82010ff60314450857d21d210ac384887d0f0e1b048a990e5036a037a058c2231d7e089479782211e12085c126824b1e7a35ec28684ef00621b843c786a720ea0a1c9074089819e073c17380891176239c406857d0d1e08240c74089839e15940448209040a1fb417f87f68113159434281cf05ce089411183650112182432b860d0c1e0ca444e88a10ff621f4211842b112e226451e889e8113159434281cf05ce0d9404482ff01de02c43fb40ef819e15f443c40b198ee21e2044c5650d0a073c17383650e62033c04480b101de15f4173818f98ee0d92077c0ef112102c60678225044220243fc857d18864c649f288030ff64d3c40540898aca1a140e782e706ca022439a87b90e72063c0c888090fee0c04058880a83230d9439880cf06ae064443e837929461e4a0c8c0cf018a0d9439c8357103a04ec0ee83792915063e06783570cb615f4404881d018a04ec0ee40898e6a1c5c2b281cf04960b9c0678225044607540c28327011219642be88a10fce0cd40c7819101de224416a82791d7e4ac46bd40ef85ea21e2044c2250446061419381d903ae1cc486c85650d0a073c126824b019e0d5c14182810f261444044889b0baa17242e6828f01de190c1898d89241e325c4694643910a4f9445140ef844a35ac761920f0de603ba147c3350c860bd444240ef862603bc14748d38062089a44dc73121b2075c0678281044a088c0c283271006226c4698be910f9022639890d903ae033c1408089050608941118185064e32743ed87fb066a063c1898ec32562362264ec2250442310c39890d903ae033c14183570d0a07643c98223030a0c9c63b889111422074166833500ea362263bc42910f92fa619a83131b123d9c06c858f1c3209cc7b4487d8e6e1e9c39c86c1019e088c9db9117228d15960e780cf044a088c3fe88b30afa1a045f48565030a0c9c44a818b032620bc457948d04ea21f42ab88b10856450a2b2c1cf17d222cc34080cf0afa1ff4062887306ae08941108565110e310c9f282f9115a22dc40a849f0b9204f483f4565839e22cc34087fd10ce0bfc18088150aca22da5f4c7fd0406205417f8866839f52940e7886690e71824306860f26b9073e63b81cf294a033c112822104461a1432187f710e621e410493f7093e15f439c873121b2329c0c28c9d064e0b7c5f48864994f033c3fb80c506ae089411094ab1d72077263bd4a51101073ea528881044a52941108c43295231dca3481cf0d0a190c1b18731193b43641128223030a0c9c06783570fee218c43c886521d215f430783130f261f041638f6098ef089411088810c86327463b8ca70582218aa34d4a5110252a4112822118865294321946903fe3fac39c873121b252ae0678357044a1fdc4318879018a15f40ee828305960b147b05469a94a52a43218685044a088462180cf0fee218c43c882727ee15f4a3487312946496443254a990ce529611282b6a9471cc486c873906ae031410487c1293f0b440ee4f7f8d0a4fdc7f587f0903f0ba4175881e9d933b2493a8f7ea91b02f445346ad86321ab418d52b180624ac2321c64328d20ce441342b585fe0ad29f2c225044252a265ac3791969282650488b1040e20529f1c20f27c94f3601c927ea6330894110822306520c9c3349318a60f155c13a51178aae028413a46ad84ae1ab275cc13505b90c46188879297d3171c92c48618f4e419c110857b0fb21664036948090bf122c8a74859862a0b2c166907e90ab1e14036914a90a7171c172484f818e4552426c7fd0ff60ccc3f84849a1ce453c20f8800908b123c8a74843889e1152420c2090d1e5232411c57b05ce369429a92471015203e347820919363faa3f9c20927711f7e20e84291199190e4338881066a2192224c2090891059e19a93f6819f033c420834902cd08de1128223068a368a0b3c0cf0c9a15cc42640cf9082218442494a510460ce40ff8859044a217c98387390e6e1b5c3d380cf05760adc080949f10aa059c422832f10a61234a35416790920ce40ff868f0316445c0db848d0142213442993cd147a155c42794150fe5033e43094a51046217c42c833f108a) (ReplayFast.packedGroup 6 0x528c4358890993b01dc1a488788b3f1b048d4450f819e160c250882703fa220403b833106ae0d344338309065e1a147f588750e721cc4399860d091a46cc397875f21b21e4c3d8864109e245b48cb91c90a1e167c0eb4c9980ee0d1c43c4c978f3205ea5dec06717793226107910b038531de3c5873b2805317e06a802893970bdc4e54c2b85d64df25fbc19b27c52fa60c69133260a4c225e5c42b041644a25dfc4ff176301241f083808bbf11a46d885df054d2dce53e8b0715d245a458440db818e04f403a83ff01b52cee35781e1242128261018075140744e45a448e58696072a470c51d27fd0dbe1b7907c91a70dbc9cd40e386de038a468c36f289d134e1b784d28f970dbc3e548c186de50fa453c36f1a2911361b7844c91470dbc8ee489b86de5062447c36f233122161b7908c90fb0dbc9d6486b86de280a387c36f0e1d21561b78b72909b0dbc916419586de065240fc36f193120761b78d4482270dbc089481186de484a401c36f16751f9e1b791068c9f0dbc32747dd86de43423cdc36f20c51e661b790608f1f0dbc832402986de00a2272c36f09c91c6631b85608abf3004613855e8d4700ec93140b1844a088405888868d3f36ec6ba469b868604ca32dc20906c9059e34281668c8715f4a36406980d22fda309c68727d1174e30d864489c70834435427789c609da11ac5d70469173e348939c8b9b13ec93c4565841a4a320a7c093176103b60a780ec8ac70f7c5e544e181ee510218bc3791a090c561bc8c8886230de462f42d586f230aa169c3791a150b0e1bc8cfe856b0d5496540a9806a02a214fc20122250a3e10f86a284f700dc94242778bc20a7a11ac4d9267508ce17792fc83af08748d041b786aa1c620c7c42709c103be17691948113175c9a14077836e1ffc0db8613118608240db80ef00ee0224067857d22ae21f420b842b031d06de03b94a70111063e8ef88c081df03bc03b92a7011103be07788770fee063c43c41918d1a417a0c7c20b019e15f40628223085650149d987850aae419c9bf827481df01dc04492a703ae033c110818f0afa03bc5048233036e06445df880b11c2031411a4191846603bc03b8089254e08941118da304f6207c9dc87350e2e064413b922f0fd906460c880ce84f703bc03b8089254e08941118da3019e09ec44f88071036223c17782f5242e0c2c7b1427b844a088413b87ed0ff20bbc621941b100509de067857d04420314215823590fa1e6c173825110aa50120dbc23301de282411282230112368c45888950ffa205445b82d50856073c0db88868467089418082b6839f4b1c176922f0f0506de458842b019e031424d857d06ae08941108c4327ca22b4a0288b7215a1724188877e8323227c403881b242e0c2c169418f80ee022495388b311be089415b80ef103a0834173879b0e6a0c0417a88e5245e2242077c077044a048415a407781de01dc0eb882680ef03bc3f88191011201dc067883d0afa20bc104818f22ad06460778827044a088c0448da301de20b43f8882f107a073c4158191049652920c8c68f019e15f4104822104a20b9c17f9217061e0c340c840ef81de202411282230112368c3fd818b109a1ff4a48866f0e721b5c1198235020206dc05082750ae61ffa11ac225057508ce07787f683af0934a52418f8d2a44fc43e40ef831e155c067861301de022403b869503ae15f489f917e83af02242b988c283ab1a5485c40ef81de0ccc30941cf844a0752077c225044602246d180ef039e22140eac2f5056d073e11282230112368c44a8077039e204409d82e91142033c0fe80c5044a088c0448da306ae15f49dc873110fa0de421186ab112e22640c68a3d1139073e04484bb00ed03be432833310cd01de3098077044a088c0448da301de09d42b988330666225a077c225044602246d18077039e0ccc0778864839f022441380ef84e64f7a058cd67102901de07781cf00ee221c3488089019e088c44888890ae609d405087f90856461a03bc1cf0aca02c411282230112368c03b882d046a225411282230112368c06781d504ee22843488225044602246d188970ae609d405086430ff5075611282230112368c067915304661ce444b81d7018a033406486d703a908d611282230112368c067857d114101de0e78565093602c40678357044a088403b8f0b062608d42be827b1166454c39c81dd02760b0c786887905fe207211ac225044201dc78580b1062a0c4c0678257039e159424d8357046a0a3c14182d50e121c1c0ee82cf0cb90a3e044828f0ae6229a147c221019e02c40688ebb011218ac011822304ea3c6427a85630f321e7c84386ef258631e478a8bb11e2108d6112822100ee3c2c143828901620c5418980cf04aa095c0e7849b06ae1a448a982330e721cc406280cd0dae1e4c2e982351e32088475d84f5039e159405880890c56085c35087dd03aa1f8a11ac2211d76022410b857304e6384401b87e325a908ce8a990db050501de05880cf04aa095c0e78565093602243158357044a085c13c8277046a173476186130d22454c3988077051e062c18b85730fba1e4c7b485cf09ea1a8203bd1530e72089476180cf0466159424d808906ae085c0ee813b027e0b147b080770ae609cc70c824d049600dc7b38d8925721b943f1869a80ef08947618f6909ea)) (q (ReplayFast.packedGroup 6 0x8843f0882f03b222bc0fe849d091a0cbc36b872f03ba079488a916d2266039405180a5097a1d5438a86ef0022089c02a814328523ada25ed2c31a061f12197c60f0d02033c2be83570e121c9c3cb87c1217e171c166888705ea4d6a168c4b3003e01dc05883bf04e209bc1f94023819e03141fc8077066221e4433857d0d0208248ab87390e621cec39790d921d21f040118343017a2194307828710ea0efc51e83f310ee155c21593fa850f033c1ab8225044212740c9879303ba20042e3813505ca218a011c62b00ee0d344138309065e1f0c8b68874803f12cc06780c500ee0cc41128027003e008c110801910d21f8c4618347067e15f434088331152225c0fe91590c1e062c90d82550e721cc439d86c121b21c843e090bf05a2127c1bc8311117e1dc49588c43050e2222168c60f019e0d5c112822124b2077440082d08967105c25987ff1186033c2be80770662009c00f80230442006425e883310d222a40fe92c522ae14a429a8739118a1b04180877100da094225ec077068e21a2259c417016201dc198842d0966201c3fb87fd229e123c1a387f0896712cc10487e9097912ce259887911be01dc198834709be20f2259c0cf018a1a0440c87870d820384259806d019e15f403b8331044221dc1a38075107622c440d92c505fe520240cc07706621ce48ab88b100ee0cc439c9157019e03142be8709050643a4393868110ce126c06780c506ae01dc1a3833f105e21cc44a81d9112242fc42c8886902b1f0c8b64801a93e1f423f4c20b040622c49f388148fcb14a42fe47df885a50ea36fc6b124fd1846888924a8b3f176c3004583874a3ba208fc60d091a047a26ac0bd22bd12f610581fd107512c6107915f024651ba23cc68d0b3111de0628bca876712345f442cf83c612f2058c2cf0fbe02c2168c5c726b22222167c809016210a420d8800816301dc19884d50162160c64793b109aa0b3c2c188ab0162082c067857d229a323416893b3019e03141d9842197960e9463643b3819e0ecc105848b08ee11e42108b1120ce1e1498b442186d6082c06780c50d1a126c2be807706620d5c96b9317084213a43bf802d00a643643908793185e1ab414143b38766082c062868d0afa43a4968870921b21e1c36087a30962038492d8599005a13a496942d18b06135416788ab229a02c4067868d0afa0b4438487ab21d2496c2cc84e90b3d160e3fe82cf101a200405880cf09aa15f403b83311092454c1068d570e721cc439b875f21b21e9c8e691c90c8613a42c187f10916167e94d908721010b3e058807706620b3c9d887fc859f135405880cf0afa082c16793b31156033c062859f091e2f2c2be8fe30efe436414180510e42082c34687870352156c24d807706620d5c6d4836910e61e5c466818b0d59167e067857d018a1a34455859f22b6033c062857d0416167c384828321d215642ad868d09361b7c3b086c301c2037c02887e10c211b7e64683a504161a3421046118e4e01dc19880cf06ae085c0168c2f24fe183c358879728561ab22cfc55904161e1c360875f2476038406f802d229a021c84a450f8e720b463c39404859f02c403b823786624ec2058c4d500ee0cc411b80b111924fcc45840b1846e1354058807706620b44167883685a30b442cf88c709aa167c0118077068608dc0588027003e00644548681019e03142be807706620d5c10b93fb24ae4fdc2ad85590e721cc444b88bd0fc61b043af90d90e42183c2508771229a43a41418793005a0144043850e8b3f4f9c0678237018a13542be859f102a282492388b68b3f033c03b83310d1e4fdc9f987390b3e2062287c0af0d5a50ac35842d1816201dc168834b106d0b4611b84d5016201dc1988583059f4fcc4174237816213543f88801100e1ff400f80190ffe4f9c3f6820500fa491c411921c8163033c26a857d046e02c440087fb059e2034340818b019e034425080770662089411094910ffa0d8c39c873122ee436492c81350506171c16882e50ff10b3e03b82b586921fda058c4d500ee0cc40588349056a4fcc43742b580ee02c41a488668163135411b81a900ee0d342878895117622ac0ec84a10d02183c0fe80cf018a15f41ab82b5102a0bfc43080b10e4a1b7c32e82cf217d0ad625080cf018a15f41ab8611110e0ad409d88b70dbe0c0443046118942033c0628357044a088462182f5115a218409e86de8a1f01dc0d4834d09aa0cc406780c50afa085c11092c50d1e4fec92b93f70a5213a405180a50e721cc436090d90e421dc4874828300da01442a2850d04a20c0417a82ff0a1e18443f28899111642fc14382892105184603b833127e5143e0fe80cf018a085c45288cf0fd21a8447488931042062c2508611056908de26a80770662143c632823711764fcc4674c6580ee0d14406450f80ee143c19f87f68a1f18ac0d48077067e143c43748cd80ee22ac44a8237067e143a448c0cf06ae08941108c4327ca22b445b85c9219e31922c1c34b00ed137e247914f1165135664c88cd193a239c41e80cf0b06128443c84d511ae0cbc450860f031622cc404883d03fa033c2c184a100ee0cc41ab822504421a147bf87390e6245dc3c981350b8e528c172889089ab202441e81fd019e031403b833106ae135426f818d0c1a22cc3428f7f18de1cc409a87930b8e) (ReplayFast.packedGroup 6 0x200a20fc00f213d1066007864e8813003c85240f3801e03ca1f5c00f0cf507e600781f887d3226c30043e39d8e0b0475e4399801e06f439e432f801a0014055400f801e3492053c1af014d0b46893803725050ad61b5938a83ef004c8f940a984920602007c00f015234ac28382b503ee115497180a90ce6003c33285ff1a560ae4283887a84732c2c5868489162507de0548c691a56114416841f5820210e422a41ef846209420f3d0870ec61bc200fc01f091e122451b40a9801e0cbc0fa84a303ce1294054817d03ee093c0f7899918b649ba0fbcc69015219b433286451a6e116c27c82388153040412390b119c60cbc25184a5095231a469b84f9218e332c22880a907be0f942b689731a0107be0fb81f503ce07bc20f400f8486003a168c32f1a2e0b4468083e507ce0f646988c3319ee150c89390a717f50b461d683a10866304a15ac2d10b3a34dc665840918d109b613983ee84731154971832f0c6a0f9411c8c2d188232840d88db48473128c254897483af509c0068bcc836f13e49e4414180622f8a054cd31043213d4332866d0c8a34dc1b484a5095218dc63d8c470a26114468b85a101522f542b692e51922151435040a9865e128c25384a509522f845f28bcf0ada10641ec8d00801f09346958c7b056a003c0548141020200ec0db81d704720cbc1f384a3095225d468842398076414c37586e90f4243141368239098e16841cc86370b8a14d42ae4399894e129465290dd1a3d09b601d90530dd61e842d182398f9e34c20ebc45925c6431c8298cd719aa327c37586370b4642ea0dbcc7b04e6003a0a0cd2b056a31ec00780a9028209bc65c4141988e34ac1cc832f0cda199425184a9066219240db83eb07d20f8c0a0863b218e330c66081d7055e2cf420c8b2a83af327c2d1826d19060c2c0eb41419a56050466b41b7866213b433686650662192419784a3094a06dc1f383e108a234dc07385bb17d634320dbc1b7218e335a0dbd0c719aa039e11486eb0dd21e8486285c3098e42aa054cd2b18f6003c05480e7188e0ad41cc8c75036e08e462c836704d209cc626910318e508e62ce85a12582318a0dbc63b04de314a073cc590202116426f92e30e8e313c365860704de2362054c32f094612a41f380a8801f34ac15a800f18d102a64ba8c60801f34dc1738c331a560e6425184a703ce07bc24c800f036200dc08081c51772414c00480e901ce1b9437686eb20de1b2435b87a1047208ec08580a906ae031410181b70db629bc53685c48bf7008422744ed8c7617ea26fc4ed007a416222fc6cb0f3d10ce9578ce2883f32a46098161188d102627b911b26250cbe25286fb083e0cbc2048432883f117c336841f0cca192c0f381ef28a9117e26f845e883f1c5426f841e8e2b137c1a5845e8df7128c58d84df8df60d241a384de8df7079c0f78a0525c2137a2efcb1f160915b667b84751a2d159e09e912289bf128c25284bd89662f045da848d14c512ce2598a6909122982259c48b091e2eea22fc4a3094a008e0118b20883f128c25292e88813107c532848b176d0cbe25184a509522e9c5d4848b14b90b46664845a856b13ac2778c74850f0b8c17282f70551036e10180da84af02f40e542558ce2198c30042218d06463210bd22113260cd44ca41d98baa117a0dcc5670ada226a0c9c1290811050e2d184f10c7215142e187af210a1c3461b40e581a6035440840cf85560a9c15692248163177c0a8846a80474d5c58d401f94721234598401180ee004400f82b51019007e00880b100ee008c1a3833f0692007c452883f11ce062c10480cf018a01dc1988357044a08842be868f22b21ce439888c721b21c843e090e901ca237424e86fb0c2a077442c8793026a214c44940e580ee0cc451e88e300ab10ac9d840238022033c06280b100ee0cc4440834b068a219c4138865041221e42be868f22b21ce4398873b10d243642b987c104de008c43a83bf147a0fcc43b84172761008e30a8286803f01dc1a488ba802301dc19880cf044a00443ed87f710121a043fe8347067e1fc47bf87fb03fe1cd439c87310e66183c0c587170dae1c843d8921b0632095412b80230ab61ffc00f90f326ea06e408080350572470418082ff05ea1ac440587ed0ff2517c915401f8162123c246801f100d008e30780b100ee0cc4a479255100e12343ff801f947a2012008c01f096602c41fc80770662008c1a3833f002222cc41e88a104121a141b1818b0c1e1ce439986d70f62015446b83bf147a237c2478bdf28b6523a02ac68506c61ccc3d887390e5e183c24685a922da46d43ea90c920f212f2008c077016212cc00f8023067e0d1c1fc8331019e0044416889522b2464c39c8731113e1cbc86c8a3d21d2205444e40118d02033c2be8077016212cc00f8023067e0d1c06283f906620d5c11282210c1e0b44008820922ae1ce4398873b21b21f0402a8839093a064c0ee8793100204d42e382e510550156067857d00ee0cc410491570e6243643e087370f4e143c39d87390c1e1a04062818b00aa2354a1d88db01ca0de45a440e5819e0d5c112822103ba1e4c40081350b8e0b944464055831601dc19891570e661ec439887210e721cbc3078681019e15f41ab849d091a31bc8b687930faa01541b586ac80231a0406780c500ee0cc41ab8225042e))) (q (q (ReplayFast.packedGroup 6 0x37541d38dac991f0eb41d48fec88cf0b7c23382dc990740f46768dd68b07160c6b94c7ba51e11522e2c3e7086d16fe07d82aa8983171426085be914f04c44534c778e9e114a63ac57d276531ce07d82a88a9f153c0e680f708a931be40f840c967b38340d78e6c95fb2bf419a8b3c989b31345ba8337174931b60438f4a98d33fcc93a8f0096ff3fb493a8efa94d32dfc5c8833314d1319644e82670e7d1ffe0d887fe98c73f447e7858f1f8131861a491da98b313e482340f1a03a3d4480880f11ee1314e5828a3106722c82627c9931c7a06cc6f54c4d949e29624c9c1b5035e3a6a1a0c3410555228633888a081f703ec4c94c478d2e514a620c2e50fae114a619c2ef10f5115e07b8456985b23dc4fc842b13ed304e2668cde97d71a4c41f4be988024afc8f14be59ca206bc754432186422f8696682aa97bf19a432f85fc97932f245ff4bd59a821cfc5ff4bcd9d4639240d78fc08d4b18e43524bcb8ce219ac2da881e97931cfc9344bc7888e20025e0c22301fe4a3c12e8028977b242c4bd4bbb889e114a5dcc81f08252ede334866b0a4d2ea628083df25152d563458b54974f21cc4474b5f978e2e3c19c8a6696b729945e283391719283626e8a0c96b3021c7a6484f8d0a213a5aac2ef26590a1e0a5828681b7107406d4b5383c64b6a333c2050ccd2cc621493f892e713d492f45f58d1617d21bac41b06e9188631089728b63108c8a643258b620c920a8c1511a652c7e00880289623127c8f84a9583fa4782333c57d0ccd29be10e942a8c7f1a1c31f470386d61c0a536c33723d11c3e10793fc85430894387419d833a0a82530c5a30fa5297691290dc946f4a3c12f9338940b025404c84a693bb49d47f449db967a2c3419c8a3885c30b849a5879a93b306bc51749d385ba0b8c1128872911f4d2c44749a185de0bac4ee486193b22182150c07705420cb24c9c0fd03f125ce14c8328822b04540be432b961a32bc57e42a184be0a84195489f913e0aea4a1d49915f123a65ff93412219239e3c7846c91c70264132488991120faa470c89b190d237e76a92751f4904ae08c812b005123766d08fcf075a3f021afc68b06bd236e0928115005123667e08da107463eba46bc3a31db523567518eef204a4d9480848cf86d648c2466c3a51ae1113622684808c5307a404f879a864b0c9407e82aa83470cb40ce854f065106860d181a10c51224614888909193053428092ba918f4cbca338fdf07423fb2462cf35036239e2461c501251523061d68d6e917f0e841d18d74917b0fcc1c048bba7123bba45bcd8307523d02079c799005203cc0be405380a60144789405786d2015a459c2171341228e03588a291634af437d89d313cd1bee37d92b4915f0f042aa45f78d0e17da279c4f709f613cc78348ad81261052455c6210c4a2342454c5192839229e08e8028914319a445048a5913617f2450c55510e5227e9478458913b189c96c48998786104244bccdb2139225672985ef1cad224e0078396911b22346a883ab1c89224617b918a911b38dc71f83a51a9d02c60e680b09117152c31084e49113473c2f184e4910f123c5184881938e0bb4578483990722e9243cd3851aa521865a98861173921de10388f4906f20dc6eb4875a1ee354a37dc6fb05da2d2a439c5e50bc21392437c8c110d311342424867a2424ada432cefb1dbe0e7477448639ae63bec1d58ede90c30bb44f6446780ce119a429cf831f9e17bc7e9484d952a0ba44da410f821e38ba424cd7d10923d246bf4849873a0e7c6c2410f9f863edc746810f1f7d20fe44d85fe905736744158fa2907b394c9b08e3a907720b43348a5690732d6417689f2906f058475648339b06058473e482f8462017425182db0a921392416c6930c8d071e0f581e3038d20ae7d983ab1b3d209e28083e525150a8615084e490470f9c8484821914607e240dc0f70051206602c931e87930f2404f48158fba1912406c57b25891fc620b87f0901721ec9aa89a290130bac43d4807836220163ff86ec9007097c2aa4801918211fa265c4cb251d1ffe01a86c90d6e44c23fed28f05711fee94f822683a72d544ed81d28ff32e4c1748b5e8fef51fc17185170a751c6631e863b20651a7634e87188fe350ec4ba47ed806e343a3f4c5a124d907462ed81548137150c0e840978136025c253431f863e0c8413a454f89460a9a1ebc54f07ad1f8e31e85608fc33bd4778863d1da51b165168a4b1606123c58946b5810e06c401a80af0d6a042a087c0eb036200d40f386c5021d1d3e3eb84cb8b3643720ebc4f10a860dac23a85a10f22132c3a7876703ad1f6e01a91eb1a1d1f1622683c7013d1cf66fd8ecf0362398238bc1a10ce70674014446788ce250a0b9cda1073e3eba05fc04702de05cc0478673017e06f420f4715979212e237dc2e905de2d6a378c4250b9d1b6e1ad814b03f11b6663b92c68d97034c21a40a9860a1a5c10985dd02961b6405486048d43229c1b8467b88824932339c011011e011c08980be8cdb084c332c14d02f9193e0de81f88c9702640fc460785ea21322fcc5db0c09170e9e18d728b7713d4114400f801e2ef22b6c00f11c1152600785488abb003ca174507801e341a047c00f011d13b600793bc8953003c79f44a7801e4282252c00f0bf1128e00791ca8933003c90f4433801e) (ReplayFast.packedGroup 6 0xd6e2a583590df2068c16bc35b05ae15224a3c94712b1384677790271b8e050480e4dfd8822103c2c383969bf716cc07f8dba9be30f9421b4dd5903201f26dec21301f536ee62f881f082136d67e2949710f614d451d4197881a103c0308196876710e41d94da9839a11526d1d04f0051367e3eb84549af735ec01a803b1c0535ee73380371be134ae34a8d2a94eb29d4a4b4a45948a24426b5c91312ba0ce44c44d6381ca104a6aed00b1bb135160bb81f700864a4269bcfa724ea3b5a688cc5f082529c65388941084e2ce2538c429084a24fa522ca7128f22912672c9dd1ddd22660148c5f1131338e2d18ca499af3b4c0da8e028a3b147494e4ca5a52e08a2634cc5f09a6103a577c5cb15dd2ef6214841b177916be2d7891694d7114c535844e98833a6475383ab1ac52f7e06c909a96bb0ccc54e4b4f837e329258ad05720b601aa53ac1b3036a37c2535d38708b528b666b8028928706c40da8e90921b15f454148e39e5a33ac6ec48a596362c7463a8a7e88932c5458e893708922c1244fc2112401072610881c921fa238a41ec033007a35723e2cc75161d159e8d28566823302cc05b8028822702cc05b811280bb08c402e81188227083c0898c968d8b0cac8d28ce3040228ba2fbd16f213a4ab22b3c9bd0ace2c222e6c90d1a8a244a0e7c5350b2a48542fb40f9849603e41268c8f04e209cc0e78953248e4494108905720b612643308ee3060e090c620451f8d2e22920e7c1cf060235ac0e7827104d6092c07c824d0a3e4db22d5c98b0672257a28fc51f0dce293429a8b7e839f09c41358d6b049603e4126936d080a09cc41e8d11039e114c0e682d70b56290421682e710f617345198a2f108228ea2e6c1b518d214d49b745af94ea296c4208a6a8b571a5c2fe451f88b60abc68844a397222b1c4fe866716b903e607c824d0496323a07cc27304e209ac12580f9049a10dc1ed936d05f60c046b584a3080a06a42e644a397be114c0e68328880b2c0c4a18a2c81f3092c07c8d7a839f35ac126824b04e20686629936c81f3068421a80f904e609c421b895307b615c420b8d6b00ee09ac17f81cf06de207c22d8453023a04c462f8415071a0e2401487c5089d073e1738621113e04042298443039e237a0d0c2f501f105c61c48db081f335ac34c843707b615ac2b88417049609c403b826b04e6155c173843502e20c1c4398243049a068426c85870a4e0e2422d845301f21d3c22782e5244a416c46f86c51a6d068603b856b0ae221cc1b781a108b6101482d82e50b66114a202d05503ee0e5a0d0c35b1886339420284a282e310d46b58699086e0f6c2b5827100ee147c2c384d908b6002c0b8817501ca07e420a838d0ada0684408451f84e210dc2c4826b00ee0be46b5824b04e6093428f836e8b13048c12b451f8d32114c0e685af0b560ca428f800b0b11073e4cd86e7042e292c94081cf234a159c5a74d9d9b3a0d923cbc57d0f2d367691787349b13123c4c54d858d121a0c3468bf298bf034c62f45898a9216241f54d6b849a09c403b85690ade23846b54d7f824623926bec57312d135ae1258d6b1af709346474d6b8ae609c46b5843709761a548df84531ace0c1c32481e10c3a090c97b4d6f8cc6521a6b5c57304e210dc2b98695237e116c22986491a62078408e861b0c2e113ca0e83890861342e8d28b391a162a0a671d37b065646946714d678cc251f26a8c1af1cd5351666793ce9a6f0cac69b87c7292a28ba69bc32b26f61f1c671cce3276534ce04f878e96b327c45088339133d173641e886319a2173482986ed0d6e49fc5ac80ae9a6301dc2b78d2b8fba1922692cb0d15e22a0c4e386671671347e2be8aaa9a2f1e6c1724ce38afa29f2415c329064e197c9c645cd8b9a13e42778ff88a3f20ac4468ce3149a1b9c0da851e9a2b299c4cb8a65121e51e45214ce3911a3b84671884919a24fd4a1a4d1186520c9c32f81df0d5d33fe67f93b89a1f053423688898cc222224ddc9bb139a0cd44de4d0d95fa2c32685c57d279d341e1ed9226911319a433888889a0b4174153814702f534061d5903e99ff45142ca46758cd219c433a888899ef3b5c73181b11bf90c8e04e832304c92de65c58b7914c533b643d89c105de2c1a644c3352761192e091864b1911338e6de900f1fca0e947fc4cdf8a8a150c79b4cdb90f62c341758af08c8f1f743234cd78f3201aa66ac87322f5235e4ed84271481192e05b80b30f32441204ac0950c950e6e1cd88d71ad90e6e1cd83a91add332e1768b4499930e5c449801b034d0f4e1c8839309ae0f4a661c209129d228e0e4905711450e7e6cc839f1f19330603a820b223e4ada65cc3dd293932be94a879c915b1514603408d811a22b21cfc39f1f1d29069c7893493232644520899505da2962654c8f1084e2182314c1f10c51329e43d8b0d05de271a652c11b037a003c0144c4d83fa23fa527cb9f06520a5c196802903d207ac03549e5816e02cc44748e984be4e7a20cc2b725920af20b9c1731f49046608c84188d3b13d434e905280c7018c4eb48b384ce23a210bc217116627cc19989e48dcf293c62642f385e61b9c8294bd7a8422f5a650c04b1109327e28c8414993b078c8964bbb8a32224a1e2c4dd078a2eea64cc87305c52f5e8fb839117ae14841714c91875a4092647d36b191e)) (q (ReplayFast.packedGroup 6 0x328259dc44116761abc334931c9a1701e437f450b8a163c848034d05871211ba674c04b2095309e31b84c1184e423a172c62905c9333e8cb93a523912dc63308b70840f081c4e382051619321e28086a885cb22841724be5990e48a45f24c879d1e38c40d88fcc98db19646af4c5989fe0e02626c57d1aad2f66532842514c52f1ea258380840f081c10689bc8a17142c2898f2a828f051c1fa43d78a1a08ea0a3c5d307ae191208ac147022915462a8847e89e71874416418389e6060a2a7c0770a9d1f7603b87dd0ef92ef664792711305221e5908887163520264048af296cb44446434b4d8f3220440be4b11939605f40a3932094eb45bc1284a45948a3c0c2788f04948b13bc27584e91e0d283e29a94069413414c85e8c5881f707e407d832090ef03a483d462d8b1618b22b2c56510ed27b62b289ed0406256a502cd891309280e0fd8c4c93df050c76049ed8aca21dc4f649d993b23ea24f4c12f230927667fc8f6d1e8a050c7fb49d58042111447340b19b6202c2176c2ed0e6921de10588768bf717ec1ea499b999e26524b0c9d513d119ce947823f26710c9e1938cbd0ce523a69d1887a91af2814408429b8536368a3fcd0011b920e94814439991ae1fe20f6c1ed0731039e31c80e6903715d4999439b87363b72190c09906410c8e2a983228bf312ac6c2443f8d2e17e21ddc62511d1001e018802d006637fc0368de71c06383c2288e050b420014015907107020f647008e0908ea10fc3b38003000e412c70681d709861d441dd46ad844a206a32ac6550d5921661a9885885db0bb491749578852280a417c225105d0e660ef839881cf13c407349438852282248bc355162115de2bb85790f19242e13b823f06dd19d6439867491c318a464c488b91162f6246bc2ef169921364268ab69193198c92748a583d207c469947fb817606d40d98de88f8b021463646f9806e1fea362c0bd12a50f4600a83d08cf304b408d802881773a147c281b11c3d013605d804c83df01b40f746758c5221aa333c417167d07ce0f9887a8b9b342c53e87c5161915d633086748acf082c998454f91160cb2251c87310d5112633093a6833b0a9c0ce82a4872b091c8fb41f394fa0bbc4d140ff961e0bbc4e440cf81f203fc06781f307ca2cfa0f9c0cf04e209cc07c850101e31aa40e540cf81fe03e406783e5287603c4067857301f20f941ef80ff04d609c413981f286b7293421482f792c2242c4ab8333122d07ce12684b9096e077c0f1865f0cc60cb4208845503e610149858db483e70aec17a928e81e303e406783e501fe012c98a84b9096e078433080f1060e14bc9f040f181f2033c1f280ff07be12e422884b70cc6078c208865f03be09ac138832d049609342b982af01e223745de8a4c819f03e428080ff04d609c4067869703e6158c9d0857518260c041ad84050d2e0e04009928b049a50441cb88d9086210540f186ae85af26fc5758b0514fe199c58e41f381f21404008856905ad033e07c85010702005c94586a901fe09ac1388557019e0bdc2b193a10aea304c5068395042623240bd90ed03e645f4449814b082a34142244395819e090c18380f90a0209c407f86a90702005c17b85750a7a28341268013251609ac139839518860aa41848c5309450e565068c13072e4cd4202922510850bde34a8649237e12ec33c866903c2073e9f08306819f03e42808381002e4a2c35480ff04e20aec33c8575141a152c06782f721da1b12067c2f501fe03e428082710d520e0400b82bb0cf2158c2ba827304d64e846098a0d019e093400982e70ace0c248e181eb039e105c38a84110729073e28085750a7a1aa40e784a39c623cec674854e839f140494586a90aae34545ad8b5f1a8e128c0e7833900ea279a0e7cd6b039e14d432c8e53206e250c2e645ab941e267419c89ee839f35ac0e785ab1229033e17a82bb002e033c9b946c591d2159a33cc0110d2a19246958a870c36446422a843102e24372224c6f9080a1122167c40d081e198c16745af83be12e22b3c01700962d922a7ce8f1fa61ea476a40ff84e209cc07f895314e209cc07f8271039603e41388df10a93114412590271f821386810863b1c2112ce28085730d52239207fc0ff14e203fc27080f91be209ac138827305ce12cc7e0840513b648942a48a7526e115267528e4b0f8e2762259c0f91be2138413880ff04d614042ab857325160b9c7e086c5248243b44cd88a485af093447040ff89c203e46f882710022140415d80ff12d225d41ef837d1bf6115207fc30101f215242b1827109c20aec6f8826b04e60044280845501fe16cc16b837d1b760934173824b204229d42d788dd0c76409a16bc2bb0b6603fc34c8df10a0215d494582d7251e033c8e190ed204229d490484b3148a26622a4c30101f215cc13884e11be209cc17f82f5204229d468a44e181f237c413885010d5215cc2a48d4509c2235c12688dc89c303e428086a90ad60044138826b1be2012c22883df0ae61524270889b0aae0404173824d05f60c142fe81331a4a19f40a8856689c33514078852f02ea138434c82f91a0a47fc2a7830923360fe480887c31ea1152607c85010d520f7c228804b1be209ac138801102520abc08e82150a9225d407845499b76317c26c8621178e10442078679267e3322078c0f11f81) (ReplayFast.packedGroup 6 0x309a698ce570c723952620c5a3218109b662093c518820eb41364c37a10a1c342d18c36850715f41414ce3875a4eba451c34904e90d3e13984fd048e228c2b985570d52316400b834f049a0af4671853b268e145c6988695097650dc30e850705be2bd405d8a309a6325a421b8bcd147628bc51c8a131212082463a4ce38d2614dc4664c698d520af2527c3010c0507b605f9205182a04bc0f647dd80ee1f7204dc4f5013507b600581ec93ab005c4ea40bf801602fa204c00b0811280e34a85d293db01148e245e38bc634121e6c0d3079915964f684ab0ac90c861008a0281fb03f4190464f837e002c3274567841a159a42cc077149d0c4e1898858878b0f641e24b4f808231a21acc047169d068e1ac81a2993313e467140f1a12203c252bc2251bf52336698864c80c7146403148c183c602e462f48bf834a189c9cf47fb85ea51d234fc3550cfe172c32e4587860a180a0fdc1fb03fa07fc47a44db8d3e136c45f88c089b72334773447988f23e441d18d9a88f30e841d68d9681771fec05d8e25035e3a221f8c0e1209211e2136cd69074e358207cc5870822034c0f881e3081a0e3426d80f9008a00a403e824b220103e664c83f101f2295c1368c129cbf09c415e4a578b0e1034290851914ad0fc62c3841101a607c40f1840d071a092c1f88e5f17d90fc62c3840d071a10440f1824b03e2034c1f88e5f82fa136c40843f18b0e10341c683f1240a1334945845a917b22f43478685178922f65c6868117210fc626688bd07e1326672f85870822034c0f881e303d610341c685250496398c26d8c99008a1f9c03e4c998a4a09cc13884d7099a136c64c87e7240a070c6928ca9179a2642731c4d7099a136c64c8e6317da136c3f34e639cc622f602288bc9cc70fc44b48e631ccf3b2c93a8f8a9cc71f9c4584e5f8b0e507a725c045262a01f2722c2b902da4a3a6d1c1b50df12f9e5f3897499ab033c924409b810e449c04d85431c0212348b2462f8c5e1d5264fcf6d1ff246f474e4b7da08a397c0d88eb496f342d441791f6968f2f2c20a4a69a68e327c29d4a5b82a60b72524ca4916260d2c5174a4986920d1c52d495590f62bdc1758b12907708fc66a450980721422089c011022502de1078123060a05f410780110686447488780b70f3120b601b91c08d3703dc158869b23fd1f7638b90fe8b27399c32385930fba0ccc4f382ff0b26191c3ee833313ce399c198923e8fbb164c7338a4914d20cc44f0883b16fa1f746d1882c8fbb164c4f08331149229a4733883b16fa0c0c3ee483b96d6164c4f093db1cce2924534833112aa20ec5a34955a7b6164c4f08955085214d45b58647149229a42e582eb24e612ec5bc483b85fe17a44aa883b153636762148535018a505c0f787049077052c03b86e3094613f48ea824721a9164e2c982e71c8a191c0fd8e6706022df441d82f5168e0cc46ce4e458b26399c17a8e4b27b5164e0ac85931c0a398c9ed859316fa399c19882ef1c8a0af408091409c8b292453485690ade399c1988077026a04ec2518b4690771a1c9ed4593949229a4198883b1c8a191c19985931535191e4878a5127b6191c5be8e6b1cda298a323ca4914d20cc403b86470ade15a4067889b2495191e73c8a4914d20cc43234e79949229a4733833100ee4f7c349856f0ad2033c41f4beb90760c043eec0770ade15a43ee8bea9077191c41d4593840a29245348e67066201dc2ab856f0ad24f6c5f5857d0a52164c1748b4727022342736ca4914d236d425d89969cd72df4487853525ae286a733cb0514620ccc57d4e4b9c962d1a731ca4914d23986198864c9c9739145be947912b139165248a6906621df45248a690c2e1864582833100ee0c0471bc8d121e9387e05091d69493387c5248a509c3f0ce4a234e1988a61aa422a4889911211a2708c1e303e205f2707c30917fd228631488a105c5383627c90e080d301a48b74e09a132042a0f6c1f700b2004c0f681bf083d1ace042906b0d66431493d80af066e497a680cdd91a023fc24f2c60f066e44aa472c207215d17362ee89e520b651fa264d15121d1081e13988e50992081c12291fd254e15cc4b484b301f215a42b78557069601dc0218ba705ad1326139834b12a5081e139834b00ee228c2b785690ae612cc07c825117d608c49538969086e155c47284c90cfa04bc43d82070b9a4e640f991ad01fd13261a588a3096603e41288d310a4a1322259c4b3215d228e1a588a30c99191e03b86930a6e14e43234947928e2e2a451c8a3016e04b447248a391460d2c2b787dd8a6e1f72451c34b0ae6316407c93b504e615cc1a58c5901f2302c28c851b254e25a42b4856f0aae01dc82d8c99049e228c10782d6896718d425945f38d1617ca702c95915562e3c5c68d5713cd1d063a090589c0714d407f4e01806e4a848654df1a4fe474492f488f98be223c3389287082936ee0e6924d240d36d62148d449b470c0ca2e4d89886212e26c2c42d2629357e50787f284431a0c6af82209ad71e140ed914a9abf076c8cf4d57818a15f44a14d4797ae36c26a2c20300ea1a2c177920d22a91dbe3b791329a67031c3ec83ff0d75096e2a2825a8e231c447f5464394e6190a652c4f9194934ae37587a10b8249942d08f6e9a4b3e3493a8ecc9a2b0ba45754a75a4e229d2650c17f0426))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ec1248c7d070e1d2437787a918d50ef663382d51a6a00fc18ac3151a5d0de61698379007e307a1dad0e318ad0c5627b831486f334d427b82d305aa30e461a83158e821242048c09301220c5218bc7a918ad0c463a683b485a70de469a82d505a60c5c2508310876f06c440287a886f30edc69a8379007213c482c87430eee12443a386ef224e31aa1dbc3791a6a0edc3a883bd07b2102c080844888170edc3a883bd07b2102c2288c3e877b102c3a883791a6a11441de8c3b094231221decd3506f20edc3a8840b08a21124691837905aa34d424f863709221dec3bb86ef0f3a1ea46008c4b1a821d9c50183bc8893317467c8c3f092214243d4440b876e0de469a840b19de10ec3b28775092233e2205c751093e126c1ec8b770892102c5d7846b08d207a48fd478989fe146c29d440b96ee102c91186611675102e16a8a0306f234d41ec849f176618dc205444987b22eb41ec8b7708921e22205cd19081631aa224c46b089211a23c4c49d09362ed23b3c44117651d461bc8d3518ae3334250c49121461dea1dbcd3506f2128468187510eee12441db8ccc877b127424f849b287a2eba1dbc4a11a061d443bb84910ece10ec68c8c6b0942340c3aa86ef0f52114462443878942127c1c3437985aa34ba18acc81077a32fa16ac2731a6a0b54138826b04e634d418a83790a020e04354802b076e308489a896518510ede1db8c4b18a231ac62e83bd21264bba1dbcd35076e29222a6c6ed0ef212521dbcd35076e32c461f8789036a20121dbc4a1093a021c1db87550d721bbc97787a91d1d0de6135837918ae309401b8a0886f309ac1388aef06f215340da927522692bbe61a8aef18d50c5613882731a6a0c54691827104d60de42a681b518611536656927518a10de61bc8cad184631fc27b8cae86f3127424d863b092a1dec3bb86ef0e860de460f918918ad0de6a1a8c7918490c561398d3506f2127424d850107021aa40158315196a2f3418b863b092a0c443c485098dde1dea18ac501070200542a684372872158a16ac26b04e2142416a8315062232d401b94350dda1adc8d883168a1309c413583db07ca1424577927518492bbe01b92751411292667c8965192528266408cbf12cb25943c44509983e315c6258c5118d613dc04281b50a1125fe34b859e92cb429c1de48e793d610da462c0751d4e468c0b2483f8c1e2dba24ccfd91efa3d7a07dc49918e50196032823d01f5208631b81b68e7b1064202470fa2fa104a332c20927dd044e008807b00f22082046c113049602320e1c011080e017c4104113824625943878149022504860908965029243b410783470226070a046d3e70022083c89281230cca12c4331817f02fa01040a48b4d08b636245e3808c82d701d410187830f0a1b3c833816b03b63a9a293c57b083645fa28fc4f522c2414a172c4bb18c20b92283c22d14110e4e4c3890112fe4a8c4ae42e58ae6004428f837d22221a54322861d06f620546458619047e141c126869500220dec1be91111916191430e8815047e1934953852704ce09bc172852f1b3d0c660c5831885cb0b9491e8c431a2e054c1e183928a0f2e9c16f80210a0d147e8ed851f049a15cc1989111249221ec57a85290d2a0dec0088815254e266c54386af082e10b40f088a915de2d9c5b9451f8d2a15cc322861923b609bc133837b00224a9c31588e70e7a147c183473d802220fc57a887b14921cf44628de91c2a389c714803b0a6a22b2462c8c51f4206c47454a49931e29244848db51475231639e91650a8a2312473c6950c8a18641bd8011254e18ac02583d103ee1144902851f150e239c1838af510f610b41ec8f931a5a388c1c980372556320a6a8c24521aa01f22dfce0b1aa23b62005c00b0b7d025e0058096812b002c04a48898016222207dc00b01f5235e00588d686b3002c1ac4d0f8016343a664c00b199131ce0058c729777002c5dd40f3801603ca449c00b1125003e005800e8adb002c2b6455d80161572283c00b0a0d023e005808e89db002c27644a9801612a2253c00b094d129600584a48867002c219441f8016107a1f5c00b07d507e600581f89d53123c1008fe321ae0792753c203235d3a6600b8131264131b69df8535084a31b2749c1fd03fe256268acd1516092086005820f10413a46005817f00f603ca3f3c2130fcd258e214841b12c53a362ed92109d130d1c4a947fb8ff64e0c46d4e8585f6351a73cc301067e4ca21e9c40107a52d768068a7c94a7031c0628a1d16ba294a395c03b0e5539b61a785628a5f012c297417980f205e2735c9cd0672263a57bca2b15d20ce457b47db891a18340c681ff0e721b5c397946b037645ac23d80eb0fb5398e1a291aa8f2f0d5c3cb4dbd801636f46044d2d9a5a3b3272dc07900f61c5a72ccc531f8517be2f78eae93ff021c2a191e6828318dc0a0496186d6021c9754399873225844ff499b83f64d444cd4e3580f201ec0144e2583524f3227dc4fb007e414c37687451de537ee05e83f6881f317c20748e78aea239a6fccdfb1d2637e40da8eb2995f02142844109a25e04223cac3550b961e525e2c637178917b6275858d0bda32bc2b04dfb9bf606cc0d78e589bf738d40d88fd69b373f5482286392085365e0d78d969a6334c47184d979cb218e472d4d699f9a3f447e98fb909e2) (ReplayFast.packedGroup 6 0x5c354899b05724c84142886b026a38141c9854b22ae1cc439084bd06322a6a2a5cae5144a1c44552439386a2266c3218393018a12949fb87390d8207742a5818b16f5152e753899c894b1a2c3428bf287c713fc83986a90702005421b843101260f8c01586e306622c047318c5287c7093427f90730d520e0400a84370862024c00c87e71336105c131c5290339024e29d84d7012649741ea81eb14d1067658e8b050c8629fa015c24d04c6067427f86a91d5e0e043a8802b002e2db437184370bd249242ee8e99054e39a49318e80833b13fc1c0875125161aa40ce826316da1294371817f0b86005c21b92490bba3a6415382471d9a0f8c4dc419d84c6067427f83810ea2005c9458b6d094a1b8c2f484372492177474c82a71b221a8c6ec419d84c61d9427f826b070200643a8881d00562db42528c130dc6152c13884370bd2498c63480f124921a5c2ee81a3033a1cf47b2476589fe0e0400c801504c612947cf8271086e058463487e7137d1d4660c85d719aa10da363c7cf0d8e1ed23a6c1b50979197601d92ce8c8f11cc85944c18436479a0e8c65d0c8d000e0019073177e1d0c1808049002209543a3400384de000a031c8f10852074a001c4ff000619c4331934706021802001c077049e13fc8488049016a000c3f889750a76306428d85190a2e181c126804920e6106413484b70cbe2162001c4ff0c6a01dc1278003177e41cc3a8853b0bd20c0415e845128ba074403182690aaa13942ce84c10e9a49840188dcc89831f8426047518a3218d40019073117640943a6c0e711b11d267e386371f85130626087b51176236437780e71c1a37323a3c40d0822018c0a88c5e8e8713fc5d191730a751d065008b9517ba4a8c5e7472784de0aea001c003049a4a22001c451177e093c3a08dd10c6a37946e28ddf1af211d427a87270006509c5fc87548e4f13d495590530c7a1b943938da68e832efc22886351dfe00c481d90352082406427a92ab20a618f43728fd30e4f1d8c97982b11ef1042635b86c90362042218dc18b03ba1c9c18d470f86aa0d441a98b4487e3082c1f846dd818a038489b91cc8d570ce4422434f806a4a62131c271069d00e600884cd09ae20ea019c039006600fc6a440bb817612f2005c4dd03d207c43c7800b04c60cb234fd1f7047e2de232ec9cf05de332a323ca7716e917fe81586392059153642689a52525148e09e820300ea191a25ec54d14a2148c345890f04120d9439a87b9097a297c3098a648a9b2944173852305d6290c5188a65121e148c50d84290a6a082406287050c8608c419894570b2512f62918a510a9a0bbc25e89968a9b148c2a68a6314a22f649ee454d94a2148c2a689970bfe2992316c8ab21e9148e528862d14ca243c4188835246e015419885230b25191e20e8d328c5b29945338a63121e18b4a12899700ea10a4528868f05ce45540628a1a8c5b286ca12899700ea10a4528868f018a505c8aa852905d2311c52145ff9b6a243a25ec90f097a299c2a682eb14c6290c51884270bce224432393b08a9b1534336812914611536532890f05ce1fcc39b87a71662286a25eca65284a0c1453184bd0f161cec487868f27ee164c1988831106a148e35f8a1a897b243c53185db21ca469c92584bc8a43077ca374233961e08cc4e445098fe225e227bc3d9082913b622984ed14d51286290838f13aa00a224fc33112a5127602c84148283409477790211b8e40740a0902688bf358c387417b824605ea086c0312781019622f810c80c30184032449b9aa636fc6b98dd70136374a24ac2130db512469768bec89073b347cc8f9d1c46026c7c9429b886a0fca112c225053511ae8349404840f09cc6bf820688d3148c99281c702250246048879688c7024434f444981221e5221dc0910c590c4e04883128867024483f442f81222ca2205c09121150ef60489458876b024492c439d81222cd20eec09103b90e1e04886aa86f3024436e43418122197218bc0910fa10c5604887cc85c302443c941c58d5a0b820bdc977041e05ec0e281eb02250c4602d920485ab093c46342d38bfe43d42ee8341054d070e28c81d113ad010600882d300821e64231808d038610ba169c05f17d90b0e008881084930ba4a4540e39676198432f84828127066c92e409185a630c404982c301220f9c16a8d35093a126c1888c451a5e348ca18863719ea09246088cbb01c6319a124c2c301222ddc1244311858602448398d2881c706a42a687a881270b0c04883e703da41cc16a8d35012630440718d4318e210ec3b486ef21c5038e04882c307ce07b460880e304930e9467040e381220b0c16a8d3516ee33d469194311a5d024e0488451058602441f381ed20e60b5469a8c0d1a3a346c1d28cdd16ee50b2048c093012200cc16a8d35062a348a049c2d3184a0b0c69a82d519a63334a188cbf0c6e127424d8093092a06a465c845a812734d416a8cd301221dec37783b48123004416182d305aa34d424e849b012630946698ccd180a18dca188cbf07ba32ec0d48091092a30f43bd86ef062d024624e849b035206f40df8495083e1dcc8438763012210ec0718cc481270de400882c305aa0ef469e8c1704923124635803f062233e40498cb9037a06fc08d843284930b5469e82c31a6a00f41888cf901260f745f48ce7073a)) (q (ReplayFast.packedGroup 6 0x72c20847978f2e1404138827309661aa425e8a8712d22f323cbc5012742158c13882730d52072c25e8bcd081a507c4b4479589f213d48194793929610944a64777884e2e6a3bac0c50ecf4b5ca0285290ece1dfa3b4c0c504121a3c9fb86430e6214a43b3d0d9233a09423b2c57d0d761b0486c87ab29120a0a3aacb0f186627223a8c809161d1d1e12993068e87302c13a46fb83fa28ba377ca7d272e21ea32bc36322ae1292328cb8d085225622a8c267039114760ff82091211142668a89be89230f0421b44878ae61842241c311090e0c442418d72890f00c401b8d52890700b47034033806633446b6802d1bfd0fae04b88da83731a4c0dc83ea8623092ca05416f82de0c42238c011086a120c21b44458ee22a02204c209081110465e684bc881b258c5d5841d12d508b61b5822c82d7109c0b5923488131a14243921880531e3c0148c5f071611c420a434f84960d3c2068411081248121a7c411081a093c429834f03da0f846b4434f869e093c2068451003610444298275088a49345ff8550888b09d49348d68881301dc03c881111ae102413a440d849e18ba201c40d081e03dc5e5434f869e36ac2018509025205dc1114403869e4a2c2678403088a12440f68bed182a47f424e88e707a912461a7840308221424228928b099e011403e91fd093a0f549268b00869f011422283e708060f6424e807d07f21044248851d069e3f4228ec44507ce38c21a7c3e707b20fe40ac841100ee09d446b8e8f006a042437691271da25034208807704ea235c7478cf7069d12467eb8e331f76340c3aa86ef224e3b5a201c491088a100c41184111f9a3f447188fb901363b52248c445080613fc991837b09ce198c3388411008a092c21b8853221201f469f89fb0df63e1c7c48f85184e3e02222c0770cae1114248837b0ca112460228bb1103e206424884550896110c62f8dfc89232ec440c867108a22f2c24880f70a3a2d3a222c65700ee1114328c1ed0a11111602283e110321944206889908aa111407c929c892343c424846a383c6413232bc65709fe0dec208864d1f9a3f4c7e88c6317891a2e15e8a708caf01dc32b8509020e093c4f68a46820f01e40834657808a0e0420883f28a13093c125862e8823011403b8501104e18d45d48509103209ac125807d079e21f42088dfd266e207a284c24f175218d4413826b0a123f147db8ed31e7213bc2a38e2f1f86432c70086e5179a421c2288bfb1f7d1426127824b10a61422328c81908220394902462f857a088a2a9c87b13922c3c5aa8b2c8447214c111454b878231ba27bc7e90f510026386906f05822f4c00483d6893b017c24e44e9886a10dc1e184148907317c27b43e3891e11da1e7c0e51c2108b601684e913fd088e301887a8217341c2094107812e2042053c567292a2952020cf991a4a01041378f8304d23ccc1398f9d1d9a18f44b9879d0f42029c01d8e871f3e499c2288f96814f3b3402082691e6609cc7ce89730f3e1bbc85e4041804a042c02082671f0609ac7118f9b1d9a3e7427a8223006e029c6cc822d0dda1adc083805f079e01f40ac800d11ae3a1a1e7c0a71b32011469241079f363e3c1d08f9507c6430a006c1af289200340834041879e009402083e31a490f3e7118f3302163e6c1e782711f063b3401b822d0dda1adc24143cf9d9a042c7cd8f951e66388c1e78f9c8083029c6cc88271a49009601280a71b324a2c7c685530862093c01280a71b324a2c7c6854b07f2154c7cd90c308023e4c0208f9d04e609ac1388e231e663e0c96187c30eaa0c2435c8e250b25010601280a71b324a2c7c685531d9a150c31783b91a0601fc0208e228aa742a47ca454b807e3b32085d097014f042c0538f9b1d9a00c46928bbf0c6a3e4c7ce8f990a86147c31b8f9e83df1d1c3a1410b83de09c40538f9b0a963e5408583a91cda3e322a5ce23005a029c7cd81ef1d9a11947c68c790dda1adc1388f8304d63ccc7118483a3623e620f7cecd1c4600b40538f9b004a3e7427a8d25224e07bc3758f950f422f7c84483a31e663e4c7c782230aa61464272853b0b3a17a41338f9f1d9a13d46078f8288cb0f9400b41ef87c6005a085ce231d9a3e5406c8f930fda1adc37690e109f23e7a053c52900da4f440538f9d03de3c3c01283a50756120c7c78f8d1f26508441183f91c46340c016862f1d99029e85b80a71f2a03641358ecd27763cca053c0251d9a13bc23292b9104633a43768e231d0e1b2413582711e663e0c04281af014e01d408541ef8a5207ba241c3a507563e3c5bb8f8c87c70f641f3848287270f6400b403d807e20f2017c03d007600ba132ccbd0b25047e4f389fd023e27d20c7c2670aa905c6348818e805705b40158a4116ba276c96b90f880574ec40158a3903fa24fa0b6c935161e29f496b8b0c80574ec454186431671005e0158537086200ac21b869709fe0e0412686a90b3e00641f484dd002e48e422a81df0f96113a049c6930ba500ae21b802b07c6093427f86e307020054354816d04c900ae21883e3049a13fc29d8c190702005c354802b02e24c82015c24d09fe14ec21883e3005641cc13a833f0662228c1c08019002a1f9c35480930a2e30643718017082e14a434586510cae0ae4990828510d604d4702899b06c60e4c39b91490a951a2e19f83310702) (ReplayFast.packedGroup 6 0x26c77f42c19c863ff4802809b1dd108662ee924883cf160c77d414180ea2042000c0011fd200160a080051f8218ec8104141800a3f2481681b70c6a006472783df036a404c04386f91ded001602581410a0218d41c0845107be08647e4902d1c9e407c80981b508ea125c3b9877b03ce1ae400292ee84330504025850107020f7c22886351f824084724901d202206d423a84970ee61de484387b317f612fc9e341d7869e23720a0cfc1204e152481281d7049e11440a041d789e24e8c9358eee836f1c642ff414189c2409a000cfe90002090c22880f5036e18d41228140836f392481388590c063bbc01b887b056221aa07ac5e90f124e8a004c4ff0a7500068138fe90002002410c8451019e219c8118f231ee23bbc81284eb0a1a40741b685a3204218dc0eb81b717c640443d780370ec61e347248c550a7a0f843234009856611440678867009603dc8118f231dde407481284eb0436143400480f50266348481081a91c9218dc0eb8037202237c47a8831d17fd03d6067902502ee371c01890210a6a1a72004c451203a168406782670abd00067f4886700020ac4337400184de3fa477788670012000401b8e211c26386c72682c101ea1bcc1eb40099ee213e482986e510ce408c7918009008121ae27c8d2b20a5157e8139021204a157c7a8486788a22166127827102811cae2a28c368beb18f4395435f86be1cd43dc85f490ab27244048a3a909b02145a18ee48ebb16c43ae90e48d4712dc35184b8908b005c6058a87182520f602f920508b51e5e3cb84348fbb1a0441c46ef817a12c2083d0c3049e0e7a059c83d0dde0d2413787dd002244440598417020e0fca059c04300f235440bb824f0c0601b443d80b3008120f6377834902ee093c30184bb086e25a447446ef8fba1932059c0b30ddd1f760bb824f0c0601e4021812304e215cc13587dd025221ec2c988528c031a4c300483b945e263c1748a2a906b077438482828f7f12dc25c866126d119961a382748cb7282c6b045b5818a196c33285b50e6117ce2e585f30f7e3072418c20903fe244a411c0c70af6434c8b8402f805e3992300c2550c0251740dc9110903b14e430148118416109c95b8d6b10cd0b4603a82d08433086410f8ec48efb13fc9f5434ba15e033c008880d06961df2406c6190c2e38da404c12328e1201621187d89007464c25e47ed9832174463747e9808a37523f2d29d0dfe224a3f0c81f1a0e2ee23ebc24f02fd11a609184688fa307343eb91f714b91f3e86b81ff0916321203ecc0923fa004403e860718be017ca2244a58eca12923e6c0c503fa3fac19c86fb8e721da436091ee8b6b436470f828087e3175c2da4025811a0092059c751272a15f429a80c51b3a0fc44ab80b30df50ff62bd868d07f91f2e8ba835a8f8723c40e984230731188e31184270852281a311c901084a23fa30fc61f0c4638da3dac18b0c1e10ca3cfd2f90081127603e849d08691d1e27a93ca854b10641524679865a2edc2a745d18a32302a24ac51718150e561268394887b220443d441f825e0d1c4f543598dfe327424a43079fd64c148b641bf8f82479414041bd8ba210f20cac3470329046604680b3017a2e2a059c08d01660d1c58640b38246072a03bc57d0e0e1e9c8748747276d011e02380bd086e0462023c119017a092c21892470166070403b81bf0246011c09791d306b219e41838c5f10a904660e081bf23a601dc0de879f083e04623cfc24d038201dc059835926ed1d263a48fc88f3b099c15e4799961e0cd457f44a98952342c120479788020fd2312c62510051296215944c82f305240bc410d8d1e129201fc03f0219009e01389d480730be401c466f8c0623a232cc33f10b1088621382208c3b10a46af45c780ee222a193c077064d162e14882dc887709bc5fb4351868e1b120c8c41b1019047e341923481e327e401289f70c3a03c44f389fd097a464c47b40f1804a23dc07889e713ee27e402a833112a626fa078c9e7004a27e430e89fd0d02028447b8c2d01e2461c4d540f1814203c430e89fd13f223dc01289f70c7a32544d540f1814200944fb89f91356064447b402591ee279c104866f0c3a27f44fc811f004a0d444fd85df116214d44d58643018a1c14198833501e10d464d589e70c3a27f492384bd0672047c47b82090cde27e432185290c050096012811f93ce19bc30e89fd13f20b9c3cb9247097a0ce41a8811f230226aa1a8c9e70c3a27f492384bd06721a5c33789f90b8e19643f292c4823f279c30e89fd05ce1e5c92384bd067223dc4fc87f30e620d4434083010f3210ec2c5811f076a0bec6dd8c6513c11e664f3861d13fa0b9c3cb9247097a0ce447b89f9041219bc32189aa8f2f23dc4fc89e70cde357c4fd466f93f210a447b461d8f2e26fc1a48beb13f623dc47284bd13ce27e430e89e10f3219ba30ec79d137e0d2430e94368f3b27ec4df834911ee1e5c47284bd1d26279c4fc89f718da015445893290b251e6639b87a713f22cc44d54797937e0d2411bc0cf0c9903c6118945713c102ee30180172876180c9548dab002e13fc4b4817f13be27dc4f389bf046e31a200cc797002e006406786028033033c3cb88270f3214041c08019002a328435480bb1cbe177a05dc2710a021aa43cb882301e202ea3ccc4370f2d1a7e34f92ac8823))) (q (q (ReplayFast.packedGroup 6 0x15ac01583eb047e4ce484e84eb0963033c0a883e50cdd0fae067802b04a10b0e2b280cf0aae0faa015c0b30ae615c42b58271019e0b0c12782450c0612c43f4868b04ae21ec0208e0300551fa60b789d30fa32bd402044b1858602cc067824f0c0615942b8856b04e2155c15e816f09460fae0208ca903a6153463a88608587033c13984b104e202cc2b9826b049e091403c83eb0fd210d441383db0fda116c22983cf05861f448b1840504451fb60678271247d1fa691f866e87d7033c13980b304e2105c0a8868b07de0fac53844ad8a6a12b20e3c271038d1f9e215947728090b5e2b980b3819e02cc4b48271086e1fa4301824f048e1f9c3f6864b019e155c2e682d68fdb221c72c47e784e210dc00c89691fd209cc3f347e9816610dc1388c1304e609ac3a18019191e02cc0678969086e304c139827104d61d0c337847500321fa409492048fd33fa402f84f2816710dc059456f912a388a2b4cf9926be40da059c0cf0ad215bc059869307d102ce00c80b3049e17444c140b38032323c2b78969019e09c433782bd0ad20064122816f0166274c4588e668e9b39247e0874d20411f9e74484bd24ea335c77847e1828227123ebc41717cd1f169a083bb092117be2f78e868eef1ddc4ae437986ae03141bc47b38af6106c5a447a9897603c201fc209122100f62be85b4805f00f401f802e817300ec23c4011802202e2079c01101e51e6e0088e348f2700443f0478f8022203230fc0110c3d1e260088a2c837300440dc43eb80220faa014c0110051152e008854a879f00441e7462d802218b2250c0110941002e008800a88bf004422f464b8022192a3bdc0111d2104ae008812a8ee700443f347498022396a3a3c01111811c5e00887168e330044447470b8022228237dc01111111be60088bca8de7004440a46b980222292353c01111c11a86008886889470044251444d8022113234fc0111a2119d600888988ccf004462f46598022343a2bac0110ae9195e00888a68c8f00445d34635802221ba314c01110e5181e008880087d300441f4460180221a82072c01101c917fe0088c968b5f00445a9436f80220dba2afc01111a514ee00888d089a7004426944f78022226a272c01111091386008887c86e300441b844db8022181a26bc0110f3512ce008878e89230044272447997fa25ca1bec1ff0cad01361be804c87670ecc236446186a614ea1cbc01109ae13741cb8bb909221052225d1d505c5081e10384b31bf503e60f788c709b603e42b18e490ff206d43e286f883df0f94424888d1dc207bc0428da28867033c128422d843608b2207cfc1075a3682201c209097d088e15b822283af075c9ec8fc481e701ec109807901e50dce01b802d1ae10d6e1338f54836f06dc3a440b983363a341b981e101710c5e0ff947a85fb082406286fb06c50b3ea2b823d00221fea03bc0a100ed0a76062831708661c2c16287c083df36e423083ab1fc1065e0d88e090f51060663c822728a200dc71f415181f235f4172801882671e4c213842916c503e607c837d003103e6138850104d603e420b9315030204cc12789ed048a0d3c1ad85af0cf104ce138850104d60e040a8841701f250ec98a856b0c6a158c00880cf032e07bc23c8c190f1204cc47082a52616260432c41ef8022018c33a930a832f033ca1085d104a1054620b80f90a020e04a1d93150c6a158c00880cf059e1fa43f6826b04a21494956916f06de18a499b40f992d215ac1be89750ac6004420b8501019e065c3f4881901f204cc2af8a57253a37f42018e10803b00740a88396832f14042b1896906fa25d40088417019e09c40cb8c6f081e112c201868a832f14042b1896906fa065c00881ef12d2158c067825104aa05d20f7c0cf0a4a4ab48b7806906de0a5414e8896832f105c4ba89690022033c3f682510d32065c8b780690d3e25d4008881f255a0a5453841979b9613840cb41818cce18d47448a7082eb004420b837d03de25d2099c1690a021aa41ef817514e2012c59f9379097212dc98581f70266078c33080271bf905d6067817482d305a42b9801882d305a41f2801882d318d406782b904e2072c0c0816914e22f344848a39041628fc51d8a71019e155c5178a130ed215f4202913d0e7e007a0b4c1810c6a09c40e580cf057205a45e68a3b121228bc135882b142610143b441698c6a072c2ab930b02d2250449a89091482246428e8d4d0afa338a0b4c1cb0aae10a400c8b41161e28ec4188a3d0d0a0ce46a68b3301b205a20c0c563019e0ae40c08a71262a1fa49854181819e0ae4127866e82eb09c415b4149829205d4301804b18b204a40c09425082e0044300820f0a5200aa0c0c129284a0ddc538800082930c1417e9425029210dc21a83d90bfe004430184ff08a203946638181168d05260a4804b008a05fa0a4d4250c06316427b825502921f5a27bc011004200745a642fd860a0bf407b804b284a11443018255198e13fc70c814908e2060628c87e48293012c1bb80110002093c4ba818102922262181c4f909ed0bf617e85ff060636a22ffd40b02fd160e27c87468abf0dec40d4139826e04e43534549817a05ea29dc18b03b913ce1bb88c689d745bc82a4345868a13ca270c0cf121512fe5398594892f14a45274475819e397a1b6c5370c050c7680c903b1cae) (ReplayFast.packedGroup 6 0x20cc7994235867e1f12111c0cf04e90526267814882d3001441388c302d201141bb8151000212dc3308e4b0036017c1b88ba90cbe12e40ef848526e50886198873c83ef0ce43ed41ef840623120f4c2690aa1071e1a9831a821300d4084400b83c2002a0dcca5305ed06ce0bc877a834718cc2f641a18366365a0aac0750441052626e854a821f07ac3a3410b849a023410781230a9210dc12590ed12e24ddc007817b177a4ddc0248bc6820f0d1c2c440f98d9613a2069c149001102ce21684b680570d5c16382c9106900160588005016609ac139856b0ae200ac2ba81a301a60dbc2219337020e0552069c02b04e602c407c84330166068c002826b0a4a507435c810707be034a07cc0b3016200ac0d185710ad609c4139826b000a033c15e80f90a2a146445486fb0c0207c422884e9130503e61b78743266e041c11a4005800a02c2053c42b08d6504a002c271019e029c15e81a101ee02cc2b5827304d600144a9923f042a03e42e885191992188429d40f984e2033c05382bd034203dc059802b034603e433385710f26042c12a8c1881f300ac4ba843513ae00041bb92750735029e01580b304e209cc13582d7000a033c128916f014e25d421a80d306ee158c0b4800121ba03e408741a382620132069c435118d029e0678271014e034c06a86570579029e067802b04a245bc059857104e21e4c085933d034248fc14a82c2807f525401f40058166033c135827304e215ac2b880b10056489400280a704a245bc0d181b903d2128c0e3847f0ce606820e3c1eb016619ac1928d0702d20fba0dcc61f0909068e05983df07b6231a053c0b30ad615c4002802b0a6e068499c860707be0efc1ed89d71305001605980b104d609c491285710ad6033c05385d1048e30649a382bd0832274c0f887d71a0e001467240a78056033c12880b3016215c42b580a70586128c4be8512814f02c401592fe807f159c01f80a68343033c0b9c271056e02c2083c1e922ba12ca07dc777085210944ad40c18182262420e8bda818310a420d897a8163041c05980fb09fa02c4067802b048e05cc9a385d1092a0b7c0d08d0701823274020879f087a4bec3b3880a834303ec0b985d10162041c05981690056260a0b4c37702a205a41f2800082e7033c1b6817301f613f408380cf28ba02cc12a81b904d6091c058828d0056155c26e83e904e219f41948a71034224fc4998941123224d44a2820d066a31320d0c0cf020e09cc2ab81a116822a1457f8b39161e2bcc06289e5049221520d0c0fb0a52155c2ca87ad0e7606845448a7b02ce29f20d0c55701f614a42ca87ab0d82033c0628ea70342101423489ba8343155c8d6857d01f614a42ca87a3019e3e0c3b48ae916262be416383b482e7041c1b780b2820f02c407d84fd020e033c92485d90bae0dbc0d0897f02e649c422d801b0ee6491c0fb4173816203ec27e8107019e49242ec85d706de05cc0d0c6a902d105ce07d8107019e49242ec824f0bae157c135869704e2086412a945d034605cc9238404820f03ec12380b1019e302c2e8849505be06846098845020e12ec57a41a18162033c07d8247092a0b7c12785d104d609c42b981a10d5e197c19481c7073e05cc57a864b0809071e0a8816907ca00120d0c0fb0162033c123849505be084c3e840fb84e202c4067822304d609cc07d80b3005629c4128866f00d207ba07dc0cf01f606840e3835904a207369569054838f09ac05880cf0446068403d808d00f20c9c25d84048343033c301804110f6033c0f993990eaa36746ab89bc81f702c4067815102d233a433740b18162073407d82a7054616b40e38247055228340d081e9096211b48b7824520a90aa61b981c7016203ec15384d9019e0aa410984a886e702c407d80cf054e071c123860300560a8c3e886ff0343134426c81a0838f02c407d82a709b2134413582a304e2171c0e381cd09d50aa605881cd254e13aa0e3c0b101f60a9c2d684d109ba136415181cd019e19640e392490426302c3f282510e92134413582710cf1071e05880fb054e0a8c26884d9019e00ac37f81a184e209ac2a740fb81ee36a4058c0cf06e602c41f582a901f6071c11f81a102a2140433793a1096a20ba0d0c37301620fac07d82110a3609c40d081c786e609c42d982a9047e157a07dc373237e14bc1b982a905b20fac0588a0d01f6033c1388c530c5d03ee0e380fa8a5f0dcc28d82a905b20fac058823f04e214bc50685b38c2e50da297c271190e157c647905526da10c420380fb18a5146e12282a987d60dcc06780b1055214bc33082e322f6054c12892051186116a154c3eb0a36283406783730162077c0f081e305c619a41288dbd055209ac138832c8a5f1abc1b9451b86e646fc06781e105c617842f2855e87d70dcc06783eb167e4c543df84eb0b66144e11f836e89d7114c297845487d7033c1f283db085a351c63b40b1819e08640678c0b092a1b8c28d82e303c202c48df94608163302c067851b0f7e1744058846507b631da1b9c273005602cc067826b04e215ac2b885730c520fac29482470fee47dc8bd81e903c207c45dd84eb04aa51740858d07065a25d47248373019e010477790271b8e3c8c7ff8fc102da13e478f8513196626ea275c0b30ae2033c2ab80410fae1d5465381f30aca31d21f5c0b30ae2)) (q (ReplayFast.packedGroup 6 0x400c5c781a50c4e12141d88309174a227c0df8a59113a4e7c10e82bf1b7508764af81fd17421a0455b80c5015228f45c984230b62208c36e93f127ae1d843ab8ceb0d861e8c37a80df282a41ac93d41bf92be2e841298ab721d21c243af85b1172628f4054418983a615f447880c506ae062435d86c121b21eac141859905c20b1c2f58b56831323c40628ea6805715f4062835700560a72052c9911336074c2be88f1018a0d5c17387cd13e2274440b8813037e172c2318189085e419c383855901be0384052814c837f074c2be88f106ae27c44e885cb053904fe41c89a1268901c6038889f116101c60318af503a615342be88f1018a0b9c4cd89911162400c09f828104a622fc03880a1058a06344658b9917de0ce492b413f933615f4062870921b21b043d18ea701c22d240368b590ed227c2038c8f113220c9405180a51162400c4cd806315ea0cfc18481d30a9a15f406283570c4209d42ab826b06de10b42828399064e1eac3d186c10ebe43644029197239a0a04141807106d2151c875821d029a1bf40df838720ea04fc11d432783a615f42cb93b70fb90c9645890031322266c031830903a615342be88f1018a2bd406f8e490d7610b486c875707320a048e6825321d622fc38082c50ea6063494d42c58afa03141ab839d01be1aec36090d90f560a0c5a482c516c22d5c2d48b6886370fb426983f684e717bc755426b85be02c4067800504e212e459f84b703be197c15b827304d60cb418d87bf052a144c3a6431b856e4a3c22942df8162033c138837700020af2117c6a5045d00ee31b803b0d8e131c28f42dd8c7a18ec82041d79b36075c31d863d208d0b5e17780f085930ab43a742c3a17e44541429392824b05fc09284e4855318b45cf40138026006c03c84e480ef01dc8a3429b885a2cfa147c429084a261211ccedf074e3bea0f5c1c30ef9079631c8fce830f12e446484b6830b18dc3e484c7194905de06b934882db08448fc416589ae0b7209ccdc50c6e3702093c0e311f504664d48119143103ce2ba837081cb06c401a927e813316142aa400f825203cc04c82130272045c093910901c63624331800f01ca0f341218788827312ec09c8101011a12f449b8b1d10f62c8458c8687031a12340548c53152904e618280f38976023425e809906b204a47ee94250152314c1be87350f722c7458b887b15d602fe175861281330264253817704260f3c6c4409982ee07ac07980990e9202fc0468129016209d425d834c801f442432f800f02724c541e984850d4201ec8764139801e442432f9315024e0f4c350400fa212197c0468213237e004c00d805f001e13942ff81a50b264c541e9847f08a204a41a6824d26d902a609c80a902b2381209cc0730f52029e5c88011171a02a45c780a7170e194433f85c91a3e2d243d287a30f720ed43098b6b05ce0cfc91f8e04821714dc2ec8604815301cca128959046e2e440538b8701e2080c09e8b8d0ca222f40548b4b06aa175455580c50afa3a9c35e86bb0d9e43641c382e1076a465487481850c122dac2848253273d02a603982fb0431029e0398959014e042c054823705f603c445e8aab171a194421f80c5049e1d94753410b814e179c4ac8b8f1c0a43543288231155603143828b8c814f2e3432880a700e612ec11b8e04814f029c2ed807326860042053c073171e029c5a585cb117a2e44555857d06aa183429a840a814f038c5c4407382162aaa037c57d018a0d5c10593170fce31d496b80a70efe1e2c037807321b243a43e08545010a04e4537814d0dbd04e61de838719d604e437b414d818a0532085c10b171a25640628b8b01e201d43f3414d8316061c0df410b886e251c5c58b8d155615f44ac80c504161f9c96b93bf07562e3c7f483050175036e06287e68023036c5868935002228bc0fe8b0f03ca15ec21180c702da2c4c24784212721036e0f28b0f0af624d406380db162612ec4de82370585036e49a8011145e07f458781e5018e042c2468b0b01c62c24877875b029a1b3c43d9425137a01d409e80db03620592085c93503ca042c584814d10f6509429189bc829b079458783751611042e0f28b0f126a004451780e316160634085887b047226f49299109029a0e0c330846d191a10e43b7875884732c3c1478934821724d40088a2f03fa2c3c0f28423284a48e44de81e100ea50041c191ec80232c140859247161a0aa449a81e5161e0a6c11c801119462c2214dc10b248e2c3449a81e507f202c4587875d076202f414d410b821626f40f28b0f0af624d406382c3928621ea154d2a702d90a9e1a1873e83cb2c1c1548b0f046e0a9c085942503c90a9e153869701662c12153c935137a01d415342a9960e21ec587893514fa15f46ab89bd021628bc0fe93bf161a3614582410b811a048c08582a900da05fa154c935054f2c3458787e7018a29f2147cd5714f905b658782a710f614d40b641e594fa28bc586893508562c4c7f187850f4e419c24780c508ee2cc4753806d10f626f418287668187123c87287810f621b543bf87210f1610ac341835324aa42fc0c581e50c1e1ca405186410b460a3c1bc80c3070d08de11b82a68187030c42642a781621a4c88894090bfa185c30c853a846f0d240abc2370d261e3c324403d8d1e00f2005c157001506ce70881b28547) (ReplayFast.packedGroup 6 0xd2c4a28027014205340b39423227a4b74056877f0ab21ac486c908520de05ec00888ef00461f1c87d82e9050209fc06683d6805700440b38201003e0664015806f10f500ae00f8167033205343558945000a055c049833110be24f2013c01f02ce009c4848199005621ec100806fa8e62462015c01f004e2424015894502ce06640a686ab002100ae00f8027121206640a68167000a055c0498011066224f43e78bf4804f007c010834b128a00140138343126e02f46984027803e008449980110047007c1a589450332053464481668043066400f89190afa21ec0b38011041a4efa00fc01f002206640b380051cc2015200fc01102ce082c0cc801f23262a242be806f004206640b38011003e464c5448b210352082c34681cf09162cdca498b2f26a62cac02a8653080900860cc81670022007c8c98a89018a1a340a68cc11399007e00f80230041007e008816704160664346814d142628fc28793f70fe6314c202802b0c7a007c92d859b0f561d7c048402382ce082c0cc802305ce1bbc53f80270afa01be9df887a804700440cc814d02ce008c3e34021804200440cc814d234a059a010c02100de263a010c0c306620082061c01102ce01540cc402185ce004401081f31512268c19a82e914fe29ec53c80bd039617742e6905b025a046c69f84c520a20a84112824705a500860b3820b0332053401580c502ce0664346814d004233044dd402182ce066434680c30042177a061c16703321a340a68005017a072c08081bf017a072c09682e717a2194c0de82a7244a0ec41e392450d5a094c9eb823d0b9a33b2016c02d02060a7a037c199029a059c414882500de284a048c3b1077e067a011c17b017a008c21d93aa805b43943c086d50416030c08291148057508c3bf90d90f0e1e2c2be913d25ba1a3464a847721d21f040168c2f061a0c3c1bc8091005605742f582f120da33aa0e7c167040206640a69423035200448a786ab0662055c520888310fe1afc581419b8a5615e496f419994e200440e789c902ce07645a086ab147606648a987390f0e066a0ccc3310f3206649f141d983b2073c4e481670d222504105800527620cc42e7877f0f0a1e2c86c90670e760d94173875102962a148a38771014201b440486770dfe250454280c52482094c13e8231089507660e789c902ce07648a987390f0e066c11b8b4083372504105923b1fc62ccc51d8b1d033613520ecc33102ae2d0419c8799016e28ea0e7c1670d22250454280c5198106fe3f08166837b066c0e5848108a20fd20cfc909147616c45194167833e0b9c0b3893f167205340cf82e7037a336c54180c50afa052c43d801104124764598853512ae1e8c321806d21b20cc419589db0dfe46e20dec93f0022082459c814d037a161c2948643150506f6198815713b602dc686419f837a2ce40a6893f00221a3c0cf9154837b010459c814d127e01d44e3830510f6004429a82090379059e0b389c6837b24346d24167927e004459c868f029a059c5788249033f03145414167950624fc59c814d0022351443d823700ea080c2be8771028e1c7483382310e6e51fc8ab81e113b6480457e414d94e20534a21887a829b10a4538814d12764de447792a3002105362148a71082e005c4a285e9262a038c0089399167e24f425b84b9121219840f083b2828f00443478021284a009e0088b1b1642464c2878167097a02dc57d4021818a03c4010896919822c6a010c0110d1e005c07880c508523a9c833873727ee491c62940198ffa115200bc01701622a1c01080170d2a0d242188019287223346b38d6f0d5e13b40f08d04802f1a5432286170c32005c29d8b64802f1a5435781e303c22a1c0a386450c2e186432693df1cc6322c88885d3004212ec953826f04ce05340138a6b002e067c20089ed04a2073c16484ea804f1a5435781e303c2077c54384bb254e266c32683312222008420b846f07120e2c01384010de6027c58f837f04c6140a0a6c243029a06f4237838b112e09020ded16f033f10541ea85fb07a211520a6c4cd0bc6149470c85fb0829051e0108431150d0086543869505ca10b40a680210ae6476c1378146829b0b9422d91db150e10b417284bb0d2a4a9c2b98349269a0f440a3410f983a4ee45e140a3891a18541a98eeb08fa16842e087af210a1d8c2bb878d0f6e46dc536872301d606f418a407383fa2e944af8ba1037e2e74215807314b23f8c3c287a70efe1c8486c848f0d1a22e445a8ab70afa031423b8c9505060a0492d80a9005a028c02885450ab605340878b750dce19541da410f83fa2e940df8b9d00e62964247895f1742194c2cd8b9307621d72039c1bf00e6066c5d081bf173a1a344af8bd1043a2e4c32983bf22ce45e40cf86690cd610e4220810f082a2e5c1c1916f246a1e0c3b681d908ba2d5c09e828713e108760cd81bf173a257c5d0821d090211046518b96843b2e844af81bf173a0ec41fe41fd83fa318400841fd837e01ca0eac00527bd06fe5c781a5834a27c451e8b93037e148c4af41a5974228f45c9857b12be023452c81fd03aa2e9434080c7034a2dd40c5860f01c644245cb865f122e47d45ab82f90ee507565d08a3d1726257c0ea83b10b621d843618b930976257c0638ba108463a9c4f841d58ae607541729464837f038c5cb41a5971e)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa014d43b20e60e4c27f923903c6077c04f8697049a09841f4402388ca0e4c27f824d086a008c01380650096114408e86f908e21df4a2e83f1031e14ea011c435072613fc123824d00461df40048a69268e03e428b81f101aa0b8c23784cb0051008e21a800f08ca0e4c27f8247049a14dca2e8255004603e420a81f101aa1fdc0ce80298cae1152011d073086a120c12684650c22517429b800f072613fc0bd819d08fe11540808129009603dc158812f042a002c664831f1125002e2f4945d07f2003c65b859f0052002c33e807f0922167414c814d1daa089c93086e51fb6008c7de419d88a2391404c9338833317a412682550a72091c12782bf072a51fc146821902f607c40a98005001e0a5429d8397086a25d45de88bb06ee1e54000822913be0646375871f05e201020bdc247049e0e54a3f806714e9059e344810d0bf22e720aed13b03ca17c20a6c2171496050417b40e18c9e03820a3c6710ce904b607f808b0041049e1268020820b3ed47d68e2d01363ec2081cfb91fa2026c71840ff8252003a075c987122a2614502942281c3001403783f681a30cfc00740cd8af641da061c347001d02c61a8800e812f0d24007402d83161a04215848f0059024e264940481230c74820408b85fe003a037c797086d019615b800e808f0a3c5f88427130d00e651e8ad080570f940a882de804f0ae40074023a10e33ea010c2bd001d007e078800f003e3184482401f91ea004c00f88fd11d607dc7f5401f801e008c3118021120a004c47588f51fd61cc486c88ed003e23cc45f8253239223e451e80f0803f0084482801311d623d47f58023120223b42be801f2886240a011c9010042241434088ed0afa11cc00988eb0fd61fbc01188ff001e23d44cd83391fd6460432187390e62156c2ac875f21b21c840788a3d11f203448e491cd04a6022c45f91c711e6182c1da85a50631008e0108905002623ac35588f48043004c4758017064223fc002861b120223b42be9409277e240a00fc73112021a041da85c9024d004e00783470d8a03c2008c04703820ada007c011002621ec00f9247001e1a3c010814d004600ac03a802727e64fdc39c86c10889009e01581590046009c009887b0042003c19c8a331082148c41d8e85007100ae00f801310f61a5c8848023001e008400f8017138239ac9f94023804600aa013c02b002621ec00f8017004e1f7c59540278042003c009887b003e005ca1289cd004e01d4347814d0412031c9f9852323da092459783831b622bda015c01310f6003c00f80170042051c53f4023803e004c3ef887a8027008c2f48021001e05346a28013138221041ba82e715ea351c4e140138056008c007801f011a004c010801f002e019442093f305d62bda032c065007214d4010814d0412007c576887110da28cc17585f306723fac67f8da50b6e16e431b87390ab215e407186e1219a2c943a98d03060d019601083750c3a0bac5764013803e0234007814d0056008429a80230412004c01c837514660ce43218a8080730084591880f146900ae01185e90042003c0a6801f002e2cac6a2884106ea27344aa8013165d008e2f48021001e0534104801f002e008c6a28535139a02340158b5d0afa505c6d2806d05ce0d644aa402b8046003c29a800f0042053400f80170412190c5444023801e1a3c010814d00464fdc39b87a71a8a14d459889a30042003c104814d00de0672011c3390042003c0a68209003e005c6a28535004602345ae857d282e369403682e705d60d6451540238672007c00b898f1376227c012400f8042007c00b8b41005621ec00789c900ea008c01c8b2d0aa61eec0328a3a807327240108075007228ec00f829b1639019600f801716821e6444f8b1c804700ac43d800f1392008403a80ff2616008a01cc9c901fe007c00b8b4106724c24119873901c604ec3978b3315e62e1421c909c801f00ac00f80b1042601940a582f90072004c596800f00de2c9c1c883850ee62d441ac9009012e023c160400f8296007c0078b5080df361400f401385f2084c84e8fdd1a8e225c00985af00f61c5c36d4065803e005c5a0808d14760ce40ac887b0d0a00841048af318561ce439986d70e5e1ec40378091165a038c599860d22da12340c68b8524161f54a3581bb01d6432401a806481230084104801f002e2d0419c8c2b0e721b0439a876d231e253c1d08771150901be00f80171682023451d802104120ce46158739150a330c3af801f074a0eb48cb8b271b0a2c72015c01f284a007c00b8b41004e28ec19c8021139201d43428209150a03149fb87390d82510c0704027a48e007a011c021003e005c5a0884f164d008649b8023003e491c0104023803e00840088023040a005c5208941128a1a041b187390ebe1cd43b6890900561a5c0598027127224c40c88529188d00ae173801f0042004400b8945248e242498487390ebe1cd43b682fb126224dc013c021003e1a5c4a0814d016648e449c81e1232224eca008383232e2462011c021003e509447740218042004428e801f002e290443d8941029a14d432189188043007c046939911de004443d8941029a283c6ed401f8042009c00f802b121206640a681670696251448c802300224ec431e8c748047008c013c167041a0042011c199003e00ac48489190afa) (ReplayFast.packedGroup 6 0x2a4c17c80a5014e2b741ac80dd152618ac05280a715ba01e403d91090cc2354206ec0a515c60bac00782ff00810296a1280a4816f0c1408a82a90f360492052c62b016e289449580a515b902de05b808d00522b72065c92b0196289406e801715ca3fac39a86cf28762b8c98a89b301de0bbc549800f05ea010206ec0dd15ca318400740dd95ba24ac06580a51449032e10380bd167e001456e83f700520ddc1a18257084e000202ad315147a36d44d7402d82361a1418b87370f4e1ce43af8711043e1cc4307921b066a105c216802d0fea248c2bd80cd0a4e0ed429685310ab216943c8870320d645c40658258805b046c19a93f3085a105c08d860f2436094c3888285005a1a5c0078301011220744bf945d06da095401383e906de04741e28554805b214408d8685062e1cdc3d387390d82183c90d8711066a2b446da8535169226b42018579001e084c97f81290ab601b44e580dd151e0a243e94029814e046c0148ab9005a28a402a8331022e003a02ac0291572454c39c87870de22b92016cae5125e0ccc02a4029814e046c09a80291256215c42d8a25084e1602014c567023600a4215812d108e212c50c8337005a123c7f189a9001e1dfc3c083050e421b541614029923e00a44834135826a05260588920826b04d40588ac2826b046c09680b1015104b62158c88822f0c049da40a7814e045a08dc11b154e2a9409680a7154604d450b808d134e24746da8a98826b2474552812d15522a6454d8339026a046c55380a71546050c5508a3d27e62a720a1cfeb0e721cbc36b833928d607d45c24135825a2aa42468aa102362a9c0538aa301c62a7c54d8a3d153a0dd4552412d82362a9c00b8aa301a602e40074123868e4ed208dc11b154608dc554800f0246269c552891d032a04b2091c91d154a046c5518123025b285c8c98a988247046c0078aa51546247454c817100aa028424f411b802e2aa408d9247142d046e54c8aa5123a0ce454d93f30fbe2a7208bc01315cd014e0698053066204b2029cab700a6015457140d3822629f406981138692005c083c0050c99034e06989b50d22014c0f9816a81a7003c06986d918c203c2069c42700a502e605382ff27a9029e029801315722b9421586d9136e138c02a82e705d6003c54b80a71452048c70880b8814f0cc419982cf1551014e0078013125e12ac0ea4013802624b4490891f00a6007c17784af0162241a029c0131242003c0298107120d014e009891f0053123c19c8029229d004e0098053014e152456240a7802626d455b8ae300a6138c02a82e71866153419a9485154d004e069801313662ad417781548027034c105801303e631b2009c01300a618ac1a880a6802710ac06980530db2004a069c053032a003a05cc123041e052c08993ec80a7014c5138a250856286436c898d27ba0bac02a800f142a0cc4094931a80a7014c55a80a5884e1aaa029c48f085643948c9877f0f02212c55b87210f62066c0298a99001e0cfc29a84ad02ba17c400186391a6d014e24786830c1e0cdc754872913ca42fc320863f14c100a6212892a8047000c65c80650aaa4d8a00ec01f054621d413d85c2801327c44cf8a110e22278a003cf731f9a40ec81c81431ead000e004824d04aa5174003802109fe000c34b943b07d20e4c232818e8007001c127824d001e000c6f38021067e002400c8255000e093c2f48247057e51fc8fb81f102a649c400e88bb082625d44ef8191044d00761c992268013001c1268021049e09bc13880410012395441b90411dfa3ab40cb90388013001c1268021049e09bc013828504ce1df4004801d0b86381c45d83931dda1ad477c401d849a001c127802104de379c013828504ce14a40118d831bb200746a94023849a01040038021049e09bc0bf877d02c2007c01180d90746390a011c24d049e001c010826f1bce009c14282670a52008c1c9831d00763d5c00e8e5080473d44724801d204d002612780071bce3abc7348e7d1aca00246f9401d89f2414c37686b70dca421405c88ad1ff649ec93f882d0c6642fc39287a724a1002627c90530dd2431437686b70dca421423c827b24f649fc6008176800f091c1bb801d00460934014800700021efc98a86a30f860102003c0ff00524aa421690730726105c00b84ff003a008c37180090a0a093460c804b0202093c2948041014a0afc3fb86470d4e04d40f8916304ce07a400381b9042e07bc17b40079b423b540298007044e1b94837823b1e2d029600b8af50a9a074c09f807103a204bc34082210c1e266c321802b83120292014c4ff003a008c1269347009600a423880f7023a045c90187d0805313fc00e80230dc609349a392a90096093c1bb800102ea25d41e1845f0c8e32a40204023849a00749548255090e008c0158029001d00ae954802b003a012c1bb80d3072611c431280f7023a046c1a6806481a700040a489748047095427f845100960ddc27b83e90a7649245b880f700d611c43f88000803b13fc228877d0386007437c92a900560934032945d07e214ec1e0818e803b1464069877d003a4aa401180bd00064d32011c51901a609343be817b00961a6c954802b04ea03f400784ff0efa4aa401582750a3200a4459802307e501ae238869e805311449548697016607ac91c81e103c6093c0148657048e)) (q (ReplayFast.packedGroup 6 0x4e8c03682f306c61ce43c386c10ee203aa016c02525ea016402d804f13da47f4604824f000a091401486030082160c15c82bd2512306c142833f069235ec10a81f9034e4e8c00480731e46142c6594029808201144ba80fb0c06011c17782eb0c4604cc03c90d501da051a012c0251812001412788c700be0c6a012c9dd0622091412780fb008e231ca4d813305d60102009c025015200940098029005a2abc01a85db2686003a01ac025002600a40168aaf01c62ac400b8ab9001e0d4450c848d156e26a455a891f085251e401c8a8b204210b46a3402981fe00a2016c025156a247c2148013005a26a403a813d00a61b3436886d30ed600d43a587bd155a10b4a1d8ab70a6a51e49198613075e2a2c21c81f306ee49d422c813100fa35c2029c20300ea4caa01ac0c707fd00b60128101005226a40168ab7006a00e6012891f156a51e454582f5001d00d601280a9006a00940168ab7156a247c01c8351143214d4214903716fe408c0d883e71ca500e60168101005207cc02040358006040422d402d820200940098a7d0602520c3018089004e000c22b9320805300940098029284a2ada014c025002612ac0ac8119002e2ae40148ab1091a2ad429a90370006116a014c025156a004c48f910901c6197c5578035147a47d45568773028a0be45454013805a004c06580a6802700b40128013046e00a419f8a7c8027004c0074035804a02a2009c02d006a00e434180250026040448f81411351004e016803500260c0415e4039805a00d4009800f060a48fa01ac025020e2ae2016cab3004b00b40078025006a0bfc01c93d5016d00e6012800f005a014c01a80b90072288c17f923f067e046c3888285294100e60078195006b009401a802d016626c2012c035001e023401c898d06a2009201cc035011a007c1048017136e00e4052868f1fd603c464d89ad085a015418383b1030d023601c8017001e029404682130252272c06680a3125e02fc54b40cd814a241c50a80bf85d61872051c0390426003c09489cb014a07fc19c80a3123614d44a740a383fe00e4109800f0252272c17f866d25fe01b40528feb0e6a1ce43dc86c1100a028c06680bf151903360ff80a5001e4bfc0368feb0e721b0440282ff0ee6034c88493150cbe10b48fa8aca81472af46c28ac88073005c01a802d136a2b9c0468a270672033201ac0350072005c052892f005a36d45734039805a042a01ac02d02b202cc05280ef040a02943478035007218340888feb067212340c683070b521ce420491b5152a0dac2a180a10e5e13c46da848d0c1a063423d81010672003c01680a50d1e217418180a319ee0cfc08d4111814a00d4007802d1b6a289c1a88ac48073029401a80391b6a044a01cc0a5006a00b401c8db515b100e601a80a51fd60814016868f1b6a326c01c81108227003c0168a27083e2b6201ac02d125a0bbc0528ddb0e721ccc39b86d70f621e9c0a48907006a1eec08b40358292241c19c802d125a0294347848d060e16a4a35920b006a1ecca074111805a02946da8ac4821702940ac80b301df014c6da8928819b005c01680a5125a289c5738ac5019a2b4451e8ad901a712340a140cd8d1e4fdc39b87a70e721d7c3608209084632343ec83a50199014e56f8053014d02de0538ae08167034c053402d805a044c007402d805a12ac00280b3068a02dc0778489091628a2077c02d095600140598345016e042c05281111452288440186530cf603bc6518a1e822300b4255800501660d1405b810b014a464c56d8ac70ca619ec0778ca315a9042e497848f120d02de01684ab000a02cc1a280a5084a02dc49786ab120d02de05b802d041a029421294230f161cec255800501660d1487387f306622d7473c8111142a288417486270e7e042c4c64111816639e4052802d095600141a29193152e2b6c17486270e7e26dc085cb9f052e1e6c0c940b7805a0834052842528461e0436a80b3095600141a2800f067e0c0401680a50d1e48fc15e8101016e05044db9193131902de4978cab120d02ce0168237005100b601680b301622b02059d247005b044410480b3014a003c180802d000a2b0451183391fd64fcc39c8731159a1b5c39082550c06517400180b7023646dc1618253091a22bc2298ad7088e14ea05bc00f06020cfc73c923f1d922a4417489b0805b02cc01684bd1fd61cc439083390d2e0c04044881d0216124408f91b702360eec19f8e7904be077c5468f31016e0ba4078411f8602042c40e849102220294059833927e62aec7f587390e5e10a4104825319e645b455f861f079602642ab8497097d00b6016811d86021a5c085881d046a077c91c402d814a0444059811b066a50ec216802d27e62872088c0b3014a24a4490800f248e241c08e801f0426044405b802c823b0c04a41891b05d2010208bc92501c6249a089c301024502ce11b80b3014a24bc5708ac727e61f7c56940b3814a0cc40ab892f15c21a5ca1289b7158e491c5ae8a290666046c73c8a9705d221040598ad281df029450e919315a50376527800e814b029457280cb8226003a052c00f014a28941a88ac2814b24ac7f587390f0e029408f8adc814b3fac39c86c1014a26cc495820901962b8c03a8ac3125650ec20b842d0fb22b3a065c0a5136624ac6a28ac3082e032a052c62b01ba) (ReplayFast.packedGroup 6 0xbd417f8301055e018422a8e890996018c947825f04ba01f400c804d06f62f04079838f2671018600e8e89055e0184031cbe50979018615780cf27be2ffc14b8299064602741d88253002601f40018019009a0dec1ec809326ee2c7c22a84a10ada0e34227869908e612ac0678061036e4f5c3a0406191ba033c06081d700c20eb42498dd280c337e40d086391d5d017603e805d02a209ac674847480bb010403e8019003a018c15e806d00ba018404692ff00e1023600c80a100264bfc05b406180fa007403182bd00da017402580030032094413a825d0d5a0184097805d011a084c038405d8006006412880130832136426e824100362c0402e918518c24f4c01f802a80db01f4001801d00c60af42c182290dd61e84025801904a20a4411e82db05b20714036808f00ba02d4228859310a63f4c2998fca811f00641ac801700060944009827517fe025410884510bee00fc6d08fcf074a0412036c04b00060064128823d038a029402e806d011d029602580030032094411e81c504ea0254097808d803201b697f821480c701f401ac0030c050076138807d00060ab400c82b106620cfc1a483470026180c0bf8041005609bc133806d055a0064158817f068e0d2419f807d0006160c11486e9218a1b9484386ed050a007401a8603001209cc2b781090ad100d6001801904a220cc41b8875006a35746009366806b50845bb83f90122340c6009014803b01f400182ad0032094416c823d05260ac40bf8603068e0d2419f82850972007403181df03c610a40468035178501b61568041055a0064158817f00fa000c301834706920cfc1288285008e018c21a843707b20fe403e8003055a0064128823f05b208f4158817f0c060d1c1a4833f0b0608a43729087050a0134988806d0c6a128c03f853d0772029400489990ad1029600c8de7106620dc43a82d1027211e2031c17f0006180c07a89df0011011e31180fb05de011a015c0630055023600c804d26222c7c1e484a280fb003c03e82af08b501f6007807d025e0232051c8f110c21dd40e9409381fa08d45f0407d801e01e491f809300fa029405180a700e20102049c07d0146004c04980a1008202de00c8ca911e221840e980c50d1a1292049c00500fa028c009807904ea094c02088f110c2024c0e940a780f23064152407d811a028c07b825500fa1a5c08e855c80fb02340518255014a14dca2e881d00f2004c00280b704d2008c03e8299055214ec4f488af014d01f6002818304521bac3d0807902ae17a403e40b7814600140c182290dd61e84052853700f2055c40e85e9002609d407e823500fb0a9403e859d0b8249d47d540b388922542053c97513b9029600c8251039a028e00780792652028c10c801906b2005c009803f11bd028e994801311be01f46308592811b01e4010407d8032293417b8775149501e622d80738562003a036c2db09b5016606280df0d0e1d92014c0291c8101160728f46805300ec71e40258032353c6b08db3076e36ba00cc00f003204a40148019008a092c012824500ab093c3018377008227b40b4920503da47f40b7928b025e133c029841700e6296c2c582b11601014e00086a30819013e0548035117a25b45e18b5f05f9011612580410052093c00c824b004a502c022812f082e07b40c086e520de004c902816f002e091403982bf14b6162c158804e808b0064902805f05a90096012801900520ddc021c43712d20002012c029049e00649028437004900a6122824b049e00640148417008a0c44021812f00e60102021c311008a005c00c920502de47f400982450496093c02182bf14b634fc13b858b056217941b7858304521b94837812f009f0064902804f24ea00fc7e7834f07ae3c42022c24f0496091401491fd181200649028311008a04bc009824b00da3184020813f03a623c443083e31321011621a800502de0914125804314b61c642c582b107ba0f0458040298032481402f816f09e600040208029002e180c03188c714b634fc2c582b10cc21f2c1a7402989e600640008029118d00661258018806b0b5c054401988b6006401a8213008a4a2c2688b10808b014c22d83e707b2006401a845b008a1e742708b5080a7006498a80358032116c1278c090026180c02a928b09a20af49908331006a014a02ac24f0032180c122804118b6015420b807323ee0162039c013002e01c401f802a80b3116c02a8019008a30248fe84db04ee198433486af03be4c0c42140558032116c4f687152512006462d899b049e180c009806d0082005c02a806303a604fc478899100e239242be86810f9a031401581ab12ae06945cb8b57107e245a02ac01900a709143df403f8dce0bdc5268d57042d00d620b8017117a02a4078804105de2f0c17e896c8057074c09f81d111e21a0430782fd0055009602f88c680334a2400c8969086e35ec00c80252516139c11486e520de306c15e803f06920cfc198802709a201044b48437049e0914009805302b2180c01a4053981227b415582bf00733ffc9d48f22804b006421b896913b9006622d8245004a0f642e282bd0f3a0cfc002804506f61c2c00c402d808a10d40368c0923fa127438c933d11e2218406d81d2804b00b40ac824f000a009412280290c0601040098583057a4a2460d8331069235ec01f803582ce))) (q (q (ReplayFast.packedGroup 6 0x39ba006c267000e006401790bd0dd243140064037803209b2006c0190cb63abc1d58e7b18023a6a003c003001e033c00e8019007600340038da1006e09a40088583029e08a437286eb0dd242143d090c500ee01740244077803a00646ca8dc325e2361a02ec14f0032368400e805d1a1201dc043405d803a00646e28d8d0e563602003c01d001e00ec0068003019e00c40038fcf010209a400885830a0e053c37286e9210a43140248f5f09320172024c01d00923dec822872b1eb9012631e8973211e3d3a003c007001e4ae43729085001a00ec067801d010209a40088fd1029e3ddc7ac92f1202d001e024800f001a020400e8011029e09a495c86e9218a13bc01d80cf000d01de1f382652865001e00e80070c7a25cc8478f4c809300ec006800f01020074008814f04d2337c17f899b00620124050837705ce0eb4603851f00020f9c05492a5097a11441b0844d0b521ce439b896700261b0403b4037801e007415d400d8076000c067801d003200346d080371b26378427a85bb0dd61e846208de2806f0064067803b001a0074a2886ed0dd61adc3968037261a35646ca8da11bba06d497782dd1b860cec184830b17fe361a01bc0cf0076003400794510dd2431437587a105ea0bfc18082e700fe020408080191b42020c01b807d0b1a023424d83d9010d023605480f1040a043c39a86cf02c6076c09d91551291021e00e80191b1e37244108dce810700dc2c7807c8103003c00e803b057501fe006801d0032352ca2886eb0f4235544108d5a80fb006411787e31bbd003601d8243001e033c00c8031001a089c37686b700fa000c72e8fcf20864bbc80d81b5015a02bc06c807f205e2ddc1ec84bd03962c54095407d8006003401d8fcf0062089c37587a10dd24314372906f04860b9c795903f09ea00c4855822f0c72130c263853f0a82483c03e85bc80c7033c3268031001e089c37490c50dca41bc17a830105ce075c2b09165098614fc2a08063205240c47938185241e01f6343844880c703642c880b31315003600692b90dda1adc018803b019e007403e8e551fa240e48d892ef1eb2018c80b407d819e3242006d2b90dd24314372906f0076090c06782e7001a020403e8031003a020c81d8f73045e18e429a8c9881074ae401886eb0e5a1bb435b80cf036a18f4057833b22ca01fc184853d160101f6326803100fa3f347e98f170152300434e8637035a485c4b74081a57238c437490c50dca13bc00e8e571c3a34c4847872b1c8e385c031c3d917a900360068377075a0002006c08f0076003c17f80cf0396266c048806325721bb435b86e5210e1ba4277803107b2026c03e9449001a1acc04380830102056c67881dd00261c24046409b80fa394432e8e468123023c277803b019e0eb45e68223204210441f98bff061217d403e408f80760b9c74783a50486072c047809107b22ddc25e8e9f036a37b2048ce8f25721b9483780310486024404e81ad1cee026c738409d80623a3c04883a525720eb437290870446094c6678d031d4102466f792cf1be9023e95c8e8f075a1ba486286eb0e5a1b9483784ef006239245e68e731d4a1acc98081ad0fc618f490b833c807709bc01d800f0006033c15980191bce141c376808f01223abc3ff8dde8123003c15980190076023c04883b71ba5024600c8d64811f00646a9403b8076003c00180cf056600646f385070dda1b2400c8de7003a3ab472a8f7701d249dc81c403b8006023c81f808f001e000c06782b30032379c2838091013a00ec81b409d8dd61e8400188211d610246001801d1d0600ec7bd408f801e000c06782b30032379c28386e520de0cc412182ff06020b9c04e808f015203c4471835f00ea25b2047c00f056602747578003019e00646f385070dda023c05b86b7014a0f64048409d801e0acc00180cf0032379c28386e50e1a1bb404780ab016e1adc19882ff05ce029c8de809d015203c4102835d02b61ce4009806108c202d204ec00f0006033c15980191bce141c372870d0156023c05391bd237600ec07485a30346090c83786ed016e1adc17f8f29045a02741ec9014814f003c00180cf0a0e1b9438682b30662090c17f82e7017202a4078820506ba1cd436780a68173168c73a8ea30a1a0f644678ea0816f395c6f9803b1ca102d61a384bc8157003c159801d1ef23a0401d8f72811f000c1d680ab011e394a055c01d1ee9029e7578cfd0b4604ec09b828a814b40b4072835a813b3c940d6806104ce0d1c7a9899b012b09e4189408f801e000c06782b30032379c28386ed0d6e160c19882ff075a03645ef822b1a4e0cbc00f808103f62df437587a10dca1c342d18d1317a604ec2d381c680fb000c7e780191f9a103c1ec810280bb43ac80d401d803a003a026c3e7167d0076026805d05ea0074047807d019e000c2c182290dd61cb41578019012a06a422a928f061205b421b8969036e0cec46e409580fa0074134808f2122134406780030b0608a43729085029e50cc601807f05560c2404a8f5b1eb2039c79d409584b643ac80b408f80fa012415780cf016a0f9c1f0837b08aa4a3c2658a570966023c250941c811f08d40ef84b912ea06dc46a408da3920a042be857f07f634e480b406d821a0d92030c0c5019202aa026c01d00ba088c067807d0006160c11486ed0ef2) (ReplayFast.packedGroup 6 0x1e42334015804e0162005c02f000e51740138005103a03740018537007609540108437001609a405e80228017009c01780dd000600ec003802100ca03dc01b8435080200040cc8537103a001413a8033146e020400a801b24e2018c010806501ee04040ab8005001500be002802f04de001c0138039000600dc037803a80730944956807c805f001c0cc8602804f0c441228001049e004c0038041008e00bc013802d907a014a013c43707b200b2000c0ff00010046128806900f900060038021000e0004068817f049e0914036845b004e05fc03d8159008231ec15f804921aa526c178879b0ce21c6c03580f920de25d401c4001800e084c0bc866d04de099c0bf8e110a4206cc030817d00a2093c03d809f0022014c5c08001005d004600884d100ad004672583d90701001e067824d000d003e008800e8103024c007405580aa003a03fc11d001d00b6016800e8003000411c407d8002079a03bc665001d01d6993800e80db00046964063a76a003a030c115001d017620c800e80b300044314057a642003a029c00110c901464e5800e809303b4007404592a6003a021c089001d00f6987800e80770004973403780024aca018c291001d007e0008eec803b000477f401980023bf2008c0011a5a4ca4373400d8dce293402c82f6801300042e18027050a0022003c24b0002003c00382b3055e3bf47638ed51dfe00440008efd1daa3bfc31c8ec70b46087c6b98efb148a09d41218ebd0a1a0eb40068eef17aa0f64431400d80020032008c26913dd003615a8eec800f000400782e7000e090c18082f5002600345c18269017a3af400880011d8209e46b98efb075a000400b8d731cd2057c05e8347015222f42da806d12da0bb44a4401192d210dc017400d801e001c0908b83017a03c2003c001001a001c77d8d7300220eb4017401180020f9c4314007801a022c0078301000e004400080251df635cc7348e07035e01d448a85351225004613a825300260bd418082e7003e0092003c001001e379c0068243055a099c52280071d7a3bec77e8d731cd23b047638eff01d202142a285a3045a130477683671dbe0f6400c400d80260b9c006826f0021003600982e7001a00460128011005e25a400b801c8023009420b8437002e0042006c00f04860ab4133803100320032018c001000e29146f3843107f23af477e8d731cd23b047638eff04360144042854501d2168c4b080571dda1004774401f98c200041ab801f00622d642d585bf167a16342be921721d227cc4e887070c62172c1a04031803e265490b899c805f0004777402580023b5200ec001003235dc6ba8d710b1e2d6a00cc0011df60eb4777401181522d6c25e803d067225ba006c0011ae5001e7038001800e004400c800d0006000493a8dac801b001c0128007003a0064006806904a1003600c9055000e00340178603001e00c420b801d00ca0d1c1a48013000e01040078129009d00c61bb8053008500be00c800126ee0f6424d40298176013a000c001000e009600e81728023003c00e826f056d0006008800124ea3fba008c01d000e000c000801904a201a464140018002001c00e8064800309bc0008331006242f437686b704ce004c0088529004a105c014802f09f63d02017c031217a1bb435b806106ae1ba486286e520de421427a927b24fe1c4c23c827b0c1e062c2be90770d02035c3d1840b21b21c841419243062614449074029806242f4376874509ea416471d40258032009401484fb1fd100a686f88b6804b39241d48e3a8023001c00e801904a201a482a4001800e000c0068031001e007415b8001082e001c00c8251046242f437490c50dda1adc00e826f002601a46ae887926ce1a740c280610e0900060018007003209441bb801d000201a46db400d800e00740134007a4ea033c0038fef24ea00640038011001e00341598da101ce36ca008d275049a00940188029001a003c00e80111972003c85e86e9218a0034159800700323404017936c8053003c01480a905ce009420b82ff01e20c04102810f00ea25ac507896c805f42ac2a18fe68053003c00682b3000e0094067801d00320fd482a84011792088a012c24d001e003400e8025000e3fa415980cf04d20eb44ec4025849a003c00682b3000e3fa41d68e3f0486018a006c01d001a1c9c007400da4ea009400380191a9e358400e8d8b01d200346d081af20f500960148007003200bc85e86e520de421c006824d048600940068007006e00747d38f6b132621da01bc019000e00bc40390bc8053001c00c802f217a1b948379087001a093412180250dd61cb471582231c7a313c31e865d0676383c71c4025803a3a3c73f8deb1d3a49f401d83ad006e0e9473d8ccf1d2a340c74b8401179100360069275049a009400c8007005e42f4372870d003a327c7b68ff923760934003800f1ff200747b682431e3a38fc85e86ed0d6e13d417f80cf04ce19940098f451336018423c8633012900960038e9d09f637da006c029001a0064003802f217a1bb43a284df004900a6006800f05ea0cfc38782ff04ce033c332899b0026090c00c8007005e42f437686b70dca1c3400e83ab005201141db8f6b1e3601248dd4045808a3fd2024c06109ea00741db8f6b1e86168c8de82cd059611e493f827903461ed201dc1ad0756)) (q (ReplayFast.packedGroup 4 0x1c004800b001a002401280070026001401a800300020914020802100aa003c0268044801f005c0078071007d00260038013000a003401a8003002e000419880d1018600240258073002209148fe804102ca00aa004c0350006005c0048331006a005c12292f50082016c015803d002e4bd4020802b00b60b8c334866123ee1efc0208c09002e105c357845503be113c9818028801b00140098001000e006400d8059006e00ec0208021003a1b8c00a85d124e2275c06a8067001a193c0e48076803b0064003800500ca0864021807f0549006e127805300be48140104019800a005c0098001000e0cc4133827101a2030c00c8059006e00ec020801b005600345eb401b92fe517402189d70a76100404c4019849e00b200acc19072a01c402e400d802e105c216804e800b009c0038015000a000c005c25100fa17dc2288020800b0054005802700260004003801b006e00ec0208417086e10d4200840707f2028c00380010026009c0058127000a060c032856500620e5453a8019004a007400f81531a7e18e466c80e123aa003200dc00504a2009482a8c8f22de4ab421b80750c9a02c401f40158016009c000800701a2030c04b801500060044039800980da002200ac0010186025c06883310016009c0098007002a091c01b80410056) (ReplayFast.packedGroup 0 0xd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29269 : (runProg 6 (evenMask 217) (s29269,get4 s29269 0) p29269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h44 h82 h84 h86 h88 h106 h108 h110 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4018 u72 72),(R Z7778 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z5035,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2004,Z5986,Z2004,Z2004⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6909 u82 82),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4418 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),(R (R Z5423 u26 26) u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2343 u110 110),Z6311,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z4748 u72 72) u120 120),Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z5530 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2573 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,(R (R Z7287 u82 82) u110 110),Z3524,Z3524⟩⟩,⟨⟨(R Z616 u108 108),(R Z4894 u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1761 u100 100),Z5704,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2824 63),Z6785,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3759,Z7635,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4118,(R (R (R Z7823 u44 44) u108 108) u110 110),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5097 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2039,Z6043,Z2039,Z2039⟩,⟨(R u127 Z3163 127),Z6975,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,(R Z4502 u120 120),Z247,Z247⟩,⟨Z1280,(R Z5449 u87 87),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6424,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R (R Z7147 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z497,(R (R (R Z4804 u38 38) u72 72) u87 87),Z497,Z497⟩,⟨Z1490,(R (R Z5558 u26 26) u38 38),Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R (R (R Z6674 u44 44) u108 108) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R (R Z7365 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z658 79),Z4920,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1824 36),(R (R Z5750 u96 96) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2920 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R Z7683 u110 110),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4314 u26 26) u87 87),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u65 Z62 65)⟩,⟨(R Z969 u87 87),(R Z5116 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2110 106),Z6144,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3200,(R Z7000 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z300,(R Z4606 u38 38),Z300,Z300⟩,⟨Z1343,(R (R Z5477 u38 38) u87 87),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1532,(R (R Z5585 u26 26) u120 120),Z1532,Z1532⟩,⟨(R u49 Z2705 49),Z6702,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R (R Z7448 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z714,(R Z4971 u26 26),Z714,Z714⟩,⟨Z1900,(R Z5813 u38 38),Z1900,Z1900⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6859 u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3866,(R (R Z7713 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4366 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R Z5160 u38 38),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2214 u44 44),(R Z6208 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7041 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4714,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R Z5505 u87 87),Z1390,Z1390⟩,⟨(R u113 Z2537 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R Z7254 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z579,(R (R Z4858 u72 72) u96 96),Z579,Z579⟩,⟨Z1629,Z5645,Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),Z6738,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3688,Z7567,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z743 79),(R Z4993 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1957,Z5856,Z1957,Z1957⟩,⟨(R u127 Z3057 127),Z6881,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3931 u96 96),(R Z7737 u110 110),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4038 u72 72) u120 120),(R (R Z7789 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z5052,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨Z3124,(R (R Z6913 u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z211 1),(R Z4434 u38 38),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1248,(R (R Z5430 u26 26) u87 87),Z1248,Z1248⟩,⟨Z2351,Z6323,Z2351,Z2351⟩,⟨(R u63 Z3270 63),(R Z7114 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4754 u26 26) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1447,(R (R Z5536 u26 26) u96 96),Z1447,Z1447⟩,⟨(R u49 Z2596 49),Z6642,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,Z7296,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4902 u72 72) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1808,(R (R Z5720 u38 38) u96 96),Z1808,Z1808⟩,⟨(R (R Z2855 u87 87) u120 120),Z6807,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3763,(R Z7642 u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4135 u26 26),(R Z7827 u110 110),(R u65 Z34 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5101 u87 87),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z2049 36),Z6071,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3175,Z6980,Z3175,Z3175⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4520 u38 38) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1286,(R Z5453 u87 87),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6474 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,(R (R (R Z7163 u44 44) u108 108) u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4809 u72 72) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1495,(R Z5564 u26 26),Z1495,Z1495⟩,⟨Z2647,(R (R Z6679 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3596,(R (R (R Z7388 u44 44) u108 108) u110 110),Z3596,Z3596⟩⟩,⟨⟨Z671,(R (R Z4955 u87 87) u96 96),Z671,Z671⟩,⟨(R u36 Z1831 36),(R Z5792 u38 38),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2932 49),Z6839,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,Z7694,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4326 u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R Z5129 u38 38),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u106 Z2116 106),(R Z6155 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R Z7017 u44 44) u108 108),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4634,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1351,(R Z5482 u87 87),Z1351,Z1351⟩,⟨(R u49 Z2522 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3418,(R Z7227 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4829 u38 38) u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1544 86),Z5596,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2727 113),(R Z6714 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3651,Z7458,Z3651,Z3651⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4976 u26 26) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1907,Z5823,Z1907,Z1907⟩,⟨(R u63 Z3024 63),(R Z6865 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3875,(R Z7717 u122 122),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4386 u26 26) u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2236 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4730,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R (R Z5510 u26 26) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2542 49),Z6590,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4872 u38 38) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2788 86),Z6745,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3706,Z7586,Z3706,Z3706⟩⟩,⟨⟨(R u79 Z747 79),(R Z5004 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1966,Z5864,Z1966,Z1966⟩,⟨Z3071,Z6889,Z3071,Z3071⟩,⟨Z3971,(R (R Z7749 u44 44) u108 108),Z3971,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R (R Z7798 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),Z5056,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2027,(R (R Z6011 u44 44) u108 108),Z2027,Z2027⟩,⟨(R u63 Z3137 63),Z6921,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4458 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5439 u87 87),Z1262,Z1262⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6332 u44 44) u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z7125,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4764 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1457,(R (R Z5540 u26 26) u96 96),Z1457,Z1457⟩,⟨(R u49 Z2609 49),(R Z6652 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,Z7343,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z632 15),Z4908,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1812 u100 100),(R (R Z5724 u38 38) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2873,(R (R Z6813 u44 44) u108 108),Z2873,Z2873⟩,⟨Z3769,Z7657,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4153 u38 38),(R Z7831 u122 122),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5106 u26 26) u38 38),Z917,Z917⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R Z6083 u44 44) u108 108),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨Z3186,(R (R Z6987 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4538 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1320,(R (R Z5459 u87 87) u96 96),Z1320,Z1320⟩,⟨Z2478,Z6503,Z2478,Z2478⟩,⟨Z3372,(R Z7167 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4813 u26 26) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1500,(R Z5577 u26 26),Z1500,Z1500⟩,⟨(R u36 Z2659 36),(R (R Z6684 u44 44) u108 108),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3614,Z7423,Z3614,Z3614⟩⟩,⟨⟨Z689,(R Z4962 u87 87),Z689,Z689⟩,⟨Z1871,(R (R Z5804 u38 38) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z6845,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,(R Z7701 u110 110),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4339 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5139 u38 38) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2171 106),(R Z6191 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3232 63),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4678,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,(R Z5486 u87 87),Z1361,Z1361⟩,⟨(R u113 Z2527 113),Z6558,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R Z7240 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z551 79),(R Z4837 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z6722,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,(R (R Z7469 u44 44) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z727 15),(R Z4980 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1919,Z5828,Z1919,Z1919⟩,⟨(R u63 Z3035 63),(R Z6873 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3882,(R (R Z7725 u44 44) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4391 u26 26),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5187 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2241,(R Z6223 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3257 127),Z7060,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4738 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5517 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2546 49),(R (R Z6609 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R Z7274 u82 82) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z594,(R Z4877 u72 72),Z594,Z594⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5659 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2798 86),(R Z6757 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3739,(R (R Z7613 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z751 79),(R Z5010 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1973,(R Z5869 u120 120),Z1973,Z1973⟩,⟨(R Z3092 u44 44),Z6894,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z3978 u72 72),(R (R (R Z7762 u44 44) u108 108) u122 122),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R (R (R Z7811 u44 44) u108 108) u122 122),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5091 u87 87) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2035 36),Z6018,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z3152 127),Z6960,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4482,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R (R Z5443 u87 87) u96 96),Z1268,Z1268⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨(R (R Z3316 u96 96) u120 120),Z7130,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z491,(R (R (R Z4799 u26 26) u72 72) u87 87),Z491,Z491⟩,⟨Z1470,(R (R Z5554 u26 26) u38 38),Z1470,Z1470⟩,⟨(R u113 Z2623 113),(R Z6659 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,Z7351,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z647 79),Z4916,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R Z5745 u96 96),Z1817,Z1817⟩,⟨(R Z2884 u24 24),(R (R Z6824 u44 44) u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3810,(R (R (R Z7678 u44 44) u108 108) u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R (R (R Z7844 u44 44) u108 108) u110 110),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5111 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,Z6095,Z2083,Z2083⟩,⟨Z3195,Z6993,Z3195,Z3195⟩⟩,⟨⟨Z291,(R Z4547 u96 96),Z291,Z291⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5463 u87 87) u96 96),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z6516 u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3380,(R Z7176 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4818 u26 26) u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,(R (R Z5581 u26 26) u120 120),Z1516,Z1516⟩,⟨(R u84 Z2688 84),(R Z6690 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3618,Z7437,Z3618,Z3618⟩⟩,⟨⟨Z694,(R Z4966 u26 26),Z694,Z694⟩,⟨(R Z1894 u38 38),(R Z5809 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2976,(R Z6852 u110 110),Z2976,Z2976⟩,⟨Z3860,(R (R Z7707 u44 44) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4358 u87 87) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R Z5146 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6196 u82 82),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u63 Z3241 63),(R Z7032 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z366,Z4701,Z366,Z366⟩,⟨Z1381,(R Z5501 u87 87),Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z6570,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R Z7245 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z565,(R (R (R Z4850 u38 38) u72 72) u96 96),Z565,Z565⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2755,Z6729,Z2755,Z2755⟩,⟨Z3682,(R (R Z7481 u44 44) u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z734 15),Z4987,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1951,(R Z5835 u120 120),Z1951,Z1951⟩,⟨(R u127 Z3049 127),(R (R (R Z6877 u44 44) u108 108) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3886,Z7730,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4410 u26 26) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1142,(R (R Z5418 u26 26) u87 87),Z1142,Z1142⟩,⟨Z2304,(R (R Z6274 u44 44) u108 108),Z2304,Z2304⟩,⟨(R u127 Z3261 127),Z7070,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4743 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1428 84),(R (R Z5521 u26 26) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2550 49),(R Z6615 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3506,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z3506,Z3506⟩⟩,⟨⟨Z612,(R Z4881 u72 72),Z612,Z612⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5676 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2811 63),(R (R Z6763 u82 82) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3747,(R (R (R Z7626 u44 44) u108 108) u122 122),Z3747,Z3747⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5026 u38 38) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨Z3106,Z6899,Z3106,Z3106⟩,⟨(R Z3998 u72 72),(R Z7767 u122 122),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4026 u72 72),Z7779,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z5047,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6910 u82 82),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4419 u26 26),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),(R (R Z5427 u26 26) u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2344 u110 110),Z6312,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3267 63),Z7104,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,(R Z4749 u72 72),Z460,Z460⟩,⟨Z1436,(R Z5531 u26 26),Z1436,Z1436⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6638 u110 110),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3525,(R Z7290 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4898 u72 72) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1765,(R Z5706 u120 120),Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R (R Z6788 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3760,(R (R Z7638 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4130 u87 87),(R (R Z7824 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5098 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2040,Z6059,Z2040,Z2040⟩,⟨(R u127 Z3164 127),(R (R Z6977 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,Z4506,Z249,Z249⟩,⟨Z1282,(R Z5450 u87 87),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6430 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,(R (R Z7153 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4805 u72 72) u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1491,(R Z5560 u26 26),Z1491,Z1491⟩,⟨(R u113 Z2635 113),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7378 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4952 u26 26) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1825 36),(R (R Z5751 u96 96) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2921 49),(R Z6835 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,Z7688,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4318 u87 87),(R Z7849 u110 110),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5118 u38 38),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2112 106),(R (R Z6150 u44 44) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3201,(R (R Z7004 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4610 u38 38) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1344,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1344,Z1344⟩,⟨(R u49 Z2514 49),Z6544,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z7216 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4824 u26 26) u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1534 86),(R Z5586 u26 26),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7449 u110 110),Z3637,Z3637⟩⟩,⟨⟨Z718,(R Z4973 u26 26),Z718,Z718⟩,⟨Z1901,(R (R Z5814 u38 38) u120 120),Z1901,Z1901⟩,⟨(R (R Z2990 u26 26) u42 42),Z6861,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3868,(R Z7714 u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4370 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R Z5161 u38 38),Z1069,Z1069⟩,⟨Z2229,(R Z6212 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7042 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4718,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,(R (R Z5506 u87 87) u120 120),Z1392,Z1392⟩,⟨(R u113 Z2538 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R Z7255 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z586,(R (R Z4868 u38 38) u72 72),Z586,Z586⟩,⟨(R Z1630 u24 24),(R Z5647 u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6741,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3697,(R (R Z7573 u44 44) u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z744 79),Z5000,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1960,(R Z5857 u120 120),Z1960,Z1960⟩,⟨(R u127 Z3061 127),(R Z6882 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3939 u38 38),Z7738,(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u72 72),(R (R (R Z7790 u44 44) u108 108) u122 122),(R u1 Z11 1)⟩,⟨(R u15 Z767 15),Z5053,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2016,Z6002,Z2016,Z2016⟩,⟨(R u63 Z3125 63),(R Z6914 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4438,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R (R Z5432 u87 87) u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2352,Z6324,Z2352,Z2352⟩,⟨(R u63 Z3271 63),Z7116,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4756 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1452,(R (R Z5537 u26 26) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6647,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,Z7321,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z621 15),(R Z4903 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R (R Z5721 u38 38) u96 96),Z1809,Z1809⟩,⟨Z2860,Z6808,Z2860,Z2860⟩,⟨Z3764,Z7645,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,Z4138,(R Z7828 u110 110),Z35⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5102 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2050,Z6075,Z2050,Z2050⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4522 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1287,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1287,Z1287⟩,⟨Z2454,(R (R Z6476 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3327,(R (R Z7164 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z502,(R (R (R Z4810 u72 72) u87 87) u120 120),Z502,Z502⟩,⟨Z1496,(R Z5565 u26 26),Z1496,Z1496⟩,⟨Z2652,(R (R Z6680 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3601,(R (R Z7389 u44 44) u108 108),Z3601,Z3601⟩⟩,⟨⟨Z679,(R (R Z4957 u38 38) u87 87),Z679,Z679⟩,⟨(R u36 Z1834 36),(R (R Z5793 u38 38) u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2952 113),Z6841,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,(R Z7696 u122 122),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4327 u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5134,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2119 106),(R Z6175 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3227 u110 110),(R Z7018 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z315 15),Z4636,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,(R Z5483 u87 87),Z1355,Z1355⟩,⟨(R u49 Z2524 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7231 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z544 79),(R Z4834 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 Z1546 86),(R (R Z5599 u38 38) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2731 113),Z6718,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3656,Z7461,Z3656,Z3656⟩⟩,⟨⟨(R Z722 u110 110),(R Z4977 u26 26),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z6866,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3879,(R (R Z7718 u44 44) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4387 u26 26) u38 38),Z139,Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5171,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2237 u108 108),(R (R Z6219 u82 82) u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7050 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,(R (R Z5512 u26 26) u38 38),Z1401,Z1401⟩,⟨(R u49 Z2543 49),Z6594,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7262 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5654 u38 38) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u86 Z2789 86),(R Z6753 u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3716,(R Z7593 u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z748 79),(R Z5007 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1969,Z5865,Z1969,Z1969⟩,⟨Z3080,Z6891,Z3080,Z3080⟩,⟨(R Z3973 u72 72),Z7751,(R Z3973 u72 72),(R Z3973 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4077 u96 96),(R Z7802 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R (R Z5088 u26 26) u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2028,(R (R Z6012 u44 44) u108 108),Z2028,Z2028⟩,⟨(R u63 Z3139 63),Z6925,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4466,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1264,(R (R Z5440 u87 87) u120 120),Z1264,Z1264⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6335 u110 110),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),Z7126,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z486,(R (R Z4765 u72 72) u120 120),Z486,Z486⟩,⟨Z1464,(R (R Z5541 u26 26) u96 96),Z1464,Z1464⟩,⟨(R u49 Z2610 49),(R (R Z6654 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,Z7344,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z634 15),Z4909,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),(R Z5730 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2881 u24 24),Z6815,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3771,(R (R Z7662 u44 44) u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4154 u38 38),(R Z7832 u122 122),(R u1 Z39 1)⟩,⟨Z934,(R Z5107 u26 26),Z934,Z934⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z6084 u44 44) u108 108),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3188,(R Z6988 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4542 u96 96) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1326,(R (R Z5460 u87 87) u96 96),Z1326,Z1326⟩,⟨(R Z2479 u44 44),Z6506,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3375,(R Z7168 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z506,(R (R Z4814 u26 26) u72 72),Z506,Z506⟩,⟨Z1503,(R (R Z5578 u26 26) u120 120),Z1503,Z1503⟩,⟨(R u36 Z2661 36),(R (R (R Z6686 u44 44) u108 108) u122 122),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3615,(R (R Z7429 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z690,(R (R Z4963 u87 87) u120 120),Z690,Z690⟩,⟨Z1886,(R Z5806 u38 38),Z1886,Z1886⟩,⟨(R u113 Z2958 113),(R Z6847 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3848,Z7702,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4350 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5140 u96 96),Z1023,Z1023⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6192 u82 82),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u63 Z3234 63),(R (R Z7028 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4682 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5487 u87 87),Z1364,Z1364⟩,⟨(R u113 Z2528 113),Z6563,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7241 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4838 u72 72) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,(R Z7470 u110 110),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z728 15),(R Z4982 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1920,Z5830,Z1920,Z1920⟩,⟨(R u63 Z3036 63),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3883,(R (R (R Z7726 u44 44) u108 108) u122 122),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z152,(R Z4398 u26 26),Z152,Z152⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5189,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2295,(R Z6228 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3258 127),Z7061,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4739 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5518 u26 26) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2547 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R Z7275 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z602,(R Z4878 u72 72),Z602,Z602⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5660 u96 96) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2799 86),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3742,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z752 79),(R Z5011 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1974 u110 110),(R Z5872 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3093,(R (R Z6896 u44 44) u108 108),Z3093,Z3093⟩,⟨(R (R Z3990 u72 72) u87 87),(R Z7763 u110 110),(R (R Z3990 u72 72) u87 87),(R (R Z3990 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4106,Z7815,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5093 u38 38) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2036 36),Z6022,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3153 127),Z6964,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4490,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R (R Z5445 u38 38) u87 87),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6348 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R Z7133 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4800 u72 72) u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1471,(R (R Z5555 u26 26) u38 38),Z1471,Z1471⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3581,(R Z7358 u110 110),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z648 79),Z4917,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1819 36),(R (R Z5747 u96 96) u120 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2885 u24 24),Z6826,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3813,(R (R Z7679 u44 44) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4174,(R (R (R (R Z7845 u44 44) u108 108) u110 110) u122 122),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R (R Z5112 u26 26) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2104 u42 42),(R Z6103 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3196,(R (R Z6996 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u86 Z292 86),(R Z4550 u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R Z5473 u38 38) u87 87),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6532 u122 122),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3392,(R Z7177 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4820 u26 26) u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5582 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6691 u110 110),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3619,(R (R Z7439 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z695,(R Z4967 u26 26),Z695,Z695⟩,⟨(R Z1896 u38 38),(R Z5810 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2986 u42 42),Z6853,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3861,(R Z7708 u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4359 u87 87) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R Z5147 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6198 u82 82),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u63 Z3244 63),(R (R Z7033 u110 110) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z375,Z4702,Z375,Z375⟩,⟨Z1382,(R Z5502 u87 87),Z1382,Z1382⟩,⟨(R u113 Z2533 113),Z6574,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7248 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z567,(R (R Z4855 u72 72) u96 96),Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5623 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2764,(R Z6730 u122 122),Z2764,Z2764⟩,⟨Z3683,(R (R (R Z7482 u44 44) u108 108) u122 122),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z735 15),(R Z4988 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1953,(R Z5836 u120 120),Z1953,Z1953⟩,⟨(R u127 Z3050 127),(R Z6878 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3895 u72 72),(R Z7732 u122 122),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4413 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1145,(R (R Z5419 u26 26) u87 87),Z1145,Z1145⟩,⟨Z2318,(R (R Z6276 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3263 127),Z7072,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4745 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1429 84),(R (R Z5523 u26 26) u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2551 49),Z6618,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z613 u108 108),(R Z4882 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u106 Z1755 106),(R (R Z5677 u38 38) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2814 63),Z6782,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3749,(R Z7627 u110 110),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z759 15),(R Z5027 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z5962 u82 82),Z1978,Z1978⟩,⟨Z3115,(R Z6905 u82 82),Z3115,Z3115⟩,⟨(R Z4002 u72 72),(R Z7768 u122 122),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u72 72),(R (R (R Z7787 u44 44) u108 108) u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z5050,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2009,Z5991,Z2009,Z2009⟩,⟨(R Z3122 u108 108),(R Z6911 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z4422,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1235,Z1235⟩,⟨(R Z2345 u110 110),Z6314,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3268 63),Z7107,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z470,(R Z4750 u72 72),Z470,Z470⟩,⟨(R u84 Z1440 84),(R (R (R Z5533 u26 26) u38 38) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2594,(R Z6639 u110 110),Z2594,Z2594⟩,⟨Z3536,(R (R Z7291 u82 82) u122 122),Z3536,Z3536⟩⟩,⟨⟨Z618,(R Z4899 u72 72),Z618,Z618⟩,⟨(R u36 Z1770 36),Z5707,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2846 127),Z6790,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,(R Z7639 u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4133 u26 26),(R (R Z7825 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5099 u87 87) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2047 36),Z6063,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3165 127),(R Z6978 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z258,Z4510,Z258,Z258⟩,⟨Z1283,(R (R Z5451 u87 87) u120 120),Z1283,Z1283⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6444,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7154 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z499,(R (R Z4807 u72 72) u87 87),Z499,Z499⟩,⟨Z1492,(R Z5561 u26 26),Z1492,Z1492⟩,⟨(R u113 Z2636 113),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R Z7379 u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z660 79),(R Z4953 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1828 36),(R Z5752 u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2927 49),Z6836,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3828,(R (R Z7692 u44 44) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4322 u87 87),(R (R Z7850 u110 110) u122 122),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5123,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2113 106),(R (R Z6151 u44 44) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3224 u110 110) u122 122),Z7006,(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4614 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1349,(R (R Z5479 u38 38) u87 87),Z1349,Z1349⟩,⟨(R u49 Z2515 49),Z6547,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z7220 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4825 u26 26) u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1535 86),(R Z5587 u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2707 49),(R Z6712 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7450,Z3639,Z3639⟩⟩,⟨⟨(R Z719 u110 110),(R Z4974 u26 26),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1905,(R (R Z5815 u38 38) u120 120),Z1905,Z1905⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6862 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3873,Z7715,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4374 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1075 u87 87),(R (R Z5162 u38 38) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2230,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R Z7043 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4722 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R Z5507 u87 87) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2540 113),(R Z6586 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R Z7256 u82 82) u122 122),Z3488,Z3488⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4870 u38 38) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1631 u24 24),Z5648,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6743 u44 44) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3701,(R (R Z7583 u44 44) u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z745 79),Z5001,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1962,Z5859,Z1962,Z1962⟩,⟨(R u127 Z3062 127),(R Z6883 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3943,(R Z7740 u122 122),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R Z7791 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z5054 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2024,Z6007,Z2024,Z2024⟩,⟨(R u63 Z3127 63),(R Z6915 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R (R Z5434 u38 38) u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2358,Z6328,Z2358,Z2358⟩,⟨(R u63 Z3272 63),Z7121,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4757 u72 72) u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1455,(R (R Z5538 u26 26) u96 96),Z1455,Z1455⟩,⟨(R u49 Z2598 49),Z6648,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7332,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z622 15),(R Z4906 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1810,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1810,Z1810⟩,⟨Z2870,Z6810,Z2870,Z2870⟩,⟨Z3765,(R (R Z7647 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R (R Z7829 u110 110) u122 122),(R u1 Z36 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5103 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2058,Z6076,Z2058,Z2058⟩,⟨Z3182,Z6983,Z3182,Z3182⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4530 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1315,(R (R Z5456 u87 87) u96 96),Z1315,Z1315⟩,⟨(R Z2475 u44 44),Z6495,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3328,(R (R Z7165 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4811 u72 72) u87 87),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1497,(R (R Z5574 u26 26) u120 120),Z1497,Z1497⟩,⟨(R u36 Z2653 36),(R (R Z6682 u44 44) u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3602,(R (R (R Z7391 u44 44) u108 108) u122 122),Z3602,Z3602⟩⟩,⟨⟨Z686,(R Z4958 u87 87),Z686,Z686⟩,⟨(R u36 Z1837 36),(R Z5802 u38 38),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2953 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,Z7697,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4334 u38 38) u87 87),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5135 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2121,(R Z6176 u82 82),Z2121,Z2121⟩,⟨(R (R Z3228 u110 110) u122 122),Z7019,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4638 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1356,(R Z5484 u87 87),Z1356,Z1356⟩,⟨(R u113 Z2525 113),(R Z6555 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4835 u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1549 u96 96),(R Z5600 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2732 113),Z6720,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R (R Z7463 u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z723 u110 110),(R Z4978 u26 26),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1912,(R Z5825 u120 120),Z1912,Z1912⟩,⟨(R u63 Z3030 63),Z6867,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3880,(R (R (R Z7723 u44 44) u108 108) u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z141,(R Z4389 u26 26),Z141,Z141⟩,⟨(R u86 Z1112 86),Z5178,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2238 u108 108),(R (R Z6220 u82 82) u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),(R Z7051 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4736 u72 72) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R Z5513 u26 26),Z1404,Z1404⟩,⟨(R u49 Z2544 49),Z6602,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4874 u38 38) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5655 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2796,(R Z6754 u82 82),Z2796,Z2796⟩,⟨Z3719,Z7594,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z749 79),(R Z5008 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1971 u110 110),(R Z5867 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3082,Z6892,Z3082,Z3082⟩,⟨(R Z3974 u72 72),(R (R Z7760 u44 44) u108 108),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u96 96),(R (R (R Z7808 u44 44) u108 108) u110 110),(R u65 Z20 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z5089 u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2029,(R Z6014 u110 110),Z2029,Z2029⟩,⟨(R u63 Z3140 63),Z6934,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4470 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R Z5441 u87 87),Z1265,Z1265⟩,⟨(R Z2371 u42 42),(R Z6336 u110 110),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3293 127),Z7128,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z488,(R Z4766 u72 72),Z488,Z488⟩,⟨Z1465,(R (R Z5551 u26 26) u38 38),Z1465,Z1465⟩,⟨(R u113 Z2621 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3561,Z7345,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z645 79),(R Z4910 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R Z5731 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2882 u24 24),Z6816,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3773,(R (R Z7668 u44 44) u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4155 u38 38),(R (R (R Z7836 u44 44) u108 108) u122 122),(R u1 Z40 1)⟩,⟨Z935,(R Z5109 u26 26),Z935,Z935⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z6087 u110 110),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3189,Z6990,Z3189,Z3189⟩⟩,⟨⟨(R u86 Z283 86),(R Z4545 u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1335 u82 82),(R (R (R Z5461 u87 87) u96 96) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2500,Z6507,Z2500,Z2500⟩,⟨Z3376,(R Z7171 u122 122),Z3376,Z3376⟩⟩,⟨⟨Z512,(R (R (R Z4815 u26 26) u72 72) u96 96),Z512,Z512⟩,⟨Z1504,(R Z5579 u26 26),Z1504,Z1504⟩,⟨(R u36 Z2664 36),(R (R (R Z6687 u44 44) u108 108) u122 122),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3616,(R Z7430 u110 110),Z3616,Z3616⟩⟩,⟨⟨Z691,(R Z4964 u87 87),Z691,Z691⟩,⟨(R Z1892 u38 38),(R Z5807 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2961 u122 122),Z6849,(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3849,Z7703,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4354 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1037,(R Z5144 u96 96),Z1037,Z1037⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6194 u82 82),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u63 Z3237 63),(R (R Z7029 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4694,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z5498 u87 87),Z1366,Z1366⟩,⟨(R u113 Z2529 113),Z6564,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4840 u38 38) u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,(R Z6727 u110 110),Z2750,Z2750⟩,⟨Z3670,(R Z7473 u122 122),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z731 15),Z4983,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1922,Z5831,Z1922,Z1922⟩,⟨(R u63 Z3037 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3884,(R Z7727 u110 110),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4402 u26 26),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5191 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2300,(R (R Z6232 u82 82) u122 122),Z2300,Z2300⟩,⟨(R u127 Z3259 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4740 u72 72) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1422 84),(R Z5519 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2548 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3501,(R Z7276 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z603,(R Z4879 u72 72),Z603,Z603⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u120 120),(R Z6761 u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3745,(R (R Z7624 u44 44) u108 108),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z753 79),(R Z5024 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1975 u110 110),(R (R Z5934 u44 44) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3094 u44 44),(R Z6897 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R (R Z3991 u72 72) u87 87),(R (R Z7765 u110 110) u122 122),(R (R Z3991 u72 72) u87 87),(R (R Z3991 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4110 u120 120),(R (R Z7818 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5094 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2037 36),(R Z6026 u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3154 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4494,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5446 u87 87),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6407,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4801 u72 72) u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1478,(R (R (R Z5556 u26 26) u38 38) u120 120),Z1478,Z1478⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3582,Z7359,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z656 79),(R Z4918 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1821 36),(R Z5748 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2912,Z6829,Z2912,Z2912⟩,⟨Z3814,(R (R Z7680 u44 44) u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4178 u120 120),(R (R Z7846 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z951 84),(R Z5113 u26 26),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2107 u42 42),Z6131,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3197,(R Z6997 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u86 Z293 86),(R Z4590 u38 38),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1340 u82 82) u122 122),(R (R Z5475 u38 38) u87 87),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R Z2505 u108 108),Z6534,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3394,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4821 u26 26) u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5583 u26 26),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2700,(R Z6695 u110 110),Z2700,Z2700⟩,⟨Z3620,Z7441,Z3620,Z3620⟩⟩,⟨⟨Z702,(R (R Z4968 u26 26) u96 96),Z702,Z702⟩,⟨Z1897,(R (R Z5811 u38 38) u120 120),Z1897,Z1897⟩,⟨(R Z2987 u26 26),(R Z6855 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3863,(R Z7711 u122 122),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4361 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R Z5157 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2211 u44 44),(R Z6203 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3247 63),Z7034,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4706,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R (R Z5503 u87 87) u120 120),Z1388,Z1388⟩,⟨(R u113 Z2534 113),Z6579,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3463,(R Z7250 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z573,(R (R (R Z4856 u72 72) u96 96) u120 120),Z573,Z573⟩,⟨(R Z1627 u24 24),(R Z5624 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2774 u38 38),(R Z6731 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3684,(R Z7483 u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z741 15),Z4990,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨(R u127 Z3051 127),(R Z6879 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3903,Z7734,Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R Z4415 u26 26),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1150 u24 24),(R (R (R Z5420 u26 26) u87 87) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2319,(R Z6279 u110 110),Z2319,Z2319⟩,⟨Z3264,(R (R Z7077 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),(R Z4746 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R Z5528 u26 26),Z1430,Z1430⟩,⟨(R u113 Z2568 113),Z6624,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3519,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z614 u108 108),(R Z4890 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z1756 106),(R Z5678 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2815 63),Z6783,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z760 15),(R Z5028 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z5970,Z2001,Z2001⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6906 u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨(R (R Z4006 u72 72) u96 96),(R (R Z7771 u44 44) u108 108),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4034 u72 72),(R (R Z7788 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),(R Z5051 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4426 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R (R Z5429 u26 26) u87 87),Z1247,Z1247⟩,⟨Z2347,Z6316,Z2347,Z2347⟩,⟨(R u63 Z3269 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4753 u72 72) u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1443 u96 96),(R (R Z5534 u26 26) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2595 49),(R Z6640 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3540,(R (R Z7292 u82 82) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4901 u72 72) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1791,(R (R Z5719 u38 38) u96 96),Z1791,Z1791⟩,⟨(R u127 Z2849 127),Z6791,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,Z7641,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4134 u26 26),(R (R (R Z7826 u44 44) u108 108) u122 122),(R u65 Z31 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5100 u87 87),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z2048 36),Z6066,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4518 u38 38) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1285,(R Z5452 u87 87),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6451,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z7155,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4808 u72 72) u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1494,(R (R Z5563 u26 26) u120 120),Z1494,Z1494⟩,⟨Z2645,(R (R Z6678 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3595,Z7380,Z3595,Z3595⟩⟩,⟨⟨Z669,(R Z4954 u87 87),Z669,Z669⟩,⟨(R u36 Z1830 36),(R Z5791 u38 38),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2930 49),(R Z6838 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3829,(R Z7693 u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4325 u87 87) u96 96),(R Z7852 u122 122),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5125,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2115 106),(R (R Z6152 u44 44) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3225 u122 122),(R (R Z7011 u44 44) u108 108),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4618 u38 38),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1350,(R (R Z5480 u38 38) u87 87),Z1350,Z1350⟩,⟨(R u49 Z2518 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4827 u72 72) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1543 86),(R Z5589 u38 38),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7452 u122 122),Z3641,Z3641⟩⟩,⟨⟨(R Z720 u110 110),(R Z4975 u26 26),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1906,(R Z5816 u38 38),Z1906,Z1906⟩,⟨Z3018,(R (R Z6864 u44 44) u108 108),Z3018,Z3018⟩,⟨Z3874,Z7716,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4378 u26 26) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5163 u38 38),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2235,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3252 127),(R Z7046 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4726 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R Z5508 u87 87),Z1394,Z1394⟩,⟨Z2541,(R Z6587 u110 110),Z2541,Z2541⟩,⟨Z3489,(R Z7258 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4871 u38 38) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5650 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,(R Z6744 u110 110),Z2787,Z2787⟩,⟨Z3703,Z7585,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5003 u38 38) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1963,(R Z5863 u120 120),Z1963,Z1963⟩,⟨(R u127 Z3063 127),(R Z6884 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3963 u120 120),(R (R Z7743 u44 44) u108 108),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4062 u87 87),(R Z7795 u122 122),(R u1 Z15 1)⟩,⟨(R u79 Z785 79),(R Z5055 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2025,(R (R Z6010 u44 44) u108 108),Z2025,Z2025⟩,⟨(R u63 Z3128 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4454,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1261,(R Z5435 u87 87),Z1261,Z1261⟩,⟨Z2364,(R (R Z6330 u44 44) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3273 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4759 u38 38) u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1456,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1456,Z1456⟩,⟨(R u49 Z2608 49),(R Z6650 u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3555,(R (R Z7338 u44 44) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z630 15),(R Z4907 u26 26),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1811,(R (R Z5723 u38 38) u96 96),Z1811,Z1811⟩,⟨Z2871,Z6811,Z2871,Z2871⟩,⟨Z3767,(R (R Z7655 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4146 u96 96),Z7830,(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5104 u26 26) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2078 u72 72) u100 100),(R (R Z6082 u44 44) u108 108),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨Z3183,Z6985,Z3183,Z3183⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4534 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1317,(R (R Z5458 u87 87) u96 96),Z1317,Z1317⟩,⟨(R Z2477 u44 44),Z6496,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3352,(R (R (R Z7166 u44 44) u108 108) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4812 u72 72) u87 87),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1499,(R Z5576 u26 26),Z1499,Z1499⟩,⟨(R u36 Z2655 36),(R (R Z6683 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩,⟨⟨Z688,(R Z4961 u87 87),Z688,Z688⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5803 u38 38),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2955 113),(R Z6844 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,(R (R Z7700 u44 44) u108 108),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z88,(R Z4338 u87 87),Z88,Z88⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5136,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2135,(R Z6184 u82 82),Z2135,Z2135⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z7021 u122 122),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4646,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1357,(R (R Z5485 u87 87) u120 120),Z1357,Z1357⟩,⟨(R u113 Z2526 113),(R Z6556 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z7234 u82 82) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z550 79),(R Z4836 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R Z5602 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2743 113),Z6721,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7465,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z726 15),Z4979,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,Z5827,Z1918,Z1918⟩,⟨(R u63 Z3031 63),(R Z6868 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3881,(R (R Z7724 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z146,(R Z4390 u26 26),Z146,Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5179,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2240 u108 108),(R Z6222 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),Z7058,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4737 u26 26) u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R Z5515 u26 26),Z1413,Z1413⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z593,(R (R Z4875 u38 38) u72 72),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5658 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2797 86),(R Z6755 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3735,Z7612,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5009 u96 96) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1972 u110 110),Z5868,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3086,Z6893,Z3086,Z3086⟩,⟨(R Z3975 u72 72),(R (R Z7761 u44 44) u108 108),(R Z3975 u72 72),(R Z3975 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4079 u96 96),(R (R Z7810 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z811,(R Z5090 u87 87),Z811,Z811⟩,⟨Z2030,(R Z6015 u110 110),Z2030,Z2030⟩,⟨(R u127 Z3151 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4478 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5442 u87 87),Z1267,Z1267⟩,⟨(R (R Z2373 u38 38) u42 42),Z6338,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3296 127),Z7129,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4767 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1467,(R (R Z5553 u26 26) u38 38),Z1467,Z1467⟩,⟨(R u113 Z2622 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,(R (R Z7348 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z646 79),(R Z4912 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),(R Z5741 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2883 u24 24),Z6820,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3774,(R (R Z7673 u44 44) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4158,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u1 Z41 1)⟩,⟨Z937,(R Z5110 u26 26),Z937,Z937⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6090,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨Z3194,Z6992,Z3194,Z3194⟩⟩,⟨⟨(R u86 Z290 86),(R Z4546 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R Z5462 u87 87) u96 96),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6514 u44 44) u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3378,(R Z7175 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4817 u26 26) u38 38) u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,(R Z5580 u26 26),Z1510,Z1510⟩,⟨(R u84 Z2682 84),(R (R (R Z6688 u44 44) u108 108) u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3617,Z7436,Z3617,Z3617⟩⟩,⟨⟨Z692,(R Z4965 u87 87),Z692,Z692⟩,⟨(R Z1893 u38 38),(R (R Z5808 u38 38) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,(R (R Z6851 u44 44) u108 108),Z2966,Z2966⟩,⟨Z3854,Z7705,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4357 u87 87) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,(R (R Z5145 u96 96) u120 120),Z1038,Z1038⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6195 u82 82),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u63 Z3238 63),(R (R (R Z7030 u44 44) u108 108) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z364,(R Z4698 u120 120),Z364,Z364⟩,⟨Z1371,(R Z5499 u87 87),Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R Z6568 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R (R Z7244 u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z557 79),(R Z4848 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,Z6728,Z2753,Z2753⟩,⟨Z3680,(R (R (R Z7479 u44 44) u108 108) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z732 15),Z4986,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5832 u120 120),Z1923,Z1923⟩,⟨(R u127 Z3045 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3885,(R Z7728 u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4406 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1141,Z5192,Z1141,Z1141⟩,⟨Z2303,Z6251,Z2303,Z2303⟩,⟨(R u127 Z3260 127),(R Z7064 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4742 u38 38) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,(R Z5520 u26 26),Z1423,Z1423⟩,⟨(R u49 Z2549 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R (R Z7277 u82 82) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z605,(R (R Z4880 u72 72) u120 120),Z605,Z605⟩,⟨Z1712,(R Z5662 u96 96),Z1712,Z1712⟩,⟨(R u63 Z2808 63),(R Z6762 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3746,(R (R Z7625 u44 44) u108 108),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z755 79),(R Z5025 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1976 u110 110),(R (R Z5935 u44 44) u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3096 u44 44),Z6898,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R (R Z3994 u26 26) u72 72),Z7766,(R (R Z3994 u26 26) u72 72),(R (R Z3994 u26 26) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R Z7822 u122 122),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5096 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2038,(R Z6035 u82 82),Z2038,Z2038⟩,⟨(R u127 Z3162 127),Z6971,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,Z4498,Z244,Z244⟩,⟨Z1277,(R Z5448 u87 87),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7141 u110 110),Z3321,Z3321⟩⟩,⟨⟨Z496,(R (R (R Z4802 u72 72) u87 87) u96 96),Z496,Z496⟩,⟨Z1479,(R (R Z5557 u26 26) u38 38),Z1479,Z1479⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3585,Z7363,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z657 79),Z4919,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1822 36),(R Z5749 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2914 49),Z6830,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3817,(R (R (R Z7681 u44 44) u108 108) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4186,(R (R (R Z7847 u44 44) u108 108) u122 122),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R Z5114 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2108 u42 42),Z6139,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3198,Z6998,Z3198,Z3198⟩⟩,⟨⟨(R Z295 u72 72),(R Z4598 u38 38),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,(R (R Z5476 u38 38) u87 87),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R Z7191 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4822 u26 26) u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1531 86),(R (R Z5584 u26 26) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2701 49),(R (R Z6700 u110 110) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,Z7444,Z3632,Z3632⟩⟩,⟨⟨Z708,(R (R Z4970 u26 26) u38 38),Z708,Z708⟩,⟨Z1899,(R Z5812 u38 38),Z1899,Z1899⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6858 u44 44) u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3864,Z7712,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R Z5159 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),(R Z6207 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7035 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4710 u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R Z5504 u87 87),Z1389,Z1389⟩,⟨(R u113 Z2536 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z576,(R (R Z4857 u72 72) u96 96),Z576,Z576⟩,⟨(R Z1628 u24 24),Z5630,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6737,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,Z7486,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z742 79),(R Z4991 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1956,Z5853,Z1956,Z1956⟩,⟨(R u127 Z3056 127),(R (R Z6880 u110 110) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3915 u87 87),(R (R Z7736 u44 44) u108 108),(R Z3915 u87 87),(R Z3915 u87 87)⟩⟩⟩,⟨⟨⟨Z194,(R Z4417 u26 26),Z194,Z194⟩,⟨(R Z1151 u24 24),(R (R (R Z5422 u26 26) u38 38) u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2342 u110 110),Z6307,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3265 63),Z7097,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1434 84),(R (R Z5529 u26 26) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2570 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,(R (R (R (R Z7286 u44 44) u82 82) u108 108) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4891 u72 72) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u106 Z1758 106),(R Z5679 u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2821 63),Z6784,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3758,Z7633,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z761 15),Z5034,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2002,Z5978,Z2002,Z2002⟩,⟨(R Z3119 u122 122),(R Z6907 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R (R Z4014 u38 38) u72 72),(R (R Z7777 u44 44) u108 108),(R (R Z4014 u38 38) u72 72),(R (R Z4014 u38 38) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29269 ok29269)
