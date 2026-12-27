import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s14423 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150593972437638709312) (lf 155653) (lf 155653)) (lf 135801968418983) (lf 108807751456828358694338600) (lf 131948912115779)) (node (node (lf 13892706443) (lf 909832138022010900) (lf 13892706443) (lf 13892706443)) (lf 1564859) (lf 139104664461493) (lf 819738698689347608)) (node (node (lf 14698127515) (lf 7231925392399170682888) (lf 14698127515) (lf 14698127515)) (lf 999912930287337614) (lf 2056383) (lf 9150449837458353291292)) (node (node (lf 88859811120682653817520134) (lf 828753594928267302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 68725718605853) (lf 3326269) (lf 1135039055815114792))) (node (node (node (lf 4630683653) (lf 1080987063388209224) (lf 4630683653) (lf 4630683653)) (lf 66524279136281) (lf 13429788193594314408036) (lf 810727101253877776)) (node (node (lf 12013723795) (lf 12818677802) (lf 12013723795) (lf 12013723795)) (lf 1663171) (lf 136905775456441) (lf 7084387477402337886232)) (node (node (lf 990879889489084564) (lf 8560280116893024223240) (lf 990879889489084564) (lf 990879889489084564)) (lf 925793) (lf 17249050817) (lf 9298275991627431346204)) (node (node (lf 25841409253391) (lf 8117450195821876772914) (lf 25841409253391) (lf 25841409253391)) (lf 778331) (lf 3211591) (lf 864790089333997620))) (node (node (node (lf 13356032135) (lf 105012487356424) (lf 13356032135) (lf 13356032135)) (lf 136902151184565) (lf 13577380161132323242088) (lf 810727102596153360)) (node (node (lf 99516339626117) (lf 107764957872188) (lf 99516339626117) (lf 99516339626117)) (lf 7047028807) (lf 16980598971) (lf 8855446045267516456984)) (node (node (lf 1237135) (lf 990889780730806284) (lf 1237135) (lf 1237135)) (lf 2007261) (lf 3457297) (lf 1135007169977434152)) (node (node (lf 92484965266054652776169490) (lf 7305793459875714990136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1990887) (lf 3178857) (lf 9150449851752004452406))) (node (node (node (lf 2885804043) (lf 107764957872140) (lf 2885804043) (lf 2885804043)) (lf 35738222026781) (lf 2007157) (lf 1116971880478736400)) (node (node (lf 10330428896601853558792) (lf 1044956072647655516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 614413) (lf 114852675792889672121417788) (lf 8264952078723155656732)) (node (node (lf 12953329821) (lf 120953527566348) (lf 12953329821) (lf 12953329821)) (lf 2039961) (lf 3244331) (lf 123151745351720)) (node (node (lf 64325524299827) (lf 127550597431356) (lf 64325524299827) (lf 64325524299827)) (lf 7047274535) (lf 3375481) (lf 1135009369000837178)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276011418640646208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9076653869361651826838) (lf 131957033582820) (lf 684626313029550096)) (node (node (lf 1140957193) (lf 105014500868134) (lf 1140957193) (lf 1140957193)) (lf 35738222010401) (lf 8121147447) (lf 981868287690604568)) (node (node (lf 33537319477269) (lf 8560117987306438590472) (lf 33537319477269) (lf 33537319477269)) (lf 794703) (lf 9445859000902036996286) (lf 1008892084880998428)) (node (node (lf 126455515504774) (lf 8117450189224807006246) (lf 126455515504774) (lf 126455515504774)) (lf 8389369885) (lf 3440961) (lf 864786790799114286))) (node (node (node (lf 1220741) (lf 1135039055815114824) (lf 1220741) (lf 1220741)) (lf 31339638497305) (lf 110620845065368920025317422) (lf 927820693310341136)) (node (node (lf 29139004497941) (lf 909832140035276850) (lf 29139004497941) (lf 29139004497941)) (lf 125357547602052) (lf 17249018089) (lf 7600923333064909127704)) (node (node (lf 270363) (lf 81366679191564) (lf 270363) (lf 270363)) (lf 6510157841) (lf 17248952513) (lf 1008901980485435432)) (node (node (lf 16040452263) (lf 8117513246216660074546) (lf 16040452263) (lf 16040452263)) (lf 1827023) (lf 3359063) (lf 927840484519903284))) (node (node (node (lf 40133852274697) (lf 860288693024784392) (lf 40133852274697) (lf 40133852274697)) (lf 1116998273120780440) (lf 7986913395) (lf 7084387473004291375120)) (node (node (lf 1237015) (lf 909834889686761540) (lf 1237015) (lf 1237015)) (lf 4899512329) (lf 16846119099) (lf 864776894657396764)) (node (node (lf 2214830105) (lf 882806686598234124) (lf 2214830105) (lf 2214830105)) (lf 1098999269451923604) (lf 3424537) (lf 1135009369000722472)) (node (node (lf 102816619602099) (lf 8560181064089500958776) (lf 102816619602099) (lf 102816619602099)) (lf 7852597349) (lf 3178861) (lf 1135007169977581622))) (node (node (node (lf 1946263563) (lf 122610311200780) (lf 1946263563) (lf 1946263563)) (lf 68723570860061) (lf 13724918087124272316468) (lf 9150512881256066826256)) (node (node (lf 10268876937) (lf 747672307484426248) (lf 10268876937) (lf 10268876937)) (lf 761925) (lf 140754468946140) (lf 7084369465202851627036)) (node (node (lf 15100813465) (lf 81371108556820) (lf 15100813465) (lf 15100813465)) (lf 121510733439179) (lf 3359023) (lf 1008919572671741992)) (node (node (lf 134702591025331) (lf 909834884116725828) (lf 134702591025331) (lf 134702591025331)) (lf 15638257831) (lf 3539321) (lf 9298276008120105762874)))) (node (node (node (node (lf 1138823) (lf 1117005965339246664) (lf 1138823) (lf 1138823)) (lf 31339772813353) (lf 7449976939) (lf 702640709391581200)) (node (node (lf 87970662170760) (lf 882810541465698342) (lf 87970662170760) (lf 87970662170760)) (lf 11806492703664705601568) (lf 16577880247) (lf 6715425574329711493144)) (node (node (lf 85837127663781805736280084) (lf 990866690986704904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7583948873) (lf 8658067521) (lf 8265069172313467502620)) (node (node (lf 57727112241161) (lf 107759387836458) (lf 57727112241161) (lf 57727112241161)) (lf 16980353243) (lf 3547567) (lf 1116988373153153070))) (node (node (node (lf 2617319431) (lf 9150593980134220103758) (lf 2617319431) (lf 2617319431)) (lf 66524816023593) (lf 16175194287) (lf 1080943082922639376)) (node (node (lf 10182836931263069331460) (lf 1098983324385181746) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1035945575865442498) (lf 8389615731) (lf 9298023787849274884120)) (node (node (lf 86441664369572614215221262) (lf 1098959680723648524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 63228026216531) (lf 3219847) (lf 1080962874132037672)) (node (node (lf 1974447) (lf 990889781804892210) (lf 1974447) (lf 1974447)) (lf 1153045214564941984) (lf 3490139) (lf 1135006070465953844))) (node (node (node (lf 79791760605869319544422404) (lf 1044940126038065160) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 94905178124558541550665754) (lf 8255332403) (lf 8265006115321614434320)) (node (node (lf 12282175639) (lf 107759388057668) (lf 12282175639) (lf 12282175639)) (lf 120410416439435) (lf 70926889558125) (lf 1008892084880736284)) (node (node (lf 2214797329) (lf 120952453562380) (lf 2214797329) (lf 2214797329)) (lf 14430036119) (lf 3522845) (lf 981890277923356712)) (node (node (lf 1089973376620331187) (lf 990899676335603772) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 7852564549) (lf 3441009) (lf 7600923351756606799930))) (node (node (node (lf 5301739535) (lf 14966161420) (lf 5301739535) (lf 5301739535)) (lf 68723570810909) (lf 136905641320629) (lf 702645107438092312)) (node (node (lf 6789122479188201341064) (lf 74774038544392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 761869) (lf 115457138689183988937637950) (lf 8264979100320919928860)) (node (node (lf 319523) (lf 81371108704276) (lf 319523) (lf 319523)) (lf 9224371956933029675162) (lf 3309875) (lf 1135024762163740712)) (node (node (lf 16443187381) (lf 1098986069003436100) (lf 16443187381) (lf 16443187381)) (lf 16577781927) (lf 3416479) (lf 1116998268757803072)))) (node (node (node (node (lf 872488965) (lf 1135024762163740744) (lf 872488965) (lf 872488965)) (lf 35737953558553) (lf 16846250187) (lf 702640711539064848)) (node (node (lf 3422740499) (lf 105015306240042) (lf 3422740499) (lf 3422740499)) (lf 581699) (lf 66528306077753) (lf 819738699897421848)) (node (node (lf 121506572230805) (lf 8117450172732132589576) (lf 121506572230805) (lf 121506572230805)) (lf 7583948817) (lf 8657838145) (lf 8855446047466539712540)) (node (node (lf 32438747488267) (lf 945853783786094642) (lf 32438747488267) (lf 32438747488267)) (lf 139103322218653) (lf 3260741) (lf 7084369478396991160372))) (node (node (node (lf 11208302727) (lf 9298239994716249522262) (lf 11208302727) (lf 11208302727)) (lf 101717107974297) (lf 8855513644349823500462) (lf 8264925050528321617936)) (node (node (lf 99516339658901) (lf 909832140437930040) (lf 99516339658901) (lf 99516339658901)) (lf 8486466157489704943750) (lf 8255135803) (lf 1116976278525247512)) (node (node (lf 1564833) (lf 1044926379994693644) (lf 1564833) (lf 1564833)) (lf 8929206034056095482002) (lf 3293449) (lf 100060390408232)) (node (node (lf 131954281660560) (lf 891813885987225656) (lf 131954281660560) (lf 131954281660560)) (lf 1892581) (lf 3514795) (lf 7084387493895012302902))) (node (node (node (lf 83572078723204) (lf 12818137100) (lf 83572078723204) (lf 83572078723204)) (lf 137451705688242) (lf 16443662515) (lf 927820693310603280)) (node (node (lf 1253401) (lf 1098987173548294214) (lf 1253401) (lf 1253401)) (lf 1053962173196812426) (lf 68727329235005) (lf 6862972507520915324956)) (node (node (lf 6509830161) (lf 1044942872669356044) (lf 6509830161) (lf 6509830161)) (lf 16711950551) (lf 3522847) (lf 1135012667535654952)) (node (node (lf 33538930286643) (lf 1044943972181000252) (lf 33538930286643) (lf 33538930286643)) (lf 1876165) (lf 3178869) (lf 9298023806540972556346))) (node (node (node (lf 9731956871) (lf 860285395295158292) (lf 9731956871) (lf 9731956871)) (lf 516155) (lf 139104933028021) (lf 8264843990133075312664)) (node (node (lf 6107389979) (lf 747672308961034248) (lf 6107389979) (lf 6107389979)) (lf 7315431437) (lf 2105567) (lf 864776895194464284)) (node (node (lf 1876149) (lf 909808495837659156) (lf 1876149) (lf 1876149)) (lf 68725987057755) (lf 3359035) (lf 1080987063388209192)) (node (lf 1499191) (lf 66528037642281) (lf 3441023) (lf 9150512907644345892928))))) (node (node (node (node (node (lf 155655) (lf 9298167925027583557696) (lf 155655) (lf 155655)) (lf 7010591510958326464662) (lf 136905372803303) (lf 684626310882066448)) (node (node (lf 11745222791) (lf 945860935041040404) (lf 11745222791) (lf 11745222791)) (lf 1564855) (lf 16980549813) (lf 864774695634141208)) (node (node (lf 12550627475) (lf 8560090965708674318344) (lf 12550627475) (lf 12550627475)) (lf 1071978770998050958) (lf 2023663) (lf 9298023790048298139676)) (node (node (lf 100617059360903) (lf 882796790993616934) (lf 100617059360903) (lf 100617059360903)) (lf 8389402717) (lf 3350935) (lf 1135043453861691432))) (node (node (node (lf 10000343173) (lf 1117015860944044104) (lf 10000343173) (lf 10000343173)) (lf 35737953542185) (lf 7584211023) (lf 819734300642836496)) (node (node (lf 12013756563) (lf 134153237332010) (lf 12013756563) (lf 12013756563)) (lf 1728707) (lf 16712130745) (lf 837753098406936600)) (node (node (lf 120957017759898) (lf 1044909887589253128) (lf 120957017759898) (lf 120957017759898)) (lf 794641) (lf 17249018097) (lf 837765192095219752)) (node (node (lf 61026049810471) (lf 8560172053591711318066) (lf 61026049810471) (lf 61026049810471)) (lf 778327) (lf 3260743) (lf 8265006135112823734324))) (node (node (node (lf 1122313) (lf 860268901815189512) (lf 1122313) (lf 1122313)) (lf 136902151184537) (lf 16175194345) (lf 8855247882485865283600)) (node (node (lf 10537312389) (lf 12818677820) (lf 10537312389) (lf 10537312389)) (lf 4899528713) (lf 16846315739) (lf 9150666008041444212760)) (node (node (lf 1564823) (lf 97863783038988) (lf 1564823) (lf 1564823)) (lf 1810581) (lf 3178773) (lf 864793387331960872)) (node (node (lf 92487031319406406334308386) (lf 8117450199120411656248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1990891) (lf 3211625) (lf 9298023804341949300790))) (node (node (node (lf 5033517067) (lf 107758515421196) (lf 5033517067) (lf 5033517067)) (lf 68723839311931) (lf 68727597867123) (lf 1134986279256653840)) (node (node (lf 10330428900450345598984) (lf 122610311331932) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7315480645) (lf 1153060609606975708) (lf 8855247889082935050268)) (node (node (lf 15100813469) (lf 1098999263142838284) (lf 15100813469) (lf 15100813469)) (lf 16711950489) (lf 3260715) (lf 131948912115752)) (node (node (lf 64324987412501) (lf 134148204101692) (lf 64324987412501) (lf 64324987412501)) (lf 16040927463) (lf 3424633) (lf 9298167921729048674362)))) (node (node (node (node (lf 1106053) (lf 981897974504865864) (lf 1106053) (lf 1106053)) (lf 9076653868811560468630) (lf 136355080093924) (lf 8264825971336519286800)) (node (node (lf 10035172900632860393480) (lf 860285396503117862) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 70922862567481) (lf 7986896983) (lf 1080947480969150488)) (node (node (lf 33537050976269) (lf 828737105475076104) (lf 33537050976269) (lf 33537050976269)) (lf 925775) (lf 8658067577) (lf 1080949679992668188)) (node (node (lf 1035927981531652230) (lf 882796793678037030) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15101305051) (lf 3473729) (lf 927837185985019950))) (node (node (node (lf 1613957) (lf 1135043453861691464) (lf 1613957) (lf 1613957)) (lf 66524279119913) (lf 16175194347) (lf 963849490866176016)) (node (node (lf 10182836931263069331474) (lf 945860937054306354) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1630279) (lf 17249018041) (lf 8265006119719660945432)) (node (node (lf 270359) (lf 801722100888010764) (lf 270359) (lf 270359)) (lf 7583899665) (lf 17248821441) (lf 819754091852234792)) (node (node (lf 1071961176664227982) (lf 8560235103986494619698) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843297) (lf 3424599) (lf 1008905279020531764))) (node (node (node (lf 40134926016521) (lf 105012487749640) (lf 40134926016521) (lf 40134926016521)) (lf 1116998273120764056) (lf 7852679251) (lf 837748700360425488)) (node (node (lf 3691192343) (lf 945863686705791044) (lf 3691192343) (lf 3691192343)) (lf 57729259970569) (lf 2072701) (lf 85766739132444)) (node (node (lf 2214830097) (lf 1044936275599491084) (lf 2214830097) (lf 2214830097)) (lf 1761367) (lf 3473689) (lf 105557948629032)) (node (node (lf 100617462112403) (lf 990893080339775544) (lf 100617462112403) (lf 100617462112403)) (lf 7047258181) (lf 3244397) (lf 8265105215404137693238))) (node (node (node (lf 1946296333) (lf 127556167467020) (lf 1946296333) (lf 1946296333)) (lf 35738221977629) (lf 13724936101522781798452) (lf 8855446040869469945872)) (node (node (lf 12416393365) (lf 828737101985054728) (lf 12416393365) (lf 12416393365)) (lf 892997) (lf 139105000128732) (lf 9297978754052024352796)) (node (node (lf 12953329809) (lf 801722104780570644) (lf 12953329809) (lf 12953329809)) (lf 138003542139083) (lf 3162419) (lf 1117005965339246632)) (node (node (lf 12148170901) (lf 990899677409542212) (lf 12148170901) (lf 12148170901)) (lf 16040911047) (lf 3187075) (lf 927847081589669952)))) (node (node (node (node (lf 1204359) (lf 1135020364117164104) (lf 1204359) (lf 1204359)) (lf 31339772813337) (lf 7315742763) (lf 6641530507245635469328)) (node (node (lf 1204243) (lf 1044940128051331110) (lf 1204243) (lf 1204243)) (lf 11806492703664705568800) (lf 16577781943) (lf 7084360455804573614104)) (node (node (lf 85837127663781805736280076) (lf 1044909887320457224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5302198289) (lf 8658034801) (lf 8855364982673246896156)) (node (node (lf 57728185999369) (lf 134148204101674) (lf 57728185999369) (lf 57728185999369)) (lf 14832853149) (lf 3178821) (lf 1135002771931070510))) (node (node (node (lf 4764803079) (lf 9298167932724164952142) (lf 4764803079) (lf 4764803079)) (lf 66524816023577) (lf 16040943823) (lf 1116971880478474256)) (node (node (lf 10268876947) (lf 105015708975160) (lf 10268876947) (lf 10268876947)) (lf 963883583311200390) (lf 8389615723) (lf 927825091357114392)) (node (node (lf 1319067) (lf 828753594659684364) (lf 1319067) (lf 1319067)) (lf 63227757748243) (lf 3285391) (lf 1135006070465789992)) (node (node (lf 1581201) (lf 1044932977333436466) (lf 1581201) (lf 1581201)) (lf 942183) (lf 3318163) (lf 9298167918430513791028))) (node (node (node (lf 84122371432583) (lf 105012488142856) (lf 84122371432583) (lf 84122371432583)) (lf 94905178124558541550600218) (lf 7718199347) (lf 8855301925681393827856)) (node (node (lf 12282159251) (lf 122608700719172) (lf 12282159251) (lf 12282159251)) (lf 1053962173398212802) (lf 70926889558077) (lf 1080949679992406044)) (node (node (lf 4362346521) (lf 7248248844) (lf 4362346521) (lf 4362346521)) (lf 1843415) (lf 3359007) (lf 1008911876090232872)) (node (node (lf 1089973376486105234) (lf 1044942872669356092) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 16443580645) (lf 3457393) (lf 8265006138411358617658))) (node (node (node (lf 5301723147) (lf 134153237331980) (lf 5301723147) (lf 5301723147)) (lf 11658900736126696718364) (lf 16980549875) (lf 6862891440528599253016)) (node (node (lf 1269787) (lf 1098953083653816328) (lf 1269787) (lf 1269787)) (lf 892941) (lf 2105595) (lf 8855274910680699322396)) (node (node (lf 352291) (lf 8560172037099036901396) (lf 352291) (lf 352291)) (lf 9224371956933029609626) (lf 3326259) (lf 1008926169741606952)) (node (node (lf 134702591025301) (lf 1098987168515063878) (lf 134702591025301) (lf 134702591025301)) (lf 15503777959) (lf 3539325) (lf 1135012667535720512)))) (node (node (node (node (lf 1409359877) (lf 1008926169741606984) (lf 1409359877) (lf 1409359877)) (lf 66524816023607) (lf 137454927306954) (lf 8264843985735028801552)) (node (node (lf 3422773267) (lf 105015708942378) (lf 3422773267) (lf 3422773267)) (lf 680003) (lf 13872528070710259515448) (lf 8264961083723387158552)) (node (node (lf 121506840682645) (lf 8560172030501967134728) (lf 121506840682645) (lf 121506840682645)) (lf 794697) (lf 17249050873) (lf 9298167905236374257692)) (node (node (lf 10994736874783047434250) (lf 990889780730888242) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 16980353181) (lf 3293509) (lf 7084387492795500675124))) (node (node (node (lf 13355786375) (lf 9298240000213807661152) (lf 13355786375) (lf 13355786375)) (lf 136901614297269) (lf 1974385) (lf 8855220860888101011472)) (node (node (lf 10537345173) (lf 945860937456959544) (lf 10537345173) (lf 10537345173)) (lf 4899528773) (lf 16980599027) (lf 1134990677303164952)) (node (node (lf 1269911) (lf 91266713174028) (lf 1269911) (lf 1269911)) (lf 1810643) (lf 3326217) (lf 1008906378532012072)) (node (node (lf 1466419) (lf 990893079265771576) (lf 1466419) (lf 1466419)) (lf 1925349) (lf 3162467) (lf 9297996782744185028662))) (node (node (node (lf 83572548509830) (lf 105015306240012) (lf 83572548509830) (lf 83572548509830)) (lf 1126004372998078618) (lf 16577880243) (lf 981863889644355600)) (node (node (lf 31337759285257) (lf 1044946177043005514) (lf 31337759285257) (lf 31337759285257)) (lf 8634058124478159274122) (lf 68726792364093) (lf 6862999529118679597084)) (node (node (lf 6510092321) (lf 107759387836428) (lf 6510092321) (lf 6510092321)) (lf 15101255833) (lf 3162407) (lf 113254932742184)) (node (node (lf 31339638579221) (lf 1044956066809086012) (lf 31339638579221) (lf 31339638579221)) (lf 1892455) (lf 3277173) (lf 927843783054786618))) (node (node (node (lf 11745239183) (lf 105013293056020) (lf 11745239183) (lf 11745239183)) (lf 516151) (lf 16712114405) (lf 8855139800492854706200)) (node (node (lf 10537361555) (lf 747672312182259720) (lf 10537361555) (lf 10537361555)) (lf 7315628045) (lf 2105535) (lf 7600923335263932383260)) (node (node (lf 15302295684) (lf 990873289130475540) (lf 15302295684) (lf 15302295684)) (lf 53332555816989) (lf 3391803) (lf 1117015860944044072)) (node (lf 31339772796967) (lf 62129453998121) (lf 3506559) (lf 9298086860234290741312))))) (node (node (node (node (node (lf 155659) (lf 9150666030031676768320) (lf 155659) (lf 155659)) (lf 9076653869361651925158) (lf 136905372803301) (lf 6641512492847125954576)) (node (node (lf 13892706439) (lf 990896931314827284) (lf 13892706439) (lf 13892706439)) (lf 1564847) (lf 9298276040563618513076) (lf 83567715876888)) (node (node (lf 12550627467) (lf 801715507710803976) (lf 12550627467) (lf 12550627467)) (lf 1071978770998018190) (lf 2023615) (lf 927827290380369948)) (node (node (lf 100067236438150) (lf 1044926379994873894) (lf 100067236438150) (lf 100067236438150)) (lf 6510321693) (lf 3375425) (lf 6863008546213539004462))) (node (node (node (lf 1122437) (lf 1135030259721961544) (lf 1122437) (lf 1122437)) (lf 35737953542169) (lf 7584210991) (lf 864770297587630096)) (node (node (lf 14161436819) (lf 882810542271004722) (lf 14161436819) (lf 14161436819)) (lf 1613893) (lf 16712114409) (lf 9297996766251510611992)) (node (node (lf 120956816408724) (lf 9003056017858387312648) (lf 120956816408724) (lf 120956816408724)) (lf 925713) (lf 17249018049) (lf 864786790262095912)) (node (node (lf 61026049777679) (lf 882803390747803698) (lf 61026049777679) (lf 61026049777679)) (lf 1843423) (lf 3293511) (lf 8855301945472603127860))) (node (node (node (lf 13745036271623) (lf 860278797419986952) (lf 13745036271623) (lf 13745036271623)) (lf 864792845495992472) (lf 17248952553) (lf 9150395787665754980368)) (node (node (lf 12147990677) (lf 134153237332028) (lf 12147990677) (lf 12147990677)) (lf 57729259986953) (lf 16846250203) (lf 9298239960631389061144)) (node (node (lf 1564815) (lf 1098976173398310924) (lf 1564815) (lf 1564815)) (lf 2007237) (lf 3293461) (lf 981886979388424232)) (node (node (lf 92487031301390908245950482) (lf 8560172056890246201400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1089999768121016514) (lf 3309929) (lf 1080963973643829302))) (node (node (node (lf 13624270987) (lf 122608700391436) (lf 13624270987) (lf 13624270987)) (lf 33539064504349) (lf 68727597867061) (lf 8265069165716397735952)) (node (node (lf 10330428900450345582600) (lf 127556167499880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 6241738765) (lf 140754468946164) (lf 9297969746852769595420)) (node (node (lf 10805780625) (lf 127550597431308) (lf 10805780625) (lf 10805780625)) (lf 136354475983000) (lf 3309867) (lf 136347495497768)) (node (node (lf 64325524299797) (lf 8560181070686570725444) (lf 64325524299797) (lf 64325524299797)) (lf 16577798375) (lf 3449251) (lf 9150666026733141884986)))) (node (node (node (node (lf 1138821) (lf 1008919572671742024) (lf 1138821) (lf 1138821)) (lf 1515577) (lf 136355549880550) (lf 8855121781696298680336)) (node (node (lf 9731956873) (lf 860288695038050342) (lf 9731956873) (lf 9731956873)) (lf 11806208975238779568160) (lf 7986667575) (lf 1116976278524985368)) (node (node (lf 51131384569877) (lf 882780298319200264) (lf 51131384569877) (lf 51131384569877)) (lf 647185) (lf 8658067569) (lf 1116978477548503068)) (node (node (lf 31338833174537) (lf 1044926380263669798) (lf 31338833174537) (lf 31338833174537)) (lf 139103322218715) (lf 3506497) (lf 1008901980485648430))) (node (node (node (lf 1105927) (lf 8855401038958056620110) (lf 1105927) (lf 1105927)) (lf 66524279119897) (lf 16175194343) (lf 981863889644093456)) (node (node (lf 10182836929063844724740) (lf 1044940128856637490) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 98531217785703672605851654) (lf 16712016057) (lf 8855301930079440338968)) (node (node (lf 221207) (lf 81367887151116) (lf 221207) (lf 221207)) (lf 7584096273) (lf 3162371) (lf 864790088797028392)) (node (node (lf 1581231) (lf 945853785531105330) (lf 1581231) (lf 1581231)) (lf 12987084341976450695200) (lf 3490135) (lf 1080962874132201524))) (node (node (node (lf 40134926082057) (lf 882810539452432392) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 7852679219) (lf 864770298124697616)) (node (node (lf 5838675991) (lf 1044942878508122180) (lf 5838675991) (lf 5838675991)) (lf 7047028745) (lf 68727732084845) (lf 963856087935942684)) (node (node (lf 4362346525) (lf 101162317971468) (lf 4362346525) (lf 4362346525)) (lf 12618104422856248672278) (lf 3490073) (lf 927847081589604392)) (node (node (lf 133602945179827) (lf 1044936275868319800) (lf 133602945179827) (lf 133602945179827)) (lf 7852630117) (lf 3211631) (lf 9150593966940080570422))) (node (node (node (lf 9887580933094851559428) (lf 12818677772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 68723839311925) (lf 13724936103172250566708) (lf 9150593946049359642640)) (node (node (lf 10805780617) (lf 74770817318920) (lf 10805780617) (lf 10805780617)) (lf 565261) (lf 140754468896988) (lf 7084387479601361141788)) (node (node (lf 15100813457) (lf 882786895388966932) (lf 15100813457) (lf 15100813457)) (lf 121510733373595) (lf 3227955) (lf 981902372551442472)) (node (node (lf 16443154611) (lf 1044942872938086468) (lf 16443154611) (lf 16443154611)) (lf 16040911015) (lf 3219847) (lf 1008911876090298432)))) (node (node (node (node (lf 1204363) (lf 1008923970718318664) (lf 1204363) (lf 1204363)) (lf 66524279136309) (lf 7181262891) (lf 6862891436130552741904)) (node (node (lf 3422724115) (lf 105014501408806) (lf 3422724115) (lf 3422724115)) (lf 1153027620231119008) (lf 16577650871) (lf 810731500642664472)) (node (node (lf 85837127663780156267462668) (lf 74774038937608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7584096335) (lf 8658034753) (lf 9298086840443081441308)) (node (node (lf 1333122668064743462) (lf 8117396152626348228658) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 16980386013) (lf 3195205) (lf 8855446057362144362542))) (node (node (node (lf 9597689991) (lf 9150666037728258162766) (lf 9597689991) (lf 9597689991)) (lf 66524279021593) (lf 16040911055) (lf 1134986279256391696)) (node (node (lf 99516339626131) (lf 882810542673657912) (lf 99516339626131) (lf 99516339626131)) (lf 1035941177349128326) (lf 8389615707) (lf 1008889885857742872)) (node (node (lf 1319063) (lf 91263491948556) (lf 1319063) (lf 1319063)) (lf 12470512453668770955282) (lf 3293443) (lf 837769590141796392)) (node (node (lf 1974465) (lf 1098976173398786098) (lf 1974465) (lf 1974465)) (lf 942187) (lf 3375457) (lf 9150666023434607001652))) (node (node (node (lf 84122371432581) (lf 1098983321566609416) (lf 84122371432581) (lf 84122371432581)) (lf 138001260109979) (lf 16577896691) (lf 9150449830861283524624)) (node (node (lf 12282159239) (lf 1098986074036666436) (lf 12282159239) (lf 12282159239)) (lf 981897982089117834) (lf 68727329366109) (lf 1116978477548240924)) (node (node (lf 6509830169) (lf 909834881834975244) (lf 6509830169) (lf 6509830169)) (lf 2040023) (lf 3440927) (lf 1080969471201902632)) (node (node (lf 1089973376620322962) (lf 107759387836476) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1908965) (lf 3482023) (lf 8855301948771138011194))) (node (node (node (lf 5301723143) (lf 860278798225293332) (lf 5301723143) (lf 5301723143)) (lf 1564735) (lf 139104664576181) (lf 7084252369413516525592)) (node (node (lf 3959660571) (lf 7231790284410349322248) (lf 3959660571) (lf 3959660571)) (lf 7315628101) (lf 2105591) (lf 9150422815860589019164)) (node (node (lf 417827) (lf 882786898073387028) (lf 417827) (lf 417827)) (lf 1810525) (lf 3424567) (lf 1080983764853276712)) (node (node (lf 16443154581) (lf 1099005860212736104) (lf 16443154581) (lf 16443154581)) (lf 1908841) (lf 3383707) (lf 8265069192104676802624)))) (node (node (node (node (lf 4630585349) (lf 1080983764853276744) (lf 4630585349) (lf 4630585349)) (lf 31339772715033) (lf 7584194667) (lf 9297861653864642740240)) (node (node (lf 5570453523) (lf 107764957872170) (lf 5570453523) (lf 5570453523)) (lf 1614019) (lf 13872528070710259417144) (lf 9150404799263056248856)) (node (node (lf 87971467575444) (lf 9002893888271801679880) (lf 87971467575444) (lf 87971467575444)) (lf 925769) (lf 17249050865) (lf 9150666010240467468316)) (node (node (lf 10994736881380117200906) (lf 97863783120946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1135030266232520860) (lf 3342661) (lf 837768491569725492))) (node (node (node (lf 13355835527) (lf 9298276037806919712880) (lf 13355835527) (lf 13355835527)) (lf 136902151184567) (lf 62129856946281) (lf 9150368766067990708240)) (node (node (lf 10268876933) (lf 105015709368376) (lf 10268876933) (lf 10268876933)) (lf 57729259987013) (lf 16980599019) (lf 8855364980474223640600)) (node (node (lf 1269903) (lf 107756703268876) (lf 1269903) (lf 1269903)) (lf 1728709) (lf 3178765) (lf 1080963973643681832)) (node (node (lf 32439284441139) (lf 1044936275599523896) (lf 32439284441139) (lf 32439284441139)) (lf 1990885) (lf 3195235) (lf 864791188845625398))) (node (node (node (lf 83572548509828) (lf 105015708942348) (lf 83572548509828) (lf 83572548509828)) (lf 137451705688218) (lf 16846315699) (lf 1008885487811231760)) (node (node (lf 84626873552489231146975240) (lf 1044950575089516626) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 614469) (lf 114852675792889672658419772) (lf 7084360458003596869660)) (node (node (lf 10805813401) (lf 1098986069003108364) (lf 10805813401) (lf 10805813401)) (lf 2040033) (lf 3424553) (lf 117653516124200)) (node (node (lf 64325255864371) (lf 120953527566396) (lf 64325255864371) (lf 64325255864371)) (lf 7449944167) (lf 3309941) (lf 1008908577555415098))) (node (node (node (lf 13892722831) (lf 882810540257738772) (lf 13892722831) (lf 13892722831)) (lf 516143) (lf 136905641205941) (lf 9297861658262689251352)) (node (node (lf 10537361547) (lf 882780298319052808) (lf 10537361547) (lf 10537361547)) (lf 1695823) (lf 2056439) (lf 8265006121918684200988)) (node (node (lf 1368103) (lf 9003001981259928535060) (lf 1368103) (lf 1368103)) (lf 8389369947) (lf 3440955) (lf 1135030259721961512)) (node (lf 93696104730989123407855638) (lf 66527500509225) (lf 3539327) (lf 8855401031261475225664))))) (node (node (node (node (node (lf 548875) (lf 9298239982621621616704) (lf 548875) (lf 548875)) (lf 9076653869361651925142) (lf 1117024664621465828) (lf 7084234350616960499728)) (node (node (lf 13892968591) (lf 1098983322371915796) (lf 13892968591) (lf 13892968591)) (lf 1581121) (lf 8121147479) (lf 927825091356852248)) (node (node (lf 14698373275) (lf 7231952413996934955016) (lf 14698373275) (lf 14698373275)) (lf 647241) (lf 1958079) (lf 981870486714122268)) (node (node (lf 126456052433063) (lf 91266713354278) (lf 126456052433063) (lf 126456052433063)) (lf 68725987057693) (lf 3408193) (lf 7084387489496965791790))) (node (node (node (lf 13221568645) (lf 1117024657037197384) (lf 13221568645) (lf 13221568645)) (lf 66524816023605) (lf 7449960527) (lf 79169669365776)) (node (node (lf 1220629) (lf 891817741525762098) (lf 1220629) (lf 1220629)) (lf 11953940559313576148996) (lf 16712114361) (lf 864774696171208728)) (node (node (lf 120957017759892) (lf 1098953083654602760) (lf 120957017759892) (lf 120957017759892)) (lf 7584096329) (lf 17248952545) (lf 95662343831592)) (node (node (lf 11142328850567594819598) (lf 891810590002561074) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1827035) (lf 3293523) (lf 9298023803242437673012))) (node (node (node (lf 22541666230281) (lf 860285394489851912) (lf 22541666230281) (lf 22541666230281)) (lf 1116998273120780468) (lf 140753663541480) (lf 9297969740255699828752)) (node (node (lf 6641530511650192507012) (lf 891820491177246788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7047028805) (lf 16846250171) (lf 837755296490520604)) (node (node (lf 8191210140627507527822) (lf 101159096745996) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1613973) (lf 3326229) (lf 1080966172666970152)) (node (node (lf 92487031319405306755432466) (lf 882806689282687032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7315726437) (lf 3342697) (lf 1116992771199664182))) (node (node (node (lf 13624369291) (lf 120959097602060) (lf 13624369291) (lf 13624369291)) (lf 68723570860085) (lf 112434676557187077582389300) (lf 8855364976076177129488)) (node (node (lf 10268893321) (lf 134153237332076) (lf 10268893321) (lf 10268893321)) (lf 7315480589) (lf 1153060609606975708) (lf 6863008536317934354460)) (node (node (lf 12953329817) (lf 134148204101644) (lf 12953329817) (lf 12953329817)) (lf 104576584825608357357895706) (lf 3326251) (lf 138546787188776)) (node (node (lf 12416622771) (lf 891820485607211076) (lf 12416622771) (lf 12416622771)) (lf 15638257863) (lf 3506553) (lf 9298239979323086733370)))) (node (node (node (node (lf 1204357) (lf 1080977167783411784) (lf 1204357) (lf 1204357)) (lf 35737953558581) (lf 136355549880548) (lf 9150269686876188377104)) (node (node (lf 10805715081) (lf 105014501015590) (lf 10805715081) (lf 10805715081)) (lf 96718788228421268288241696) (lf 16712130743) (lf 1134990677302902808)) (node (node (lf 51131384569869) (lf 891787497708158984) (lf 51131384569869) (lf 51131384569869)) (lf 6510207049) (lf 8658067553) (lf 1134992876326420508)) (node (node (lf 57728185999399) (lf 101159096746026) (lf 57728185999399) (lf 57728185999399)) (lf 123709890977949) (lf 3522881) (lf 1080959575597318190))) (node (node (node (lf 1006706695) (lf 8855446074954330406990) (lf 1006706695) (lf 1006706695)) (lf 35737953443865) (lf 16175194319) (lf 1008885487810969616)) (node (node (lf 10182836931262867980292) (lf 105015306715186) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 98531217821732469624815622) (lf 9445854497302812360888) (lf 9150449835259330035736)) (node (node (lf 221199) (lf 81371108376588) (lf 221199) (lf 221199)) (lf 1728595) (lf 3187075) (lf 98960878764072)) (node (node (lf 1433745) (lf 8560280139982768406578) (lf 1433745) (lf 1433745)) (lf 15101304993) (lf 3391835) (lf 1116991671688036404))) (node (node (node (lf 79791760605864921497911300) (lf 891817738707189768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33539064487979) (lf 7986896947) (lf 7600923328666862616592)) (node (node (lf 5838921751) (lf 107764958199876) (lf 5838921751) (lf 5838921751)) (lf 129207314800843) (lf 68727732019261) (lf 981870486713860124)) (node (node (lf 6509830173) (lf 107756703416332) (lf 6509830173) (lf 6509830173)) (lf 12618104422856248573974) (lf 3490077) (lf 963875879145439272)) (node (node (lf 837769598330101906) (lf 891820483057057852) (lf 837769598330101906) (lf 837769598330101906)) (lf 7315693637) (lf 3285391) (lf 864793387868880954))) (node (node (node (lf 3154255887) (lf 7248535564) (lf 3154255887) (lf 3154255887)) (lf 68723839311901) (lf 16712114419) (lf 9298275985030361579536)) (node (node (lf 12416393353) (lf 1044909887320064008) (lf 12416393353) (lf 12416393353)) (lf 893021) (lf 1007735) (lf 837755297430192156)) (node (node (lf 15101075617) (lf 990873288056471572) (lf 15101075617) (lf 15101075617)) (lf 120410684874907) (lf 3277107) (lf 1080981565829988392)) (node (node (lf 12416622741) (lf 9003056050843736145988) (lf 12416622741) (lf 12416622741)) (lf 16577781959) (lf 3391869) (lf 1080969471201968192)))) (node (node (node (node (lf 873778601320824964) (lf 1080981565829988424) (lf 873778601320824964) (lf 873778601320824964)) (lf 35737953558569) (lf 16040943819) (lf 7084252365015470014480)) (node (node (lf 5570207763) (lf 1098983323579875366) (lf 5570207763) (lf 5570207763)) (lf 565315) (lf 2039929) (lf 7084369463003828371480)) (node (node (lf 85837127663781805736230924) (lf 7305793433487435923464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 6510206993) (lf 8657969217) (lf 8855401011470265925660)) (node (node (lf 10920940896786378440712) (lf 882803388063383602) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 15101304989) (lf 3227973) (lf 6863008549512073887796))) (node (node (node (lf 10134560903) (lf 9298239990318203011150) (lf 10134560903) (lf 10134560903)) (lf 106115288719541) (lf 16040714415) (lf 783705504831881232)) (node (node (lf 10537312403) (lf 891817741928415288) (lf 10537312403) (lf 10537312403)) (lf 1035945575395639430) (lf 8389615675) (lf 1080947480969412632)) (node (node (lf 1319055) (lf 882796790993436684) (lf 1319055) (lf 1319055)) (lf 14698569875) (lf 3178761) (lf 864791188308672552)) (node (node (lf 1974417) (lf 882806686598266936) (lf 1974417) (lf 1974417)) (lf 106994141370981130044981282) (lf 3490145) (lf 9298239976024551850036))) (node (node (node (lf 79174032212100) (lf 105014500835340) (lf 79174032212100) (lf 79174032212100)) (lf 104466155454618) (lf 16846332147) (lf 9298023783451228373008)) (node (node (lf 14429905047) (lf 1044943978019749958) (lf 14429905047) (lf 14429905047)) (lf 1053955576127045770) (lf 68727329366077) (lf 1134992876326158364)) (node (node (lf 4362346513) (lf 990899676335603724) (lf 4362346513) (lf 4362346513)) (lf 1761433) (lf 3490079) (lf 1116998268757737512)) (node (node (lf 1482805) (lf 1098986069003108412) (lf 1482805) (lf 1482805)) (lf 2007269) (lf 3539313) (lf 9150449853951027707962))) (node (node (node (lf 9731956875) (lf 105013292908564) (lf 9731956875) (lf 9731956875)) (lf 532543) (lf 16980582645) (lf 702645109585575960)) (node (node (lf 6107144219) (lf 8559955857719852957704) (lf 6107144219) (lf 6107144219)) (lf 6241689613) (lf 2105583) (lf 9297996768450533867548)) (node (node (lf 1482885) (lf 9002893894868871446548) (lf 1482885) (lf 1482885)) (lf 6510321755) (lf 3506487) (lf 1135026961187029032)) (node (lf 1098979476296319124) (lf 66528037642313) (lf 3408255) (lf 8855365002464456196160)))) (node (node (node (node (lf 1409392645) (lf 1135026961187029064) (lf 1409392645) (lf 1409392645)) (lf 66524279136297) (lf 8389533805) (lf 783705503087001616)) (node (node (lf 12013707411) (lf 127556167467050) (lf 12013707411) (lf 12013707411)) (lf 1630403) (lf 16712130793) (lf 9297978751853001097240)) (node (node (lf 990879889489084564) (lf 8560181037701221892104) (lf 990879889489084564) (lf 990879889489084564)) (lf 598033) (lf 17249050849) (lf 9298239962830412316700)) (node (node (lf 1433647) (lf 7748515314347014651954) (lf 1433647) (lf 1433647)) (lf 794719) (lf 3162439) (lf 9297996781644673400884))) (node (node (node (lf 13355901063) (lf 107764958093380) (lf 13355901063) (lf 13355901063)) (lf 106115288703129) (lf 7584194665) (lf 7084360451406527102992)) (node (node (lf 12147957909) (lf 1098983324787834936) (lf 12147957909) (lf 12147957909)) (lf 40136939708425) (lf 16980599003) (lf 9150512885654113337368)) (node (node (lf 1564827) (lf 882803388063301644) (lf 1564827) (lf 1564827)) (lf 1810629) (lf 3440913) (lf 1116992771199516712)) (node (node (lf 32439284424723) (lf 101162318004280) (lf 32439284424723) (lf 32439284424723)) (lf 1925351) (lf 3342691) (lf 8265006136212335362102))) (node (node (node (lf 2885787659) (lf 12818284556) (lf 2885787659) (lf 2885787659)) (lf 35738222026805) (lf 16309182643) (lf 1080943082922901520)) (node (node (lf 10330428900450345598996) (lf 1098993770618060882) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 893003) (lf 114852675792889672658288700) (lf 810733699665920028)) (node (node (lf 10805813393) (lf 111057922768908) (lf 10805813393) (lf 10805813393)) (lf 1843353) (lf 3162411) (lf 119852807815208)) (node (node (lf 33538661834773) (lf 1098999263142838332) (lf 33538661834773) (lf 33538661834773)) (lf 7047274567) (lf 3252619) (lf 1080966172667084858))) (node (node (node (lf 11745222795) (lf 891817739512496148) (lf 11745222795) (lf 11745222795)) (lf 1581247) (lf 16980549861) (lf 810731499300388888)) (node (node (lf 12550643867) (lf 74774038790152) (lf 12550643867) (lf 12550643867)) (lf 1071978770998051014) (lf 2056431) (lf 8855301932278463594524)) (node (node (lf 30239724216359) (lf 1098959680724369428) (lf 30239724216359) (lf 30239724216359)) (lf 6241869853) (lf 3506491) (lf 1117024657037197352)) (node (lf 93696104730989123407757334) (lf 108807456308923179341512744) (lf 131948912115747) (lf 8855446067257749012544))))))
set_option maxRecDepth 524288 in
private def p14423 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x442542c09f039d2a0e07f8120891b12340fe45f386e604f4181411381ea12dc2f9811284f309e42ac83a304a203240dd82068acb00242b24a6d82c629b2526ca4d0525008e01185c3002d2a062a48589052517d60a685f10b1a12e42fa4a33872e28ca2f2c16d0a3e17922fec1630a4e17f253fc291022629f62a7858c8733147c1cc4a7b87aa102a53cc0cb01c529de080812281f703ec05b812094eb13d427e84e894e7147c26084e894e30d7c02d445b88b61422537c16114650e3625f838d09d117c613785f094db149c1d84a6b852229a62708a678b5e161a532c14101e1298e1478a4d8baa038a515c0d30411289606882068be713842a8c5510be5286623984e2942f034410449f7807206223dac431088d1ebe1f481888d3b03bc02d4645819a038a2f8c51105210e660b18399076117362e685f08bfb0e5c1d845cd8f5e0c7c2e645fb82020dca2fcc3f3053d17de09e809086cf03dc1c084b506cd17d61c383a88be31ed418e87ae8bdf00940bd45ed87a6102a2ebc58f0bad17ae0b683b08bcb0e541d845db804a17122eac54d0b19174e2e180568b9f0e5c08f45cd836e19122e5c1b300b5159e2b385208b8b0f540bd45c3806a00dc0a345538262154a2dfc3d114a9143e2178446873f143c1c3839e8b7b0b142e245b9803a28aa2d9ca430d390e961d28a188b6309dc50b45918532170a157c0210b95049e28d8126838305d40e0429384ee0a4a0cec1730339066e0b9819a83ff0a64157418184f607fa0b8c1710301069e13e81a6838f05d40e341c382ea070a1d0c27713ed0a3e13b828e851b09dc14642ad85320ab21b3c3a106cd131e2c884c68b1f16442c741318b7204c22a7c5b90a9d160e2dc85b08a9b16e42a645818b06160229dc5830a7515ce2c18572801316cc00445a78b66169a2ddc5d50ba516ae2f285aa8b5f17c42f745a98be216ba2bdc5f10af50e8e2fa83a28af317d42d445598bea15e22abc5cf0bb510a62f684288a5b17ac296434f8bd60d3a278c5fd09e115562fb84f08aa717ec27845358bf213c2214c5cd08510ede2de83b68a5b16ec1db45218b7e0eda098c5570261131e2ac8130875b155409843a38aa604c2004c53500110d3e296800884a309e4128425384f2094a1a6c3a306990cd61d1834e85370a6c19a439f873e0eb21d4c15b14990a5613f8294874f0a042904339882a289207cc27901f10c1614084c683570a140d542a9853a0aa216dc2a105b50b5615082d485a70a84169430187520c0217fc3a905fd0ade1d48304840b0a0c102420985060822105c28304150966140825884af0a0412b42a385460ce214fc29f056d080e1418202840f0a0c10342b9853e0ae215ac29f05690ac614f82b085670a7c15942d785420b5a16cc2a105b10dc61d3837086e70e9c1b943b1874a0ec2508c3d71421282e1418a0a8a9317942a44a6180420a9a52fc0af14bb28741534485878212122aec5e50ab916b62dc85ac8aeb17942ba4a5b81fe047252cc185030e002c52bc3b902f529562348a53854e166e2cd85dc94a3025439f4a4f8a8a17721f8c3f107d212ba041c08300fe005a153c297054d29361cf851907591a6652686990d0a086439c4699845e1a62526c6a70f7a08743a545518b22154251ec15b1479292e0b280f094930fa42054a47885a10ac1e24a458506034410145e38bca178a521ca43148a1a0c10d8680948b08cc1108736948708d410f82310d2d1cfe14b8021015a2874153469d8e7e1a72520c51d09c928fe35c80470cc128f61cf8519075a16dc148425b8502096a3e0c133027603c22b3c5830acd1cfe3e0822f04321cfa3e0c757043a1f0234ec69d0d1a085c3574a3b87e20fb428441c582ea071251cc15d01e11486260825a852b148414a46998d32085c35345c587be00cc20080510a7317142d98538946f0fa40c3416784fe059c14a425d8502097251ac28109820972519c0ff024528c6285846509bd28be1e58400945b05cc02f819c94570b2c1e582a6945300a40634a278502115c22c8258944b05cc031819c8b3716cc2cd4a2387b200ac0bd4a2187ae12122a2c5b30a89287e22284430a1128762ce85478b06151a50dc27f0a5605bc14a4a198a560ec250bc511051d28460fa8a10942b150c2b5c5eb0ad5284e0f78a11805205ea507c07d012107f613d81fc8ad317d42b444bd8272051404844bb897a12ec1e245df84fe0a522dbc58d097316e42db40f9897203e4128412788ee139a092c1250266049a2e5c1e3012a02ba2cbc5970bbe172a506c4d708d514ce29985db08d5282e24a80d7040d282622e84c903a5179e04b80ae8b4b033424380e30ab7127402ec54d0b72179a02dc05d0016016a254c49f09521422263c4c704b113b62008a090ab513ae27584f309d90c0e1d483028b3f16cc2d2452f8a5e167a504c5eb0b81157e2f5855e8b870f7c15645318a62170a2b7c5330add168629885a0940f17ac2ad4a058ada15862ef85608a8317542a040d381aa034c00b429184ee0a4210ac215044e083c111873e842b08543e082110ead085610a822b0e6d280e09a813b024513e627d84f90232046c0a34a01826e04f409142f79402254c17b89dc94030be417a895093ff26f421f89be93fb2084191865e93f70c6c18f83070cc927e618e8321061620324fbc15b051d) (q (ReplayFast.packedGroup 6 0x22dc03488ba82870a141418187077e061400883db0782004c016818b111a236446f80698286140409f82ad03fe0bf41a582d700d107d60ba8297050a0a0c0c383bf030a004452c81d707b600b40c582a70b2614bc2b5852d03ea223444388a3118a025436e41f5916e226c156841505fa0b5c45c41bf8332075c141827f089a06fc124849714a906fe23081f6833305d414b81ef142222dc44d88bf11661134127806311720b5c17e8591028714bc2c982a6801305d40c5879d109e0a5c1428283030e0efc0c2801107b600b40a18139001222dc44d80f1142222fc459844d049e018c45c82d705fa16442d083b7082622f2004c0d903161e744278285050629640eb818707720614008802d142622340048a5110fd00260ba801d052e0efc1ed853d10ee21ec443824f089a002404e888300c6220416b82d906d20bf4442859109b2036e29985a280c710542b38338801321dc0ba81c70ae2167c00482ad00c60bf416b8880817f00740c5879d05c6213c14b82850506061c1df818500220f6c1e08013005a215c4458501027e229c44c8173054e164c29782ad03fe0bf41a582d711521054031852d069e0ccc455806985460cec1b9405185c6222c3ce818b09f60a0c282828504fe08344478185030e296442b802d07b601444538847003a064c03485bd01b2036c2d9885110f101a6106814302720a0c13f8499148622444584051909e08340a18139050609fc420801d032602fc034819900a214ec2e38a2f0932290c0788a1110e506660c9801d02ea0a5c106828109f60a0c282828504fe036406d8221043216cc51787250e8612bc2e081bf03ea0d3c0cc8876817f083414084fb0506141413f87350e6e02fc2d98681095e11e406d81f50e82098c43d40bf828604e405f80f080d3064c00e8175052e08340a1828102720a0c13f889300a214dc29d85c7145e290c10d80f101721d0c36481bf00d20d3a449c193003a05d414b820d050213ec141850504fe036406d8221043216cc5178743095e17040df81f5069e017c43b484190820be4429488f85c61e7442681930316231c4458283050a296444788930b7a00644304893841a050c09c828304fe126452188d5112307d4078488f841a13ec141850504fe036406d85b310fa214650884ae909f0af4165884e85c7239444588cd113e05cc0c588d70f3a214415f8033052e0a0c1428413030a061c42b8011077e0f6c45682e311b60b5c16c82fd055a16841db845305ea23741b488e09117222c46683cf11c92236141828503e22962445c3c70796233a444c05d01bd21d6554872a8a7b0364528406d8a7a01b2435c28304fe2a9a406c59f101a0b5a42bc28105060a140c2801303aa0f040c3484585f221aa406c2fd05591eee0ed87bb050a0a0c1dc81868f77076c0a2850703160adc27d81390552009c25e840d067e0ec2206c40d13f62034186865c83170a0c14283f30082062a375c283050a28da22fc03b053d03ae0758248814b029422f81d48dcf009c15441db8f7621d442b81db0a020a0427d8139027e2254447811d1112042c37586e7111a07c40f3889709ca222c26b824f0ded1bae447889503b6140414084fb04fe1bb4127888b03da225c27284d70e051b9e44781db0a020a0427d86e7042e1b1c12782631116211436b46e7911e076c280828109f60a0c373824f04c6222c375884583da13923ddc1db0a020a0427d828304fe07d40f781eb112e2234445888f112a139444484d7049e1eec3a482170fb11e7e130879e8f2f093c372c41314591b7612781c688d31b7436d82630dc9076e422828105062a84445846903b61e5c447824f111111a6550888b144622445568845050609fc44b889310ea2aac0108aaf0f3211340e285710ad615142ec80ad08d20364119824511192abe55081e31115224e44b8281050609fc54280291126222c0bd81dd07aa2234553caa7048d2ab65118891079e2252555c2810506024c04a81cf11152aa65548217043a1a4a554c67f04321cb2422caab1552050c09c827f155e28441eb887502f6009442284a7155a2232557caab050609fc557836104892abe554889310ea2aac0a184fb0272141413f888d095e0f540bd8025108a2ab607880db0cfe085c3494aab95520a0c13f85cd048e223410d821f0e59224e44b828304fe00a40bd83d511262a9c2e6824709322232553c4fb0506141413f8aa7095d2aa6550888b050609fc0ed889703c6077443a888d154f03ac12241db9542222c141827f142221d40ed888d154b129c1234aa3804a0f5c0bd4aa185020a0c0e881cf077a003c0bd479d85060a1401c81848cb309b42d843198f3a196440683190cb9196619683150cb11e7632f880f062e208222ec6df0f6209a43ce445b88ba116a270c4b709c12a7e08384c906e12a7603b8079002d2a6e07a84b704a10e960b783a495330334243834c822709a408941cb81a6005c0e58206952f0c9c1878712952b0c5438541818442032c24481808f070fdc3c14a93890e126a418c15304da1444112828e8cd320c433683090cd120c6191830d10612a4628884b506fa29aa547c28101fe051a546c04914f1123621b8087056d033e067848c95170cb4411440f8af6161a206c30906460c6c32c40bd881a0ee420740b3816602f400b4a89806205c2543c0a90292) (ReplayFast.packedGroup 6 0x28f43b047bf91de063c474477b8ef6248c0c788fa8ef7064c0c6898c8e4326040c889bc8baf175c390407b80f602423a9c801043e1efa39dc7530e76086c3bd4897809a038a29dc1530a750fb61f6818890db1d1c13086d2901f0c24407484392e60b2447b46798cf2244c163890c8cf30b3416489d28b7f00842df41558cf205523f1c7e306420c743f64713863a0c1c38946ab858e0b044e0415582aa1aaa3ffc9f910411fa628b82928fc71fbc18d87fe8ba3174422047218a2e1102381c479095d1bd609a8141012119e60aa8153029a19e2378c6f504c609bc37846f58fc6098438d4659877a074a32bc65704c609bc37a46578e4209843f444ef89de195a324c39109c518fe32b82710c7d191e066886d15251876062812489df13bc30b82690c91139e1ca84e68c2b099413387028aa309c42a844ef84c609bc30a42a388ca142c0ab82270cb20a8c549447589de210a072c4ff08ea039452346138c3a09b413786128c3b18741358646912b13fc27b84e48dd71bac32846ef84ce1bba449c4ff09ee2862448c123068604723e9c6fd0fa609a440143eb84c61bba15cc3eb057115e62bc8a98908f1454423488f8fde209c11986b682ab056c0a781550ce91bfe40382710dfd22361f582b088730ee421c47d5900e1bfc13487d488eb11d4520488b84be09ac13686f68d571aac0a486fc8ae703342b9484d8a2a145c41347f5909a0c8418587f488730eec21c47b7944e2882371c7b704de1b8a444c47f0b8d221e135826d0e3d221620b82d68c530c8c1848628819f06f406744c9846613222a8c4b5070203dc2a845ad8b5a1632441c487019a222424e484f87c610222f0c2390bc1037e054826b01bd1326066848702a6145413785b1109e16242d585e30991037e0a4828f0b1216342a4854f01bd154608885511461220611285cc825b081c10280d50311037e09680de8bef10d42fb405d80ba17e22b9c153015209ac2b9487f839a081a406c21b101917860e68a248af315e42f0849c90f7121c24e4879829e185a277c4ef146113762f185af08ca137206bc0d70415137626e84ef09350c0601d830087430e1c13783a090ef032c110886d101907f606581fc866b121c19a48738912088424e45a98aee032c2d4486d80ba038a2d4c54d01c50cce06b8208825716a42c34129895a02f208bc0a901b9045608a8129022d039627f84f706650386072812b01c104b6096811090d714544274857846a1ab2428c68b0eaa086439e484f82a6298a426c7ff06121fda424c04103111b76253824a8ab712242ad86dc908f0a3c151849c86a300fc1a8829e9087142c232849a9083003400880588b6f12240658552875300e401b820a87430ea42db83a0901b122424e45358a6a12722e8c5e30ba107460e880ae8f77057c08e41c7889a02540e345a7812a169a3cec41705b101461e680508dbb0544546466b83de1b721a5c1910695199e1348a9a8be305342f845b9852e16e21d0c5190741066e02f841303350c661f183e50a1107f624481fc86270c4c18c437182020dc2332c03f05650c4e333866506260cac41746658cce1994188866a8ccf0ca4193830f0ccd1cfe01e81468e4b0c6c18f831d0cd51bae3fa83130fd91b9637587250dca0b0448d47258e4a1bae16486ea8e4b1b9448b46eb859a0b0c4f246e5858e0aec48f46dd9422284c1ea886a8d43116c0e945f982a6037a2fbc43307891776033836d05b1171e27b84ff09c516f60b085de8b4f11340e243d787ae07c40bd444b83ca112a2d1c1f11545112e08684d90895168601082a70b2615ac04a81c503021cfa04fc09f03d6074c1de817a8b3f08942b9c0df0baa0a3a063c015018d15c60ad8519052616dc1d445678072016229ac5e30a69112e22585450bcd14ce11a85a480eb14cc2cc407380e601d41a740ad815a1516527846a89bf299c26f4543813e28a2171c44d012a0a9c2c9859d0b3215ac2a382e28a7b06cc125453b890e033428a8233052616242a485ab0bc6038c264c335058a1272083c4c9020e097229cc26f04d21a8229bc511096a29aa290c25f03c603e2240c0410bf1118654b8a950e09116650a81c6826704cc2fb4415895a102a1ffc1c7140a1b921b9c5a70ae10da6281844680a30794028810b0bba15142f3434b87c22a2219cc4fd09ea0cce24084e485fb041412b42e38aae071c157826908d50ab60a68a7e85370274229829a800b00140e342a38b1e17a20fac1c70ae614820f6c515093617a42c7829283b7145414940e981d2016a0e8c34f0a8506fe43682eb10c10666140828308b207b40e8418b83ce2a820c2c281050607ac542414385d622f205fc3bd0782102a034c2690f71018e141827f01de12b4124405188962832027c04f0a720ffa016c3df07fd0076127889c8013076c37587bb03b60144171888b0f3a062c1418285030a061c52c8857005a00441dc83bf07b6075c004884d1092211c4278a13111a210c42a8021012a06fc06c873e80130a141418187077e06140088a5903ae0f6c1dc802d10ae0144171888b0316002446388b5114a227414c82c5142622340ba887d11aa230404a844d049e018c0e388c9101a15c2004c2850506061c1df818500220f6c1e08013005a215c52c805105c6222c3ce818b109e007405f8009033206fc0fa84530286))) (q (q (ReplayFast.packedGroup 6 0x8a411186a68ceb1a14112874a88130fa4204400180420002075c4ad01d519ce1fb83fb0da90fae1f5870e8b3f054c2cf453985de0bc443843eb87d61be223ec5390ce6098c33a447188fa11c41e24769889a0f3426b841308d617642af856b00091cfe0408085016502ae055820a8b3f03342cf403f807e1cfa011c023023d1cde0ae87c102391c8e042801688df140c27b84ae83b3076423744c383b2130a058c1d901611c7e0ec8a2a81cb076407245f783b217da381c1d91539072e0ec81ca81670764059402383b2008a379c1d9148d12ee0ec84ba81a70764069401783b2005a1e2c1d907891bb628e844686df0334071434986de0d220fac095089a07d2071c15301c5096e143825a8c9312fc32445738a2a15ca234c23b08d1020e0ec80828b6f09ec2db46db8baa1ffa2b9c2330ae5037e11280de8c2b08cc435425f84be185236cc51510191b0e179893e8117011c04545ed82d20ec21c6c51f071905860b08a7681bb054402380dc8b9f0d0449245bd82c6173a1c0c8250e120e0440d44018902100450b456f84d21e9a162c14f029a052c32842bd857a243416289d2857b0afc15e89128ac70f4415340f183d603c22a9c52502d705ac2ef44b38a361c0a258c5250b79126e2478208876f12cc25883b688bf122410d849a8443144c11044538a3e17aa06dc3c901b61642150c229046a1732110c3f70441076615081d8840f09bc1034111829a03dc088440f881e199a12dc45f08a508160e48205040613f412d40ff81fe23ba14ac1610529131e1208a1a87e7144c1fc83f288d3072404c43f1891e08141f8812c88bf09bc14444538512222c3cf4451846a08c4358444f8e4a228a200c3ef092a117a1ffc51b1155084e11282130e6d0f2e116872c83e707cc125436b8faa0dac379826f0fcd0dae130871e861b09c43ec42b985e624da0e0c1c112ca07041758958855b0c343b44005849e00140ce42a9885e0ae20eec21f0f31000e22681dd0005000652e800081af125406b429d88320dac16c41678a4a059a145c21914f10a26234888b0c2a1bb213ac27b0196131a12dc13b04b5081e28880f707020ab20e6c4910412082c0e6824a8387070c4b382eb12b9077e0a98a8083b30a7416e41c585e20bbc4ad409d813a114a0e1c2ed05e627c20e0c2ed05e627b20d1c9d30582273a0d0c2eb0389062e1e783cb07a227d2052c23110ad026e361822f10090266247820680bb1454066805d10f500ae01583d90551007605288a5031620fc004828104ea0a0c13f81df116a07ec430801d1182233c44e87b903b21e5c144828b034606842b1856f0382070c04d809908a2113c2a941df814a2294335887d012a077c0eb81f111aa113405288a5003a233c44e83ff10c1077e335887d014a22941408139027e0074460811d10c2077c08586da831717b4200818b114910062f688c10cd621f41408139027e0a1400e840110c117b62f680a5114a007600e88c0814b06fc46780a5118117b645a828105060a1413f87850f0e085c39140a585020a0c0528199030a232c46a805110f9100608e810b0db1071617682e912c105c625285ec80070f840fd818f08021704503856b02e2000c0e245b182e6017c1a744dd83ae288a23dc86905e6238a1c7c511044e16c42c484dd0b0d04860808163071e0482237c47b08de0f12477c15f024523a638486b501521eaa121c2371435059e121816691c30f9c22f455b885e213a262c15f141d0886110855a851f29a414744c3898613141e248df885e0c0a464c07d056d21be1f3840a90c721bc17588c910c523460d787bc90df21bc464c8c911b921be46882ed10dd237601582a891930f6446448db8a46111a46cc42f116d235e01d88cd804a0162464c8c911a2218e179886291930bb4175886e918f0f6c20448c58a4e143a229c453038922fe26b83cd084114ce2f783b913ed0fce0a880470a65010602083f28c431884024867e91771a54023864087e70fcc15a4605809a012c30248b9877e0eec20544578d96011c33b445588ae11542844335819a0cd23c5c2b1111a0fbc2844423884610943c548b387ee1cc2159c8b30ecd00f601e82b281e3034407848b391661cba45bc057006a00ec15b48b38eba1d9431382a30e9522c601d805689bf09b428884df106122b620c82d2915711dc257487f88ee21261cd84ea8ff70e6c3e9c48309d51f461258a0a8163101420184ba8157034412540018162000405546c784c61b1a37dc6fb0fa209a43fd47438d921d6413487428e3f098c38f46f18de21f4a355c8250fda09bc38442bb8d56271415d89c880a3007c028454383d6150a3e3c49110fd07f611081fc8bc312442f04333892a0cca3dec3f3109107d60ba81f48e731ce43e3821f04621ef23e3c7c7042e1fc216fc821103a0dec38542dd85ba0bac17982df12a922a645482eb05e62522454c9c705da2532453c00f002601620cbc1970aba162216ec2dd05c20bb44f442dd92b60b744af48a38ec60c843b0482f85760b1c4ec45d5863a0c6c183882e81c7038c146c5d505190fb601c83ec8e271c4c451446d87a20084529846c91471c14185870a8f9b05b450747538ea6085c11887cc8baf175c3f447398e961d9410d8738913f1d2c3b282330d09226e18e877890db21b43aa43e387c622661ea84089003) (ReplayFast.packedGroup 6 0x13ba104c3cf08420a9a069c2090e961cbc1138764814302840698874842f18a4156862e842711f42a286b104c21a920b6c657087102961b78219014901ee0b6807a839b149c3da404180820732108c39509d5083e15b83e7053d082635387f104561e82042c2b7010a1eba0e6c333056219941f78208810f10dc04341458c4e0c8c3b04087810e06aa09cc6030c6608cc31240e381c61efc0c9818d127104b60968a3681c7252c47581911265034e109820e814308440508693042e1a42050c22f043a1e62047c08f05421ae41158694811f08b43b240638142074a021c08f05060914124850108f204e4335813f023a083446b806306ba051428380d3056e06dc1408283008600ac1ec81a306aa038a069c2850ed606e2047c05b04aa092c0bc824b03ce092446b808f011a009442088cd0ace125406985c30752073427a850308361da434685ea89470bb44ea44398d3e1f5c134880887b31bc438a86fa86930e740d0425584aa0c061ec86e684ab128c02d81af011e02340db8025069209142f785331082229c46680d30b2e170c32c8255020e10e43ce8300861f0c3c3f982710df10d2602d808f03de23342e182dd1082168c20c82d90bba0d22255c7f107f21fba187c26d04d61c3a071c1b70fc6038c2b88321070620a2071c0e30d69095625582550fb107161878837064e20ca0d0c1a103890c2637583230612193a0e2c1c513d60bcc4ab40e581ca111a37dc36b0de215c437d42a98552111a34fc6570e01117e09d845e8d030c6c44d4659891e082c11d86590bdd12161dc84848147008452f40a18142028a107c681041e1a0a282c50509f612ba30ac1010c291a5e38c869e8c2b0e4c3ff422d8e5e08b434242138452084a2fbc5cd0bee1cbc1fc87ac8bef0ff44594223882e0b62108c2290446084434b4417882e1f9a070c0a901c111be2fb88c88833105c20c87d883b3076423743cb82be296a14dc7490cea0a6c3d0421b8c2a086c1e5823311010f2e1e587568e370e14387471987fa1c6c402469f8e361d5210cc22f042e1a7a052c21906dd026e04d868b0e861d5204dc0a501351c1e42085670e3d118623087090e0e1c623d1c26f0f9d1bee18a86fa8e3b04e408e46738ce61c741fe86d28ed317dc15b4495919a0d9424a83a88e8708cc3bf437b86f6227a38dc3fb07ee1d5a22fc13502390e7e0f08768855f0084157409f8a2a117a02ec23300b900a6014809e829f053c1cf4655846a1952370c7a30e8515460a485508b2f0ea43e543738b2e1c6c136826f0dc10a6e1178694813b0a6c1b9809c8e2b0e141c183090e291e8e17482ef138d1e6e00881888d7f08c411786be8e9319d4397471b8f4609c437e45978e36200c13587b28843165c210474393960bac4e140a38146051a374c6cb0ece09bc3a546c78e02087c374456f8d8e15ba1b7c36f0d61086610c868e8d8f1d0c13782610e9115be36b86c70d910a3e1368511051d045653e8114861b15bc3cd425f84be0c32379c2610fc11b7e36f87a104de1ec21c7c15304da0e3a274c51d09d1019e03382d48d4f088c11885cc8cff0334526425584aa1a82284c509122606344c245098326063c47c447185d60bcc4a740e78502039a215c42b085a11c423744f3911213ca0c3c17d030e002428444f391261bca1c3c39305a90e0627984ff088d0dee33f86a704621ae2018c3c9006104161c081050e1e0dec40f42db8312004416d41038ece1d841c386ca81cf016408180e6905f0ddc1c286ce8d5f0e0c35747cb8506034c00b81470146082a1b7c759043a1f0a071c0e306dd1a6e09987fe86df1a6c1b787ca81c7032c0714239839208e2406c77306fe1b42357c3890da118561508615044608ac35746158b9a08d41188692842b033430a41dd842a07723b5c4fb0a0e111a3a6c74d059a0b244e2436989ea0da23a6c907058e2422018c19100611a1e343876b04661d32346c36d05a919fe11a822f0fe119f64c389150322278210dc67f0d06089c34641dd8436173411881dc8a8b11f433e449d8a26127215fc905134e0afc4d244fd8a8a242a20dc4fd083612422a8c0a90aa10a7e01f829e8fff057c08f44b3891e08ec25942398472289210cc2190e811246249849107891f9e20c848a8fb3128c255848a8a8b0b244e3449986660d92161c15d0239068e41781a28583151405742bd85820af448942c1857a0b0c4ec42bd85820b34487404f857a013c4e7400389320f24001447988f21f5628d84e48e2313f427984ae809f2764165890e806300c41f0804e81cf039c0768146860300d418042db89860b6a187c311061e20ea383c3110e210b6e20c82da86f30d8402d4197832e0a4a082c38706f21c1a081c1050206005a3dcc13714c91cae46488b68b4f0f44530434d83c6169a157c2af143a158a08bc14d044a045a10dc2150e56173410d872c807f0d3401f4023869a008a254c34d09511a861a686a088ab0d3422a478b869a1e2a2e9c34d0ba50c661a683188f4f0d3450f445b869a116a3cbc34d151d170e1a685c28a130d3451d448b869a14220a3c34d028d11ee1da846a869b11ec17682eb10e10cc6198848b069911ee23d87968f3f06dc206479791a60bcc43246d587a21b523c3c2310cad14e60da80bc88f714e419f847a8f0b05ec00581888dab078c52846758cea)) (q (ReplayFast.packedGroup 6 0x136418242c790860b34163449587aa2372235c1ef05e607c4238846b03ce24ac1cf8928800b157c2b5844d000900ee01d805688d707bc179892c862b231c296430588d6166c2dc42d9862a1f7a056c095089a02b214ac20d0529056e207805a82b3056c1d5815500a60562156c51d05590996182826480cb0b6403282d2862b1f6c18a87dc8927144c286882a8923014c122425980a60c4a0e2c1c504b10a360db82fc822f054c135828d022d0b1e47b82c711e911fe35a8609065a1ada239c7ed065a1fba238c97f08e211ca23ec3d5081111c649882f108e111e6029853c88e70bac4bb4471867e25f220bc41707120e0c38444178e36209201ec481010e00f420b44438f5e0102075c99d09aa266a074c00902fa0a0c13f80e9068e03ac020434b832213b41a5436d86ee0df43be430987a211aa11dc36d12e901b602f801f012a042c2d8806c813319a41848231042d020611d809880b3110c040405780ae014c02c40e9881e03a220ac3d507ce105222ec9b505e6251222dc40f0d3902ae27a852901550ec614a83b107361b8214ac7fb052a212423b821a87630d14424411989d6046427c83b0827f04fc38e4455836e292402d80408873009445842c1889a025416041ed82a6121c11981ec886f033444b442b904215c43f7418994ae0622207c1b7081e23841aa80bc85730ae44c54421836616ca20dc27f050616ca207c1b7017a00941f1872b06ba0bf20cec4130339100602981b30085078e20785f0838f078c0e343d981de010a113c00f0026015a091c7550ae21de2060c53b0edd02d60af8123016a030411343c78fde1c2c40e8207105100c600d803086db042c4ad42278e0604620b2c1fb0e69050626087d481cf19cc365870d07f21c2a063c4a5017902ce1c28226811b062c04689ef079a27b2046c3c7079227c202ac05512060b1c4804055859a0b244d1405387b2014c0a0807700f202cc0468a4a80a70f6402981b3036e0db41af835702f2015420085e10ed20bf202ac36106be0f6401588a90e720c6c063405386da015402980e706c20f640158165035e06cc29985ef077a106c14180631489106e0ee88a886db0594048406786da019a20bc4810356021c446407587a201d21f8c70b071220a21f7c37306360c3a1f5c68111450f66077835f02ca0f3e0db8a0f05f90f1634b84aa8763140427243af88e2128c4a943a99322017c4ad439d873e23f21c0c2ed05d2219a1b7c6af0dae0e143be406580ca1da217ec5d505f90a7e1cd822a83eb0e4c14f40fd83c607d2063c7530e75030e00680c6816f03f44484017818602dc00b435b89ee177a1a8c51f09cd0d260b18a3282b3056443c4339872e049219bc6c50cf609bc3564317907209bc38b43138e4a0c4a17bc2f7048d020604082b684bf097c16382c912490c4e4fe832506421972186c00d02f50bf636d8321101d0bde24880aa823b04f409b811c84cb041c17e82d8849b117412686ef0e1d093613882650fc105a61f58169049a1e8a134c26f10790936126826907d50ac63f7882904de1c2a154c82b04e21c32144c35d0179097e48e82cd13dd096e15b8312846b08d4144825b04bd097637f87a484b320a44128315102508d612d830d051102060408722845702ec09242278e1608761908708823720bc40640ab8156091a08cc11b0232051a10cc5130ba212720f5c087037106362d6833482db1e0c3c041698de61fca09cc0ef0207172c02140f1817628e2050c6bf0ff208d410e406981761cda020c04106c20282020c0a1008202ec0508737008305b403480f1036a14743a686e50a1e039402081dc81e301a428e80a1115206d439c80d3142e124c19c8a750682089a071c709062e1c12034c16d0142038c034835b0a4e04e2034c069066e038a034c8a902da01a405040e381420d7c07181b50205038e454816d014206d40db80e30ef614240c681690e72034c0788a44831b0bec17c818d073a041c1f5806b0431063648c818d131101a628481b507020da450b81dd03d601a2113c4bb09c907ae12e825903d61f0210fc491142d040e3a586e9020620020b6c0a106be089a034c16d0f0e087c36380690f85089e1ea8443014206dc20583e7081a0adc39f87b8841f0d0c0d0414585ee0512052c38b07610286050835d014a22a40508527041e06d42d983330271083e0da837a82730e04287876b0f161b92052c0a506ba028206ac2270271029605081b511720d4c22182dd034222a42ee83af071616cc16c82d30506019410740a186de029405085230456126c09a85df01aa0ccc45482a90dca0a6a050c8a9045606d4050422b86de0294291842b088d02961b784050806148c0db8443094a06c4052828307e2126c22d814106a21da420640a5836a029405088a8814b06d41b784a5080a100c11582b1003a22a434c80a50592212c42a84d710a50ac61b78443093e100c20284a50456148c1a482dd082e0f1406282b0869310142018523093e122c261834886e3184c31f8616861f0c3c36f436f836a22a424c85b2866f06dc17bc31f063618ba072c51d01c90ac622d845503ed0ab6520864911590a8617b894f13aa0bec4e8429f866e0dc212ac1b10f7908b6239847f078908ae25d8a40844f089c1178654844f181c118860e843b1afc354421382da08d410942198f0e) (ReplayFast.packedGroup 6 0x2ba0ccc23f1435063e2f683a50495061e1c1877281d312bc388848f030d025604a84c301d1062e01283d3094a0d140b8845b08aa0d7c1f381b7044e0164206418583d211dc23c40e381c618620bac3450081059612583b0800f218c003414790c609e20a1c863075904c64318130827f218c1d1412d90c613c2089c3e702e1043e0d68a5882171aec11787f280c71e5c031410989fe0a7418140fd943606e2075c35f00c102d609c830111520c0405a81c1031e0bb4175893a816b0c0415c818f0381000e00180b480c7000c03140e98006088a05cc003083100fe001803e8047000c01140af800612a2056c0030d41028e00185d2812f000c3d340958006122a044c003028d0216001851d097e0c6203ac5c51446002c221407382a60a2a036c3c50d2e1d2a030c79f05f9015600085ee80a310bc2468084805f00bc4b68971067e0bbc4b7402f85d625c200fc1b70dc60a1c18e830e803b0f841a540038056000a004c1df0bf1000e017801d000621144724003800600bc00e828304fe0664004801f15490026028814305f2230c45088af049e00241408283031e0592028c00905020a0c42f885b10b221740fd824f031e1cd2001c1bf005e007427d850109ca0024140828304fe000c17c88e51186014428288bd031e106c0ee856f017204fa001c01d005e0be427d850109ca0024140827f11ca239c42988c3059606442b7813f030a22bc001866b028500be02a800902fa0a1413f802f037201040ad8361005e00240be805504fe0a140dc8041044e03a42ed8281050602fc0ea81f7003a0d041c04055850609fc00084ad048d014613f83d8805f103c25e401b87d204b2002ca230003007c24a802f0002015400281ef0475000602a8005003e000403980608003007c24a805100660a6402a8005021e006c000809502ea075c1d481d080c310544f3405580aa00bc0878051003600040eb82c907a20b8a002c01f07aa000402a844d02ea0f34030843b00da17640398005052e107418a4005800200bc087805503ae007c1ea806108760014179893c80db075c000802f00aa0f34182400784f6122429a400589ae0f34226824f0826071c002856d0bb21584233819d092e001c20383db01f9018602a802f0002075c0368413000a0182036c1d7021e00040288055079a00bc26b801f089a006c039806d061202b42ec80d90ad60d340fc84ad0a720922039c495003d01b60eb810f000200bc02a83cd00da24f2010c1b700a61a2a00fc00100aa00bc087805103e2075c015808d003e008403980af132101ce010810b012a028c16581c08043113400d809512ca256c165826501460a9c03981090b26134c089849c803f00bc02a84d703e200ac04680510002043c0eb8075003e135c22689590592008203ac02f00aa135c0f8802b011a00042268051021e075c0368073073e24f2039c2cb004101b626b801e80c3172445f4055805e043c0288001012a07c40eb805500da00ac4fa8967021601844f8406d821e00bc0f8805512ce01440008495082a27c44f982970066264c044806c80c3023424c405580aa07c40e1405583e20cfc17982ef12c500be02a802f03e2278c17589d680ab07c401789e3067e0bbc4ef402f875e00bc02a833f05e2277202ac2f3005f254c0eb810f0002014402a8863005e12544a7402f859200ba02ac055067e0bbc4a840558002043c028813903ae253c4318679005f0f34226801b00ea169c2df84d1099a164c017859480a3014402a81390056243417c88ec80ab01440158001027207c402a891d05f223ca02ac02b05d60e72028c13911fe07c409c8927021e000448a81d7015e23c2010c02100e9007e00f810b05810006028849500aa00040f386c280ab0bac000c1e7041a075c08781f108ba01441fa899d0272241400d8495134a105415f89a7006600044d8847100360f44153859d0a8e179c030400187a20a9c2ce85810b2614bc26c810d089611b403a800104e60ecc22485150af207fa028c1f103ce043c09c809708ba062c02882ef133501460f881e7021e04e404b81d708ba062c02a8073067a03ac4d48051128103ae0f381f108ba043c09c809705de062a039c2ef1341015602a807305ea26ba039c021079a0a9c2cc8557034a03ac03941a5804206920c5c9b3133a24144d883c90036112c4d6833d05d2269204bc1e7012e062c19f89a48317079c0f8845d012e0cfc19d899f021e265c028893e812f043c0f381f1027201540c581d70412025c05182eb08e108260f381f108ba043c010813903ae0cec4d589ad133201540d2c4d7087e01d41da820880ab0a9402a4073887e11ea030c33b135900be15786d5029215ac0e380f5069a113404a817500420a5c0398253082614b4017827507ba16da017c02f00c20d3a039c48904f6032c04a817500420a5c2be857f0af615d42f181310aaa1684439807307ba10f420881a5085112762b581c688f711ec10444998596028a238c99d0216250a0b6c16d0ecd11ae02386b488b306ac0dc427584ea17a44394457829a076a057c10b003e0254226824f08b202ba182c44d141901d603a856285cb115c30c426587920c12087c1ef08d6079c0f88499067e25c44b58969049e24bc238897b09d6049426c810f05ca1bdc1328978893311ac0f7892f03de11ac1768974860b)))) (q (q (ReplayFast.packedGroup 6 0xd0408983d3088a0214044806500f102260b883e9011101260a880488113062c0ba4079834a063c030402d80ce1914019802c809301bc045402d8a2209dc43d833503da121c1e4802d07be118c2e085310a5e14b41db8591084e04b2010c7f508c209bc0e2401b83ba198200bc0170c620c7c3b1401781820a1c00b835d0145005e00b86d30ef2006c2fa878080371de400d801700a600840248a3c80430a1c43684c1024e026c02481228037005c369802102a60a1c029837500f21de428c8123147a037c106809b10a221b41378731040a123c0e481af0f02006c1ff4079872a0e2c3c0877504de04ac10382e71521005e024828700a601e400b885101120e5c091408980920a1c0298079002e214439e815f01fe1d1c30e80fb0e6209140e781bd132901e60298399052a1de40248570802f1e04288802102a603b43a38263021a0a442c285590b12152425b815f0c3a1cc400b8079014e18543ba85210092137a03cc0210e6208943a3828700a601e404480f304a206ec2cf876f06aa1f4203cc021019217e200bc15f027a01dc03c8017023d04363c0826306ea0e5c51e877881db03b40f9835d07d503b624b80ed0f020e6c08c40ed847e0084119873104da20c42c485870bc616bc0248474818306cc3aa40a383e61d8c1a980c080cf054c0c681da8017002c00881830e3d00de372803700b603b408680250146046c0f48066823706e42468066821b043415d81b502350486012805b01da0d6c45b411b806e083450d8312821b04e437240678342019c16e40378dca06dc200803705fa1b94200803706ba06cc0864037919210cc21a81d9006d04360868053036e0d4c2f281a1072e06a201bc10d00a60aec3728039004a046c2f288cd0e0e00dc27a85eb02d60e5c10181a28237046c15d410d8576043408dc0530841043602983650dca0ccc0ce81fe816302c4194832b0d8102c630683270c15027e22788d9042d01ce41382330fdd00c611980cb0db2027c0398181006217e202ec48306a10126058804900ba0e640d981b5089d0176058804906ea1f4c43f805d053e092a02ec29f076101261ba8049074a0172024c04900bb04340a2404982360df408680b106be0d740b6818700ba1d441a9814903e61a0c3a7862502a2142c39684650c8e0124159405d86ba0d7c090822100ba0c94301405d86ba088420f805d0c5a0cac3af405d86a60d740f9838f0bee0172110c1f30c621cc41a982a30edd0486062822102421dd2110c0c5064a0484316418786ba0d7c10d80c503e6061c0908750830f0d7c11981210d1105b62fe80b082930314090411b821a02c41ba863502360524536878082930cac3b3411b821a18d4191877c821b04340c380b106ea0522086c1b7021a1e0418e8766821b02c41ae81f306ea06dc1be810d0236052608088ee8237094c3af410d836e04343af831d0ee904361ae81f30366014c0db8353021a0174342831d0041017602e875d063a1dba086c1b70e960c743aa405d80ba02ce05381208163046c0db80b107121b4c18e86ca816302cc1b7811b0366014c0db86d70f021a3c3ac8517029208b41ae81f3090e02c40b68847021a220a08dc0b304421b5c1be811b0d9d0886059838906fe1ddc08dc0b306de0dd408d83a50d920d7c338835d047607cc29d86ca823702cc1b783750712046c39983a504420d7c34742218eb208b42b98258823702cc1c4863506de046c1af84c7036a286c11b87670d1e07cc3c082210e81046e059838906de0d7c116811b0d1e1d6431a835d03e6085402487668237041c2b740b386ea093c08d80b3089e12fc274424f86ea114c12740c1836e0084060875484a70fdc3ba424f849e0dd41bf838d0ebe18b41af868900920e941ae83530ea207cc3b68253042909661ae81f284a709845398744849f093c36885e50d960c7c308424f870a094c0db824e84a70c84369424f8646184211dc3530d9908b61a98770825717c40958366843f143c03042139172292439c821f06f5071e1af82588387145c0e140c388ee071a05bc0b70185045e11281168007000c3dd4203843616cc0e4820283470dec0d182130add07d60a280b3836e0faa01fc1b706f1008e1d5822d036e008c18d80b2804708b41d5806100fa093c1ba810104760b4401f88c909fe07d4011403f86ea0eac030824f045a01f401f823b860613fc2fd403f82be040401f806105a2005c30a402382be008c262422d849e0eac03083750626094c25f842f0be60994167822d010a08ea132c51d09c5094e19183830636198a127c31b06460c841bb865b036e20720f9c1f30efe0c743b241f3836e18cc18f87648233014c1d881b3024a280450181f30231091e026860c8383070445d872e847f03141e5423b89e61bb2111c15702a21ab2104c40f06f107fe464828c83f710c4216842f0f3622120f8c2eb120d07be247871e83d306dc46c41e7855217320efc3d510dd00e6012803900ad0776545882683ab056416286fc83a326dc1768946838f146c32441c38a2a144441e41c18c0a18820dfc91113b6064c4dd41a98e260c74183882d106a1af441b84c90fed061e1b681870eed06962ad82fe82cf00042e2415b881e0f540128057081202f4427815b006a059c22c419d83520fb208ac389022a17c2058c4510d1e08cc3ac40af8162) (q (ReplayFast.packedGroup 6 0x1ce000802080b303b40998021074e0164038c02100df014c0d9808480cf00dc00140438bca06cc0214003836e000c004405d80560b7200fc1b7003e0972021c05d036e002402e80fb0046010c1ae8021041a06dc029833702a6070c14985890a92007c1b580170492013421b81c9062e035c0be81970ce60ff4134404380ba06dc183802100861fda02ec31d0005008e0768031059a02d2001c003083e019a001c00300e201bc02e8021041a014c35d808106ba20ac1c583530bd6206427b802280cf01741ae830b00e20174010820d01da014c3e6807b0d66204421181530bae0fe43ad402391920aac033400380de01cc040841f00e200841068053036e0c2c359880b02a60df425a8023051e1c4c00187a881030c2c4094073804201740d9804280e3017401081b30616010c3f5406f8bca017603080ed098a0c8402e8021041a014c0d981550fda1fa42c285590b1a153c38486b500de075c0548479048a123c03880c308ee206c0a081110fba0d541ba80f90b8e06ec4648481018101c607683210042014c0d9806f03ae11e426287090d6a02a40d7878d084a1d8402e820d02aa1fb43f4858b0b7616142b4858d0a9e145c4128355102a033408a841705e6045c5438441025e06440d3406f8642008400087aa80bb1c240d987ed01da04cc13086ab146a1f7202cc1850281011605a8193006100860d9802100b200ac07681b700a60c74022831b0d8207d4026890705d613f202cc1b700a606cc010831d008a0c6c36080590fc5000e07681330dea000a02dc0ed0989016611783ea804303b409986f5008a014c0db80f106f6031c14d849b0f8e03fc001817908fa11bc010404580560d7402c8a1b008a22a202cc0ed0f99011602981b706f6026c18880a10d0d0096012803981da016a012c025013e00e41af82fd01da03bc090403986be03b401c81eb05f9009601283d500b20d8c0224059817a102c21680a501da22dc030404581da089c21c802502b601640304031805624341758914805b1fb4191864c801301140188009005a1fbc02e80530d6e005c117811880bb03b4016815f079d01160d98031862600b60188829072a00c4414851f0bd6197c1ae8827005a1c2c03787ef00620d7c07284570b12178c2d585490b0a1adc0a68009103a03dc426827706a6205c06681ed0ae6019c322833110f604fc022807101b500c603787ef005a00c407a402d872e00b432f80ed00ba029c34d402d86ba209c03787ef06be1adc0728399105217fc300802d0195017603787ef06be1adc004881d073220a425a835d072e058c413837d00ba1eb423284de80bb031454187df04c600ba016c15303b616242f185ab0a92163c32280470059008e0a68207025609bc17385368013008c1ae80730fde008c004882907321c2c25f809d0d6e0d4c40b88270ae601743d64009813a008c1a98817071602041ae800902c21fba004c6b7104e142c066823301660022040c081013b0d7c011408180e61fbc01886b680e7008c037c35d00dd008e01183231041008e32f81b30fde01cc41485e5004501ce32f80530d6e00c4080839311dd008e4108391097e06cc3f781270236008c215403182a61444265828705620a442c684b90e160204385811f040e0a1c26583c702a6144415882910b0a15642c485e30aea16ac2a4858f0bfe18041a9838b102e0d744138073042a00b42b98a99008e0cbc0188a9f013a199c3ef411f82a61444265828705620a442c685830e16047c40e82e106cd047e0a9851109960a1c15882910b0e16bc17983f109c2041c3ef4081829e2082010c1b708c203b42a98081096611a43fa81bb0042071415e81e305b1046616f842a81ff03b446886f5093503b601580ec81e70c7400b40f1805622a206ec619065a1c2a05ac02b13a60bac4f0409f804a06dc01c80a5016a027a052c1b714e101be05281b30cbe1d8c037882907321c2c50d81ad00d608343c780f507321c2c0a58047009214fc2a48645019501be413881d0ec606cc32f850b01e61c2c1af81ad14361adc3c7820d02a2011c03787c5046e1eb4232864701970d4c40b406f80de09f40a880cb02fe06042bb854d026203c406e40f3904e1d8c0d9865f029603cc08c87ad0332090c35b81ad0f8a1e3c13d80cb02fe060403780fe8233154407ac35f0d6d03ce07b881d014b05bc29580a481e3029c07985bc81cb034444740d386f60d7c1bd805301a2046c239864c81a3083406883d5042503460db811b0c9a0dec39c80d301a2073419187ec81a30da411c87cf036e1934068820d0f12039403787f3096e047c07881690df2046407a81470b6a053c1af87ec823f0da401c8a168237047c1bd8053023604b41918822825b047c091c23103e9047e1af837a8237189c11886608233052c0ab86f8822700ac020410d86a62062058c0b108fd040e3268627045e182207fc575028503ee0db828881db009401c840f00a606cc08188d7108222a401b8053018e07bc1bd404380a6010c3e6401f836e221c00f40df85a60b541dd830c81930fdc1fd81f2818f014c34c40c189221bd4105405f80be15940cd40a3895a06d429285df026e154c50d889907c60f9c12d408b848e005a044c011001a015a042c001049501e60b884a500f212140638001011101e625280bd090612940b888b90782) (ReplayFast.packedGroup 6 0xd7404e8021064e01ca015c4970056001c039402b864a00ac010804b001100ae015803b00560c84192809c80770084013c323004d00ae0158497000e0022015c35f0056125c1fc8039009e107c491402b805601241ae8006806f00dc394835d000e1c9a01bc07d015100d602a806f035500a61fc80cc803f001c03d401d8056004200ac08f09620a6a009c24d054100361388044800f01441af8051009e004c00a800d003a03240f980070006007c01a8014803f00fc29d83530159001e0068513003a00ac0d68a1b016a090c106803500b2029c0548489084a001c2678218802b004c01c801f00a2083400a828700ba0cac06540159436005200fc00101f1004e01c804f005a00dc02680f90496004c03b8029003e2492014c03103ca078447b89030686150c5378028803f248c1a2834112360bd44904013809a00e401b80f900a200ac00f80130656014a00fc0390062092c016827104ce007c064806d00d600ea00fc039009e007c491404d803a018a01bc051041a286c10d40358656003200fc4d709b603ea00ec04b009a00fa006c00d002d000e0018015802a0c74040401586be0d7400f803701120264004804b0056005401a805d00ca142c2d2835300390266050801706561d2a03ec32d002d01de24b807c807f00fc18e8076805b0264016800881330c9401680b2812f03bc04ac27101b50246051804e80fb0ff4048402b872a00ac0d04067833e0102024c095104a01241af86ba8093012406c8097012a2094024820d1435012603e8151012a20940048067013202943f0809b00920254412806b82de28ca024c067013602c43d8807d0e1e03842a58541035a1e4c3b3806b0091029603380a5013602dc058c0090482124c05840b7814a026c033807d02a202e43e485a9016d02e604a882500fa002411e876710560fcc08640b78f62025441287c9037a033c0fe881906b220aa058c07d02a2002412082370ece20ac3e483f910ed026e033807d02a20254412809b00110296033807d02a202544128009013303e404c809b8fe6145c33f810c813303642e5409782161d9a04ac07d065a0022048c0c9002d022e0488708801b0034045402d801a00b2048c00d01b900260068008811b0034058401b801a006a00bc00d002d0226006822280f300340724075801a2132037c00d08f901b600680e680cb00340364063801a03ca030c00d110d0176006809a80af00340944055801a0f8a028c00d0189013e00680bc80830034061403f801a030201dc00d0fc900de006806e806b00344024021801a0082013c00d0f29007e00686ac803b00343fe4015801a201a009c00d1079004600680d6801f11ac038400d80ba009c007811304aa0044028800c802300ac006850f001e009c02082550a4614a401b80d11151003e008800d001e10bc46d401180020034015800f118a10bc37681b5010a018c1f783ae801f0034217800f0a46100c250840501ee0252007c1b5017e22e453d81df00020f540b383e907ca019417b800f1412025a001c01f0005003601a8001002606c400a82d7001a00440c44015877e0eec3c24013836a00d40008013001a0b5c07580b90495004e01a800101d600ec06f800507ae17140bd808d07720eec1de82d7002200540da8107055a092c12281d3092e07e4247820b056a04d405b845f046a00c405a804f0026007449a82f9130500ee02a83bb01120b5a01ac02b004e010401a81fb00c2149c2234035836a00d4052802b041202644544035836201d41ea802b00f206c402083e9146e0b6c04b820101ea07da013c035004e04e445481b5014a00fc068803b003f0c6c18f801e807700fc068831b014a00fc0688123063e024201ac057014a0184217803b006a0ada07dc5cf124103e607c802b120d03e648582a503e103b650d80c7836a035a045c04b011502be05780c701ad02be23b8895015d031e23b8210815f02bc37640bb84be0b1c0f286788157071c031c361000202ec08e82c306be018411580630bba237a031c0bb08be0474063835f02ba0f0c45c8063043e0d5c24080aa818f0d7c030842f0176047415b4043818e056402180ec81030c9404040758bb601d207bc00d02cd03d61a3820e80cf1d9c023807c8087055c021402d863e0c740334003800600b206ec00301b9038e00180e28163000c05840f18006040a00dc0030035022e001808a81df000c0e040ed80060752072c00301f90266001809881b7000c17240d780060c4a06ac00306e103360018a3e8197000c06a40c780060b12062c0030e49030e00181b88183000c30640b380061902056c0030c5502a6001861e814f000c31140a18006189204fc0030c95027600186388123000c33640818006193203ec0030cc501ee001862680ef000c3044073800618da038c0030cb901be001865280cf000c321405b800618f202cc0030c69014e001866e8087000c30d402380061862010c0030c75007e32880038006016c015800302be03b404881a105ba01dc1c340038042000c256806e8007008400080028027278c4c383c90039000e00981b30006010c011801f064e0dca009c0710a360164010807300a6061427588950faa02b40078015002600140b3817b00ce0ee415a807d0211014e07680710042014c0d98073048a123c37a81b70416234423e802b00cd))) (q (q (ReplayFast.packedGroup 4 0x8201ec19f00f100de01e80208063075c047402f81060082014c1cb0059006e03f8020801f05dc01640058002251c4df833f05f606fa000c139001e001c0028001094e03d405d400f801e006c06380f50671006e00e80010092006c1ae802f0002075c007801b047a043c00b8009016a10fc33e401b80920024000801b002e00dc05a8029006100de00b800903ae09340f3809708ca0fe43db8924803700041af8049001200bc05a801b03e900be138808a801f00040eb804101ea003c00286dd0175003e00081d701ea0104017820d010a04940018017006e0dd42b8804904da00c41ae800e808302ac017c00103ae010402180af000600bc026803101aa0cac030402f8006010c05780410002075c106830f009200c406d80f506ba0e84474802e808700040eb824b00830004106800300820d841af800700ea010c0fa82930b12157402580b5032a09ac0be808701c5012e0fa801b00110006000802c80370fe400d403f8a4a03a201dc22f0119007e00380d2802f07d41ae801f064a005a01cc1c908d204ec12b4037815e0592015c1ad0041009e01c86b500e21d84023822f01f1004e01381070025009e0168049001204140df82710439008e196802280230d740084021806e0084015832506ba009a015c02b000e1e42010c02b00b6) (ReplayFast.packedGroup 3 0xbe401789b70042001200ac04d002e09bc13180db069200e2006c0250002002c07c804d007e000c02180268017000400580ed003d002e1b080250002005c01d800b0cea08a40188015015e024433b800d0091002e01d80010016012405780ed06f5002e007803b002e00940008041143600f4001837b0d3208bc247802d0d46002c1318029008a006c01040418076000401f804080870c8400440418012000c078832d004d00ee003803f06ba00ea01fc00101d900ee00b803b000500e63518047013d000602b8000800b00940228004806b067c01f4021806a0082009c1d7002500b601c802c802b075c00a400b8016)) (q (ReplayFast.packedGroup 2 0x400580f9002e013400680af000a012426e800f06ba00ac04884b1012a004c39083410069003e26e800304da0742006c02501f201340048017009e03341fc89cd05e6252a002c00f004a000400580f9009a005c057803f0092000c033800d06b200dc00a8947137e263c4dc801902e60a64019805f0126) (ReplayFast.packedGroup 1 0x203b400e800506be0044003804900060024027802500020014034800b001a09bc01186aa801b27fc0044005804a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14423 : (runProg 6 (evenMask 217) (s14423,get4 s14423 0) p14423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h82 h84 h86 h88 h94 h100 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s14423 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5748,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1382,Z2671,(R Z4579 u100 100)⟩,⟨⟨(R u79 Z341 79),Z6138,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u127 (R u79 Z1595 79) 127),Z3009,(R Z4924 u84 84)⟩,⟨⟨(R u79 Z648 79),Z6808,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2025 u104 104),(R u127 Z3256 127),Z5146⟩,⟨⟨Z941,(R Z7332 u94 94),Z941,Z941⟩,Z2358,Z3604,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5783 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1404,(R Z2775 u22 22),(R Z4770 u84 84)⟩,⟨⟨(R u65 Z446 65),(R (R Z6342 u85 85) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3106,Z4991⟩,⟨⟨(R Z720 u94 94),Z6878,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u40 (R u38 Z2044 38) 40),(R u127 Z3294 127),Z5192⟩,⟨⟨Z1141,Z7593,Z1141,Z1141⟩,(R u63 (R u15 Z2417 15) 63),Z3644,(R Z5532 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5954 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1433,(R Z2881 u24 24),(R Z4816 u100 100)⟩,⟨⟨Z502,(R Z6494 u94 94),Z502,Z502⟩,(R u40 Z1824 40),(R u127 Z3154 127),Z5051⟩,⟨⟨(R u79 Z751 79),(R Z6967 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 (R u106 Z2174 106) 108),Z3395,(R Z5246 u84 84)⟩,⟨⟨Z1256,Z7643,Z1256,Z1256⟩,(R u113 Z2531 113),Z3793,Z5606⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6062 u70 70),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1503,Z2965,(R Z4866 u100 100)⟩,⟨⟨(R Z589 u44 44),Z6690,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u40 (R u38 Z1928 38) 40),Z3201,Z5111⟩,⟨⟨(R u79 Z787 79),(R (R Z7032 u70 70) u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u106 Z2284 106) 108),Z3521,(R (R Z5273 u84 84) u100 100)⟩,⟨⟨Z1295,(R (R Z7730 u94 94) u118 118),Z1295,Z1295⟩,(R u49 Z2598 49),Z3858,(R Z5671 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5752,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1392,(R (R Z2696 u84 84) u100 100),(R Z4741 u100 100)⟩,⟨⟨(R u40 Z366 40),(R Z6234 u85 85),(R u40 Z366 40),(R u40 Z366 40)⟩,Z1618,(R u63 Z3025 63),(R Z4932 u84 84)⟩,⟨⟨Z683,Z6826,Z683,Z683⟩,(R u40 (R u38 Z2032 38) 40),(R u127 Z3263 127),(R Z5153 u100 100)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z7358,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u38 Z2368 38),Z3616,(R Z5454 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5787 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1408,Z2829,(R Z4776 u84 84)⟩,⟨⟨Z471,Z6418,Z471,Z471⟩,(R (R Z1761 u100 100) u102 102),(R u108 Z3114 108),Z5004⟩,⟨⟨(R u15 Z726 15),(R (R Z6886 u70 70) u85 85),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 Z2048 40),(R u127 Z3299 127),(R Z5218 u84 84)⟩,⟨⟨(R u88 Z1162 88),Z7619,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3716,(R Z5543 u100 100)⟩⟩,⟨⟨⟨Z159,Z5982,Z159,Z159⟩,(R Z1445 u84 84),(R u49 Z2914 49),Z4838⟩,⟨⟨Z512,Z6538,Z512,Z512⟩,(R u40 Z1831 40),(R u127 Z3166 127),(R Z5062 u84 84)⟩,⟨⟨(R u15 Z759 15),(R Z6972 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u106 Z2187 106),Z3434,(R Z5257 u84 84)⟩,⟨⟨Z1262,Z7657,Z1262,Z1262⟩,(R u49 Z2543 49),Z3810,(R Z5616 u100 100)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z6088 u70 70),(R u38 Z256 38),(R u38 Z256 38)⟩,Z1510,(R Z2989 u42 42),Z4881⟩,⟨⟨(R u108 Z606 108),(R Z6715 u70 70),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u40 (R u38 Z1935 38) 40),(R (R Z3227 u94 94) u118 118),Z5116⟩,⟨⟨(R u79 Z791 79),(R (R Z7080 u85 85) u118 118),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2326,Z3536,(R Z5288 u84 84)⟩,⟨⟨Z1318,(R Z7746 u118 118),Z1318,Z1318⟩,(R u113 Z2624 113),Z3864,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5766 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1396,(R u49 Z2701 49),(R Z4751 u84 84)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6254,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,(R Z1630 u24 24),(R u127 Z3057 127),Z4966⟩,⟨⟨Z694,(R Z6835 u94 94),Z694,Z694⟩,(R u40 Z2036 40),(R u63 Z3268 63),Z5168⟩,⟨⟨Z980,(R (R Z7451 u85 85) u118 118),Z980,Z980⟩,(R u106 Z2380 106),Z3620,(R Z5471 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5833,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1412,(R u127 Z2841 127),(R Z4781 u84 84)⟩,⟨⟨(R Z485 u42 42),Z6446,(R Z485 u42 42),(R Z485 u42 42)⟩,(R Z1812 u100 100),(R u63 Z3125 63),Z5011⟩,⟨⟨(R u15 Z741 15),(R Z6900 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2095,Z3320,(R Z5232 u84 84)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z7628 u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R Z2504 u104 104),Z3739,(R Z5550 u100 100)⟩⟩,⟨⟨⟨Z165,Z6018,Z165,Z165⟩,Z1470,(R u49 Z2930 49),Z4855⟩,⟨⟨(R u79 Z544 79),(R Z6563 u118 118),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1912,Z3188,(R Z5069 u84 84)⟩,⟨⟨(R u15 Z763 15),(R (R Z6988 u70 70) u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2224 108),Z3458,(R Z5263 u84 84)⟩,⟨⟨(R Z1283 u81 81),(R Z7693 u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u49 Z2549 49),Z3828,Z5655⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6096 u70 70) u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1519,Z2995,(R Z4904 u84 84)⟩,⟨⟨Z612,(R (R Z6729 u70 70) u118 118),Z612,Z612⟩,(R u40 (R u38 Z1939 38) 40),(R u63 Z3247 63),Z5134⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7126 u94 94) u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2344,Z3560,(R Z5302 u84 84)⟩,⟨⟨(R u82 Z1329 82),(R Z7768 u118 118),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u113 Z2635 113),Z3875,(R Z5715 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5778 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1400,(R u113 Z2743 113),(R Z4758 u100 100)⟩,⟨⟨(R u1 Z420 1),(R Z6298 u85 85),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u49 (R u1 Z1675 1) 49),Z3086,(R Z4981 u100 100)⟩,⟨⟨Z704,Z6844,Z704,Z704⟩,(R u40 Z2040 40),(R u63 Z3274 63),Z5187⟩,⟨⟨Z1037,(R Z7582 u94 94),Z1037,Z1037⟩,Z2390,Z3637,Z5510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1423,Z2855,Z4809⟩,⟨⟨Z497,Z6462,Z497,Z497⟩,Z1817,(R u63 Z3140 63),(R Z5019 u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z6929 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2135,Z3357,(R (R Z5237 u84 84) u100 100)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z7634 u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u113 Z2525 113),Z3763,Z5587⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z6042 u70 70) u85 85),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R Z1495 u85 85) u94 94),(R u113 Z2947 113),(R Z4860 u100 100)⟩,⟨⟨Z565,Z6598,Z565,Z565⟩,(R Z1922 u102 102),Z3196,Z5090⟩,⟨⟨(R u15 Z767 15),(R Z6998 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2274 108),Z3467,(R Z5267 u84 84)⟩,⟨⟨Z1289,(R Z7702 u94 94),Z1289,Z1289⟩,(R u113 (R u82 Z2577 82) 113),Z3842,Z5662⟩⟩,⟨⟨⟨(R u79 Z331 79),Z6118,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u63 (R u15 Z1569 15) 63),Z3004,Z4917⟩,⟨⟨(R u15 Z634 15),(R Z6768 u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u38 Z1943 38),(R u127 Z3251 127),(R Z5138 u100 100)⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z7150 u118 118),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,Z2351,Z3589,(R Z5307 u84 84)⟩,⟨Z1341,Z2665,Z3883,Z5730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5749,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1388,Z2678,(R Z4734 u84 84)⟩,⟨⟨(R u79 Z343 79),Z6146,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u127 (R u79 Z1598 79) 127),(R u106 Z3010 106),(R Z4926 u84 84)⟩,⟨⟨(R u79 Z656 79),Z6815,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2027 u104 104),(R u127 Z3257 127),Z5147⟩,⟨⟨Z960,(R Z7343 u94 94),Z960,Z960⟩,(R u38 Z2362 38),Z3613,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5784 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1405,(R u63 Z2814 63),(R Z4771 u84 84)⟩,⟨⟨(R u65 Z449 65),(R Z6346 u85 85),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u108 Z3107 108),(R Z4992 u100 100)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6881 u118 118),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,(R u40 (R u38 Z2045 38) 40),(R u127 Z3295 127),(R Z5210 u84 84)⟩,⟨⟨Z1142,Z7594,Z1142,Z1142⟩,(R u63 (R u15 Z2420 15) 63),Z3647,Z5538⟩⟩,⟨⟨⟨Z141,Z5958,Z141,Z141⟩,Z1439,(R u88 Z2892 88),Z4823⟩,⟨⟨(R u106 Z503 106),(R (R Z6526 u94 94) u118 118),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u40 Z1825 40),(R u127 Z3162 127),Z5054⟩,⟨⟨(R u79 Z752 79),(R (R Z6969 u70 70) u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u108 (R u106 Z2175 106) 108),Z3412,(R Z5247 u84 84)⟩,⟨⟨Z1257,Z7648,Z1257,Z1257⟩,(R u113 Z2534 113),Z3794,Z5607⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6063 u70 70),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1504,Z2966,(R Z4867 u100 100)⟩,⟨⟨(R Z590 u44 44),(R Z6696 u118 118),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u38 Z1930 38),(R Z3224 u118 118),Z5112⟩,⟨⟨(R u79 Z788 79),(R Z7033 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 Z2287 108),Z3522,(R (R Z5274 u84 84) u100 100)⟩,⟨⟨Z1298,(R (R Z7732 u94 94) u118 118),Z1298,Z1298⟩,(R u113 Z2621 113),Z3860,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5763 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1393,(R (R Z2697 u84 84) u100 100),Z4747⟩,⟨⟨(R Z374 u24 24),Z6242,(R Z374 u24 24),(R Z374 u24 24)⟩,Z1619,(R u63 Z3030 63),(R Z4934 u84 84)⟩,⟨⟨Z688,(R Z6827 u118 118),Z688,Z688⟩,(R u40 (R u38 Z2033 38) 40),(R u63 Z3265 63),(R Z5154 u100 100)⟩,⟨⟨(R Z969 u81 81),(R Z7360 u118 118),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u106 Z2375 106),Z3617,(R Z5465 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5788 u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1409,(R u127 Z2834 127),(R Z4778 u84 84)⟩,⟨⟨(R Z482 u42 42),Z6426,(R Z482 u42 42),(R Z482 u42 42)⟩,Z1765,(R u108 Z3116 108),Z5008⟩,⟨⟨(R u15 Z727 15),(R Z6888 u70 70),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u40 Z2049 40),(R u127 Z3300 127),(R Z5222 u84 84)⟩,⟨⟨(R Z1181 u85 85),Z7620,(R Z1181 u85 85),(R Z1181 u85 85)⟩,Z2454,Z3719,(R Z5547 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z5986 u94 94),Z160,Z160⟩,(R Z1446 u84 84),(R u49 Z2920 49),(R Z4839 u100 100)⟩,⟨⟨(R u15 Z518 15),Z6546,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1834,Z3177,(R (R Z5063 u84 84) u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z6979 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2189,Z3436,(R (R Z5258 u84 84) u100 100)⟩,⟨⟨Z1264,(R Z7683 u118 118),Z1264,Z1264⟩,(R u49 Z2544 49),Z3813,Z5639⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z6090 u70 70),(R u38 Z262 38),(R u38 Z262 38)⟩,Z1512,(R Z2990 u42 42),Z4898⟩,⟨⟨(R u108 Z607 108),(R Z6719 u70 70),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u40 (R u38 Z1936 38) 40),(R (R Z3228 u94 94) u118 118),Z5126⟩,⟨⟨(R u79 Z792 79),(R Z7105 u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2329,Z3553,(R Z5290 u84 84)⟩,⟨⟨(R u82 Z1322 82),(R Z7764 u118 118),(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u113 Z2632 113),Z3866,(R Z5709 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5767 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1397,(R u49 Z2707 49),Z4754⟩,⟨⟨Z406,Z6282,Z406,Z406⟩,(R Z1631 u24 24),(R u127 Z3062 127),Z4968⟩,⟨⟨Z695,(R Z6836 u94 94),Z695,Z695⟩,(R u40 Z2037 40),(R u63 Z3269 63),Z5169⟩,⟨⟨Z990,(R (R Z7488 u85 85) u118 118),Z990,Z990⟩,(R u106 Z2381 106),Z3632,(R Z5472 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5834,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1413,(R u127 Z2846 127),(R Z4782 u84 84)⟩,⟨⟨(R u106 Z489 106),(R Z6450 u94 94),(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1813 u100 100),(R u63 Z3126 63),(R Z5013 u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z6920 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2099,Z3324,(R Z5234 u84 84)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z7630 u118 118),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u49 Z2515 49),Z3756,Z5583⟩⟩,⟨⟨⟨Z172,(R Z6022 u118 118),Z172,Z172⟩,Z1471,(R u49 Z2932 49),Z4856⟩,⟨⟨(R u79 Z550 79),(R Z6564 u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1918 u102 102),Z3190,(R Z5070 u84 84)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u108 (R u106 Z2269 106) 108),Z3460,(R Z5264 u84 84)⟩,⟨⟨(R Z1286 u81 81),(R Z7694 u94 94),(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u113 Z2569 113),Z3829,Z5659⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z6098 u70 70),(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1526 u22 22),(R u106 Z2997 106),Z4909⟩,⟨⟨Z618,(R Z6730 u70 70),Z618,Z618⟩,(R u40 (R u38 Z1940 38) 40),(R u127 Z3248 127),Z5135⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7134,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2345,Z3561,(R Z5303 u84 84)⟩,⟨⟨Z1330,(R Z7796 u118 118),Z1330,Z1330⟩,(R u113 Z2636 113),Z3879,(R Z5716 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5779 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1401,(R (R Z2750 u85 85) u118 118),Z4764⟩,⟨⟨(R u1 Z423 1),(R Z6302 u85 85),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3094 u44 44),Z4987⟩,⟨⟨Z710,Z6845,Z710,Z710⟩,(R u40 (R u38 Z2041 38) 40),(R u127 Z3291 127),Z5189⟩,⟨⟨(R Z1046 u22 22),(R Z7584 u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u106 Z2393 106),Z3639,Z5521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5870,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1424,Z2859,Z4810⟩,⟨⟨(R u106 Z498 106),Z6470,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u40 Z1819 40),(R u127 Z3151 127),(R Z5020 u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z6930 u70 70) u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2163 106) 108),Z3359,(R Z5243 u84 84)⟩,⟨⟨Z1235,(R Z7639 u94 94),Z1235,Z1235⟩,(R u113 Z2526 113),Z3765,Z5597⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z6050 u70 70),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R Z1496 u94 94),(R u113 Z2953 113),(R Z4863 u100 100)⟩,⟨⟨Z579,Z6618,Z579,Z579⟩,Z1923,Z3197,Z5103⟩,⟨⟨(R u15 Z768 15),(R (R Z6999 u70 70) u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u108 Z2275 108),Z3498,(R (R Z5269 u84 84) u100 100)⟩,⟨⟨Z1291,(R Z7727 u94 94),Z1291,Z1291⟩,Z2594,Z3847,(R Z5664 u100 100)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6126 u94 94),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u63 (R u15 Z1572 15) 63),(R u106 Z3005 106),Z4918⟩,⟨⟨(R u79 Z645 79),(R Z6777 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u38 Z1944 38),(R u127 Z3252 127),Z5140⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z7168 u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,Z2352,Z3591,(R Z5308 u84 84)⟩,⟨Z1343,Z2666,Z3885,Z5731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5750,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1389,Z2684,Z4737⟩,⟨⟨(R u79 Z344 79),Z6154,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u127 (R u79 Z1599 79) 127),Z3013,(R (R Z4927 u84 84) u100 100)⟩,⟨⟨(R u79 Z658 79),(R Z6816 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2028 u104 104),(R u127 Z3259 127),(R Z5149 u100 100)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z7350 u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u38 Z2363 38),Z3614,Z5431⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5785 u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,Z1406,(R u63 Z2815 63),(R Z4773 u84 84)⟩,⟨⟨(R u65 Z452 65),Z6410,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1712,(R u108 Z3111 108),Z5001⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6882,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,(R u40 (R u38 Z2046 38) 40),(R u127 Z3297 127),(R Z5211 u84 84)⟩,⟨⟨Z1148,(R Z7595 u118 118),Z1148,Z1148⟩,(R u127 (R u79 Z2437 79) 127),Z3649,Z5539⟩⟩,⟨⟨⟨Z146,Z5966,Z146,Z146⟩,(R Z1441 u84 84),(R u88 Z2903 88),Z4824⟩,⟨⟨(R u106 Z504 106),(R Z6530 u94 94),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1828,(R u127 Z3164 127),Z5055⟩,⟨⟨(R u79 Z754 79),(R Z6970 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u108 (R u106 Z2176 106) 108),Z3418,(R Z5253 u84 84)⟩,⟨⟨Z1259,Z7649,Z1259,Z1259⟩,(R u113 (R Z2540 u81 81) 113),Z3799,(R Z5614 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6064 u70 70),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1506,Z2978,Z4879⟩,⟨⟨(R Z591 u44 44),(R Z6702 u118 118),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u38 Z1933 38),(R (R Z3225 u94 94) u118 118),Z5114⟩,⟨⟨(R u79 Z789 79),(R (R Z7034 u70 70) u118 118),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u108 (R Z2293 u100 100) 108),Z3524,(R (R Z5275 u84 84) u100 100)⟩,⟨⟨Z1307,Z7738,Z1307,Z1307⟩,(R u113 Z2622 113),Z3861,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5764 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1394,(R (R Z2698 u84 84) u100 100),Z4748⟩,⟨⟨(R u88 Z385 88),Z6246,(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1627 u24 24),(R u63 Z3037 63),(R Z4935 u84 84)⟩,⟨⟨Z690,(R Z6829 u94 94),Z690,Z690⟩,(R u40 (R u38 Z2034 38) 40),(R u63 Z3266 63),(R Z5155 u100 100)⟩,⟨⟨Z978,(R Z7395 u118 118),Z978,Z978⟩,Z2377,Z3618,(R Z5469 u100 100)⟩⟩,⟨⟨⟨Z88,Z5825,Z88,Z88⟩,Z1410,(R u127 Z2837 127),(R Z4779 u84 84)⟩,⟨⟨(R Z483 u42 42),Z6438,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1788,(R u108 Z3117 108),Z5009⟩,⟨⟨(R u15 Z731 15),(R (R Z6890 u70 70) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u40 Z2050 40),Z3317,(R Z5224 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z7621 u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R Z2477 u44 44),Z3722,(R Z5548 u100 100)⟩⟩,⟨⟨⟨Z161,Z5990,Z161,Z161⟩,Z1447,(R u49 Z2921 49),(R Z4849 u100 100)⟩,⟨⟨(R u15 Z519 15),Z6558,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u40 Z1837 40),Z3182,(R Z5067 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z6980 u70 70) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2212 u44 44),Z3437,(R Z5260 u84 84)⟩,⟨⟨Z1265,(R Z7685 u118 118),Z1265,Z1265⟩,(R u49 Z2546 49),Z3820,Z5648⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z6094 u70 70) u118 118),(R Z268 u22 22),(R Z268 u22 22)⟩,Z1513,(R Z2991 u42 42),Z4899⟩,⟨⟨(R u108 Z609 108),(R (R Z6720 u70 70) u94 94),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u40 (R u38 Z1937 38) 40),(R (R Z3229 u94 94) u118 118),Z5127⟩,⟨⟨(R u79 Z793 79),(R Z7118 u94 94),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2330,Z3557,(R Z5298 u84 84)⟩,⟨⟨(R u82 Z1323 82),(R Z7766 u118 118),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u113 Z2633 113),Z3868,(R Z5713 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5775 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1398,(R u49 Z2719 49),Z4756⟩,⟨⟨(R u1 Z414 1),(R Z6286 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1655 u94 94),(R u127 Z3063 127),(R Z4969 u100 100)⟩,⟨⟨Z696,(R (R Z6837 u94 94) u118 118),Z696,Z696⟩,(R u40 Z2038 40),(R u63 Z3271 63),Z5171⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z7574,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R u106 Z2386 106),Z3633,Z5503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5835,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1414,(R u127 Z2849 127),(R Z4783 u84 84)⟩,⟨⟨Z491,Z6454,Z491,Z491⟩,(R Z1814 u100 100),(R u63 Z3127 63),(R Z5017 u100 100)⟩,⟨⟨(R u79 Z743 79),(R (R Z6921 u70 70) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2108 u42 42),Z3325,(R Z5235 u84 84)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z7632 u118 118),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u49 Z2518 49),Z3758,Z5584⟩⟩,⟨⟨⟨Z178,Z6026,Z178,Z178⟩,Z1492,(R u113 Z2940 113),Z4857⟩,⟨⟨(R u79 Z555 79),Z6566,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1919 u102 102),Z3194,(R Z5071 u84 84)⟩,⟨⟨(R u15 Z765 15),(R Z6993 u70 70),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 (R u106 Z2271 106) 108),Z3463,(R Z5265 u84 84)⟩,⟨⟨(R Z1287 u81 81),(R (R Z7695 u94 94) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 (R u82 Z2571 82) 113),Z3830,Z5660⟩⟩,⟨⟨⟨(R u15 Z318 15),Z6106,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1553,Z2998,Z4910⟩,⟨⟨(R u15 Z621 15),Z6738,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u38 Z1941 38),(R u127 Z3249 127),Z5136⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7135 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2348,Z3575,(R Z5304 u84 84)⟩,⟨⟨(R u82 Z1334 82),(R Z7852 u118 118),(R u82 Z1334 82),(R u82 Z1334 82)⟩,Z2647,Z3881,Z5728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5780 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1402,(R u38 Z2756 38),Z4767⟩,⟨⟨(R u1 Z426 1),(R Z6310 u85 85),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3096 u44 44),Z4989⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6847,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R u40 (R u38 Z2042 38) 40),(R u127 Z3292 127),Z5190⟩,⟨⟨(R Z1048 u22 22),(R (R Z7586 u94 94) u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2398 u102 102),Z3641,(R Z5522 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5872,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1427,Z2860,Z4811⟩,⟨⟨(R u106 Z500 106),(R Z6486 u118 118),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1821,(R u127 Z3152 127),Z5033⟩,⟨⟨(R u79 Z748 79),(R (R Z6936 u70 70) u85 85),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2164 106) 108),Z3372,(R Z5244 u84 84)⟩,⟨⟨Z1236,(R Z7640 u94 94),Z1236,Z1236⟩,(R u113 Z2527 113),Z3767,(R Z5598 u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z6054 u70 70),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R (R Z1497 u85 85) u94 94),(R u113 Z2956 113),(R Z4864 u100 100)⟩,⟨⟨Z586,Z6662,Z586,Z586⟩,(R u40 (R u38 Z1925 38) 40),Z3199,Z5104⟩,⟨⟨(R u79 Z785 79),(R Z7000 u70 70),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u106 Z2280 106) 108),Z3510,(R (R Z5271 u84 84) u100 100)⟩,⟨⟨Z1292,(R (R Z7728 u94 94) u118 118),Z1292,Z1292⟩,(R u49 Z2595 49),Z3848,(R Z5668 u100 100)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z6130,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u63 (R u15 Z1573 15) 63),Z3006,Z4920⟩,⟨⟨(R u79 Z646 79),(R Z6783 u85 85),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1977,(R u127 Z3253 127),Z5144⟩,⟨⟨Z917,Z7169,Z917,Z917⟩,(R u38 Z2356 38),Z3593,(R Z5309 u84 84)⟩,⟨Z1364,Z2667,Z3886,Z5740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5751,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1390,(R Z2695 u84 84),Z4740⟩,⟨⟨(R u79 Z346 79),Z6166,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1606,(R u63 Z3024 63),(R Z4929 u84 84)⟩,⟨⟨(R u79 Z660 79),Z6819,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u40 (R u38 Z2031 38) 40),(R u127 Z3261 127),(R Z5152 u100 100)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z7351 u94 94) u118 118),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2364,Z3615,Z5443⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5786 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1407,(R u63 Z2820 63),(R (R Z4774 u84 84) u100 100)⟩,⟨⟨Z459,Z6414,Z459,Z459⟩,(R Z1736 u42 42),(R u108 Z3113 108),(R Z5002 u100 100)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6883 u118 118),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,(R u40 Z2047 40),(R u127 Z3298 127),(R (R Z5212 u84 84) u100 100)⟩,⟨⟨(R Z1154 u24 24),(R Z7603 u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3704,Z5541⟩⟩,⟨⟨⟨Z158,Z5978,Z158,Z158⟩,(R Z1442 u84 84),(R (R Z2906 u104 104) u118 118),Z4825⟩,⟨⟨Z506,Z6534,Z506,Z506⟩,(R u40 Z1830 40),(R u127 Z3165 127),(R Z5061 u84 84)⟩,⟨⟨(R u79 Z757 79),(R (R Z6971 u70 70) u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u108 (R u106 Z2177 106) 108),Z3420,(R Z5255 u84 84)⟩,⟨⟨Z1260,(R Z7650 u118 118),Z1260,Z1260⟩,(R u49 Z2542 49),Z3800,(R Z5615 u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6086 u70 70),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1507,Z2987,Z4880⟩,⟨⟨(R u108 Z600 108),(R Z6710 u118 118),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u38 Z1934 38),(R Z3226 u94 94),Z5115⟩,⟨⟨(R u79 Z790 79),(R (R Z7036 u70 70) u118 118),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2319,Z3525,(R (R Z5276 u84 84) u100 100)⟩,⟨⟨(R u82 Z1316 82),(R Z7739 u118 118),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u113 Z2623 113),Z3863,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5765 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1395,(R (R Z2699 u84 84) u100 100),Z4749⟩,⟨⟨(R u88 Z396 88),(R Z6250 u94 94),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1629,(R u127 Z3051 127),(R Z4936 u84 84)⟩,⟨⟨Z691,(R Z6830 u94 94),Z691,Z691⟩,(R u40 Z2035 40),(R u63 Z3267 63),(R Z5156 u100 100)⟩,⟨⟨Z979,(R (R Z7423 u85 85) u94 94),Z979,Z979⟩,Z2378,Z3619,(R Z5470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5832,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1411,(R u127 Z2840 127),(R Z4780 u84 84)⟩,⟨⟨(R Z484 u42 42),(R Z6442 u118 118),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1789,Z3119,Z5010⟩,⟨⟨(R u15 Z732 15),(R (R Z6899 u70 70) u118 118),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2083,Z3318,(R (R Z5225 u84 84) u100 100)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z7627,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u108 Z2493 108),Z3735,(R Z5549 u100 100)⟩⟩,⟨⟨⟨Z164,Z5994,Z164,Z164⟩,Z1452,(R u49 Z2927 49),Z4851⟩,⟨⟨(R u15 Z531 15),(R Z6562 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1911,Z3186,(R Z5068 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R Z6982 u70 70) u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2214 u44 44),Z3456,(R Z5262 u84 84)⟩,⟨⟨(R Z1282 u81 81),(R Z7688 u94 94),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u49 Z2547 49),Z3823,(R Z5653 u100 100)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6095 u70 70) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1516,(R u106 Z2994 106),Z4903⟩,⟨⟨(R u108 Z611 108),(R Z6728 u70 70),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u40 (R u38 Z1938 38) 40),(R u63 Z3237 63),(R Z5128 u100 100)⟩,⟨⟨(R u79 Z794 79),(R Z7124 u94 94),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2339,Z3559,(R Z5300 u84 84)⟩,⟨⟨(R u82 Z1328 82),Z7767,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u113 Z2634 113),Z3874,(R Z5714 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5776 u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1399,(R u113 Z2738 113),Z4757⟩,⟨⟨(R u1 Z415 1),Z6290,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u49 (R u1 Z1669 1) 49),Z3071,Z4980⟩,⟨⟨Z697,Z6839,Z697,Z697⟩,(R u40 Z2039 40),(R u63 Z3273 63),Z5180⟩,⟨⟨(R Z995 u24 24),(R Z7578 u94 94),(R Z995 u24 24),(R Z995 u24 24)⟩,(R u106 Z2387 106),Z3635,Z5509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5836,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1421,(R u127 Z2852 127),(R Z4803 u100 100)⟩,⟨⟨(R u106 Z492 106),Z6458,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1815 u100 100),(R u63 Z3128 63),(R Z5018 u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z6922 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2116 106),Z3351,(R Z5236 u84 84)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R Z7633 u94 94),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u49 Z2524 49),Z3762,Z5585⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6038 u70 70),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R Z1494 u85 85) u94 94),(R u113 Z2943 113),Z4858⟩,⟨⟨(R u79 Z557 79),Z6590,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1920 u102 102),Z3195,(R Z5072 u84 84)⟩,⟨⟨(R u15 Z766 15),(R Z6997 u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 (R u106 Z2272 106) 108),Z3465,(R Z5266 u84 84)⟩,⟨⟨Z1288,(R Z7696 u94 94),Z1288,Z1288⟩,(R u113 (R u82 Z2576 82) 113),Z3832,Z5661⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6110 u85 85),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u63 (R u15 Z1563 15) 63),(R u106 Z3003 106),(R Z4911 u100 100)⟩,⟨⟨(R u15 Z622 15),Z6745,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u38 Z1942 38),(R u127 Z3250 127),Z5137⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z7136,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,(R u38 Z2350 38),Z3578,(R Z5306 u84 84)⟩,⟨(R Z1337 u94 94),Z2664,Z3882,Z5729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5782 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1403,(R u38 Z2767 38),(R Z4769 u84 84)⟩,⟨⟨(R u65 Z440 65),(R Z6338 u85 85),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u108 Z3105 108),Z4990⟩,⟨⟨(R Z719 u70 70),Z6853,(R Z719 u70 70),(R Z719 u70 70)⟩,(R u40 (R u38 Z2043 38) 40),(R u127 Z3293 127),Z5191⟩,⟨⟨Z1129,Z7591,Z1129,Z1129⟩,(R u63 (R u15 Z2411 15) 63),Z3642,Z5531⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5915,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1432,(R u40 Z2871 40),Z4815⟩,⟨⟨(R u106 Z501 106),Z6490,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1822,(R u127 Z3153 127),Z5034⟩,⟨⟨(R u79 Z749 79),(R Z6961 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u108 (R u106 Z2173 106) 108),Z3394,(R Z5245 u84 84)⟩,⟨⟨Z1247,(R (R Z7641 u94 94) u118 118),Z1247,Z1247⟩,(R u113 Z2530 113),Z3774,Z5604⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6058 u70 70) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1501,(R u113 Z2958 113),(R Z4865 u100 100)⟩,⟨⟨(R Z588 u44 44),Z6670,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u40 (R u38 Z1927 38) 40),Z3200,(R Z5105 u100 100)⟩,⟨⟨(R u79 Z786 79),(R (R Z7014 u70 70) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u106 Z2281 106) 108),Z3517,(R (R Z5272 u84 84) u100 100)⟩,⟨⟨Z1294,(R Z7729 u94 94),Z1294,Z1294⟩,(R u49 Z2597 49),Z3854,(R Z5669 u100 100)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6134,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u127 (R u79 Z1589 79) 127),(R u106 Z3008 106),(R Z4923 u84 84)⟩,⟨⟨(R u79 Z647 79),(R (R Z6791 u85 85) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2024 u104 104),(R u127 Z3254 127),Z5145⟩,⟨⟨Z922,(R Z7172 u118 118),Z922,Z922⟩,(R u38 Z2357 38),Z3595,(R Z5310 u84 84)⟩,⟨Z1366,Z2670,(R Z4577 u100 100),Z5747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14423 ok14423)
