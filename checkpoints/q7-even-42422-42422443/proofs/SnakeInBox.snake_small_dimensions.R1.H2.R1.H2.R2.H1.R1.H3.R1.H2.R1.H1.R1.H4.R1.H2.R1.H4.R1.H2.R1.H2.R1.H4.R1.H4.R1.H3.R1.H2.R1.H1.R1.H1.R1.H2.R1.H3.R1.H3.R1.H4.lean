import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 909407) (lf 9002749773083725561864) (lf 57349)) (node (lf 778255) (lf 864780749122306076) (lf 8707691958588081111082) (lf 778255)) (node (lf 103916399583387) (lf 981884780365135896) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 9150548936441364922432) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 9740061028098951421956) (lf 3473693) (lf 882782497342357516) (lf 9740061028098951421956)) (node (lf 31339370061861) (lf 954870335869190202) (lf 7748515314347014651954) (lf 31339370061861)) (node (lf 581699) (lf 837755297698627612) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 860268901815189512) (lf 2007269) (lf 2007269))) (node (node (lf 82209907429036952849072136) (lf 3260743) (lf 9002776801278559600660) (lf 82209907429036952849072136)) (node (lf 131403384971407) (lf 1134986279256260624) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 7822347321140702724136) (lf 59928820162629) (lf 59928820162629)) (node (lf 1076488969238724782) (lf 860278799299035172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3825410069) (lf 3391869) (lf 909817289648767012) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 927820693310636048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 116553870311476) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 909828286174543928) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 1098953083654111240) (lf 1597579)) (node (lf 4362346525) (lf 878307491728326696) (lf 909824986230177840) (lf 4362346525)) (node (lf 4094124061) (lf 117653516156952) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 1117009263874179148) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 11476787339) (lf 3326247) (lf 7453313345080875483148) (lf 11476787339)) (node (lf 11342749833) (lf 113262784528460) (lf 8117477220718175928376) (lf 11342749833)) (node (lf 1630279) (lf 1116978477548535836) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 945830694914506760) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570256915) (lf 3162451) (lf 6936804515414115024916) (lf 5570256915)) (node (lf 62125695688721) (lf 756683905725431824) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405666967755) (lf 9298140890235679752232) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 945846088077295652) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111123) (lf 756694357259911184) (lf 7231970443788607258660) (lf 14698111123)) (node (lf 135801968418983) (lf 9298113855443775946768) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319253) (lf 1117010363385823284) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599027) (lf 945863680263340100) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 7748299120674179547148) (lf 10000343173)) (node (lf 1466531) (lf 963865988708352046) (lf 936852081955274800) (lf 1466531)) (node (lf 139101174472861) (lf 117655261069336) (lf 139101174472861) (lf 139101174472861)) (node (lf 17181573280) (lf 9298113889528636407886) (lf 17181573280) (lf 17181573280))) (node (node (lf 702640716170477700) (lf 3391797) (lf 9002893890470824935436) (lf 702640716170477700)) (node (lf 3288686629) (lf 1135020368882270286) (lf 8707854098070271393852) (lf 3288686629)) (node (lf 1630345) (lf 7084333443002902364200) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 882782499154460684) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 3277149) (lf 8117477200926966628372) (lf 46731190542357)) (node (lf 92487031301390908245950482) (lf 7895990169053459496976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716465226540220432) (lf 864786793483468846) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 112434676557187077582258228) (lf 105014769352746) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 85837127663781805736280076) (lf 1116999919636250640) (lf 8707773020082839044132) (lf 85837127663781805736280076)) (node (lf 66524279136281) (lf 954848888546885656) (lf 66524279136281) (lf 66524279136281)) (node (lf 135254360342726) (lf 954863184077553718) (lf 135254360342726) (lf 135254360342726)) (node (lf 114852675792889672658288700) (lf 1098989367538212938) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 9002749775282748817420) (lf 11208302727)) (node (lf 100617059377319) (lf 116561319460916) (lf 945870276460675120) (lf 100617059377319)) (node (lf 1581121) (lf 9297915703657241051164) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 9298140914424935563348) (lf 1892515) (lf 1892515))) (node (node (lf 11745222795) (lf 3375425) (lf 738671705970737172) (lf 11745222795)) (node (lf 4093943821) (lf 138551552344176) (lf 8707773038774536716358) (lf 4093943821)) (node (lf 1053962173398212802) (lf 9150404808059149271080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389501005) (lf 81370236190740) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 3539313) (lf 765702099828031524) (lf 1237015)) (node (lf 33538661834773) (lf 7822239221555506102288) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361377491) (lf 100063074762804) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 114362027737136) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121508719730829) (lf 116559171977240) (lf 7674674288259443916838) (lf 121508719730829)) (node (lf 136902151184553) (lf 819750793317302296) (lf 136902151184553) (lf 136902151184553)) (node (lf 104575551798932480008470554) (lf 981890277923455040) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104127525053) (lf 8707493781512778776584) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 155659) (lf 2105583) (lf 7674593206973476683784) (lf 155659)) (node (lf 1319055) (lf 927848736091652124) (lf 7674692304856976687146) (lf 1319055)) (node (lf 9224227824150620029098) (lf 954865381221548056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556749) (lf 1116998268758130752) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9731907717) (lf 3408159) (lf 945832893065068556) (lf 9731907717)) (node (lf 89462576903014139050622984) (lf 105558217089088) (lf 9002956961756329164850) (lf 89462576903014139050622984)) (node (lf 1630403) (lf 864776895462899740) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 860278797419986952) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417976457) (lf 3195211) (lf 882786895388868628) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 6715317483540607893520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 9298086847040151207976) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510795824) (lf 860285396368900132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 3506557) (lf 1062939679261065252) (lf 1269787)) (node (lf 31339772796967) (lf 79172354015248) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 136347495530548) (lf 7852433477) (lf 7852433477)) (node (lf 16712130805) (lf 1062950674377728056) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1089541) (lf 17249050873) (lf 8707691939896383438856) (lf 1089541)) (node (lf 10805813393) (lf 1116999921246863400) (lf 1098976173398310960) (lf 10805813393)) (node (lf 35738221977629) (lf 138546787221528) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 1117010363385823308) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13624500363) (lf 3391789) (lf 8707691942095406694412) (lf 13624500363)) (node (lf 3959808043) (lf 117660831105100) (lf 7305793462074738245692) (lf 3959808043)) (node (lf 12027736550504384708614) (lf 8043708243428550230044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1098953083654496264) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3293523) (lf 7305757411287486660628) (lf 10403094675)) (node (lf 4362477585) (lf 7600815242275805528080) (lf 4362477585) (lf 4362477585)) (node (lf 1071971074416656582) (lf 819750793317351470) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846315699) (lf 1098983323445657636) (lf 16846315699) (lf 16846315699))) (node (node (lf 8043618171440365453450) (lf 107212047810576) (lf 7748479277853414228004) (lf 8043618171440365453450)) (node (lf 9076653869361651826838) (lf 9298122862643030704144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 136347495825460) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315739) (lf 1098986074036666436) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 6125057699778824273932) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 95668451278894) (lf 1098981670956531760) (lf 88255274414891845003001860)) (node (lf 1135012671898730652) (lf 136347495825432) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 9298122896727891165262) (lf 942183) (lf 942183))) (node (node (lf 85771370446980) (lf 3424567) (lf 7674755338759085572108) (lf 85771370446980)) (node (lf 4093992997) (lf 1117009268907638868) (lf 7674755369545411149892) (lf 4093992997)) (node (lf 1712265) (lf 819747494782468136) (lf 1712265) (lf 1712265)) (node (lf 16040943819) (lf 936825694683004940) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237074) (lf 3162467) (lf 8707809040083765051412) (lf 83418980840616371656237074)) (node (lf 133603213631667) (lf 819734300642934800) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712273) (lf 7822347324439237607470) (lf 1712273) (lf 1712273)) (node (lf 139104933028083) (lf 891806191083634730) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914386186389) (lf 107212852920344) (lf 8707854084876131860516) (lf 103914386186389)) (node (lf 31339638497305) (lf 92362466721816) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108003719927611542) (lf 7822284280641524072506) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245805) (lf 990907373118521426) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208417415) (lf 3522835) (lf 765688905688498188) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 136350381572148) (lf 1062964968028782640) (lf 6715398561535624495238)) (node (lf 96718788228421268288241696) (lf 783712104586002460) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 981902374027870294) (lf 1990851) (lf 1990851))) (node (node (lf 1187857) (lf 3506497) (lf 7748371182666264117268) (lf 1187857)) (node (lf 11068316686594471133196) (lf 783705503086870544) (lf 9002956974950468698186) (lf 11068316686594471133196)) (node (lf 8634058124478159274122) (lf 7600923341861002149928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913375466) (lf 882810540257738772) (lf 16913375466) (lf 16913375466))) (node (node (lf 3691175943) (lf 3309941) (lf 7305676355290286866468) (lf 3691175943)) (node (lf 64324987412501) (lf 7084387473004291375120) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 102262098051124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 120952655151152) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414157133615939724) (lf 117660831105048) (lf 846770192460939306) (lf 8117414157133615939724)) (node (lf 1116998273120780456) (lf 95665028186136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003542139091) (lf 7822347334334842257472) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 6789068426640514777096) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 2056383) (lf 8707628889501600137224) (lf 1204357)) (node (lf 1564827) (lf 107212853608476) (lf 9002902914162754109482) (lf 1564827)) (node (lf 1548349) (lf 954868679756480536) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043788) (lf 963883575726948428) (lf 12839492372788973043788) (lf 12839492372788973043788))) (node (node (lf 1138699) (lf 3522847) (lf 6789203536828359393292) (lf 1138699)) (node (lf 101716168335525) (lf 954870336271843392) (lf 8707709980683172020280) (lf 101716168335525)) (node (lf 11953940565911115702338) (lf 864776897878818844) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15369543845) (lf 74773166424072) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 3408207) (lf 990873288056373268) (lf 7674566190327676371080)) (node (lf 4362477615) (lf 7600761199080276983824) (lf 4362477615) (lf 4362477615)) (node (lf 59929625468941) (lf 9150539916047970631720) (lf 59929625468941) (lf 59929625468941)) (node (lf 1990771) (lf 882795693293994020) (lf 1990771) (lf 1990771))) (node (node (lf 3959644179) (lf 3408255) (lf 7305712384087305895972) (lf 3959644179)) (node (lf 93696104730989123407855638) (lf 7896134284241535614992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 113257214492724) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114361) (lf 891816086688284732) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 1319057) (lf 878301994572759086) (lf 909828284765110320) (lf 1319057)) (node (lf 68723839311901) (lf 113257214492696) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 1135026961187029068) (lf 778319) (lf 778319))) (node (node (lf 15944059559941) (lf 3522861) (lf 7748479264659274694668) (lf 15944059559941)) (node (lf 129205167055019) (lf 138551552344140) (lf 9002893916859104002108) (lf 129205167055019)) (node (lf 15503909063) (lf 7896161312436369653788) (lf 15503909063) (lf 15503909063)) (node (lf 2040037) (lf 738667311078342668) (lf 2040037) (lf 2040037))) (node (node (lf 14161207443) (lf 3277145) (lf 8707709960891962720276) (lf 14161207443)) (node (lf 62126769446953) (lf 756683909751963664) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071970524325265550) (lf 95665028235310) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306159669) (lf 860288695038050342) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 51131384569883) (lf 107212048007184) (lf 7453367401470543560740) (lf 51131384569883)) (node (lf 31339772813353) (lf 1116971880479064080) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 7600923349557583544374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 945864779774967878) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 6936714439023520940044) (lf 13221798021)) (node (lf 1368103) (lf 1135002774548742190) (lf 1062957271447273520) (lf 1368103)) (node (lf 532543) (lf 7084306414808068325404) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1117005965339525198) (lf 1892581) (lf 1892581))) (node (node (lf 5301739535) (lf 3277113) (lf 9002920912068589207564) (lf 5301739535)) (node (lf 7315365931) (lf 117660831318102) (lf 9002920942854914785348) (lf 7315365931)) (node (lf 58829979623499) (lf 963862685005807656) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 1062926485121654796) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670547) (lf 3539303) (lf 9003074038853966594068) (lf 117108525670547)) (node (lf 1089971177395601554) (lf 954842291477315600) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102157552558725185994768402) (lf 8043735274921919152174) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 1098971775352168490) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88521223348365) (lf 107214597963800) (lf 801731996492890150) (lf 88521223348365)) (node (lf 66524816023593) (lf 927833887449874456) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120868889) (lf 954865381221695546) (lf 8120868889) (lf 8120868889)) (node (lf 141304224719085) (lf 1062970465587028060) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1122313) (lf 3326229) (lf 7305676342096147333132) (lf 1122313)) (node (lf 8486322024707295297670) (lf 107214598144054) (lf 1099008059235991600) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 954848888547082268) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1135024762163953750) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3195205) (lf 6567788569145960087572) (lf 44531361882121)) (node (lf 1433647) (lf 864770297587499024) (lf 8707854109065387671632) (lf 1433647)) (node (lf 44535388921869) (lf 864783494948585512) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 909808494965243924) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 3424633) (lf 8117333094534983532580) (lf 14429642899)) (node (lf 31339638464533) (lf 9150422809263519252496) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241820755) (lf 927847081589604404) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 134148203995184) (lf 16712130791) (lf 16712130791))) (node (node (lf 270359) (lf 136352529055768) (lf 936842186350526506) (lf 270359)) (node (lf 67624059232307) (lf 116553870114840) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126020867820241098) (lf 9150512907644345892928) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056887) (lf 6272631650169745866760) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1204359) (lf 1153058960071049406) (lf 882780298319101960) (lf 1204359)) (node (lf 855771900466610318) (lf 107213658423336) (lf 9003074050948594499626) (lf 855771900466610318)) (node (lf 68723839311931) (lf 1116998268757737496) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853205) (lf 1135020364117164108) (lf 14832853205) (lf 14832853205))) (node (node (lf 9597722763) (lf 3309861) (lf 8707664920497642422284) (lf 9597722763)) (node (lf 12416524455) (lf 107215269527616) (lf 7748515317645549535288) (lf 12416524455)) (node (lf 97926681115943859833552900) (lf 954848888547278876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958119) (lf 882780300131205128) (lf 1958119) (lf 1958119))) (node (node (lf 936836693155217544) (lf 3178833) (lf 6936777493816350752788) (lf 936836693155217544)) (node (lf 26941189333009) (lf 702640714223419408) (lf 26941189333009) (lf 26941189333009)) (node (lf 100949364644900102929465358) (lf 9150548923247225389096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 909817291058266148) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361547) (lf 3539327) (lf 7305739405685070168100) (lf 10537361547)) (node (lf 135802102669491) (lf 7896161305839299887120) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206611) (lf 1117009263874179124) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 891820484734795844) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 6789068428839538032652) (lf 2483200005)) (node (lf 417827) (lf 95668450983982) (lf 1062950674377408560) (lf 417827)) (node (lf 8389107741) (lf 116555749425176) (lf 8389107741) (lf 8389107741)) (node (lf 17181671632) (lf 7896161339924160348238) (lf 17181671632) (lf 17181671632))) (node (node (lf 5167521805) (lf 3457327) (lf 7674728317161321299980) (lf 5167521805)) (node (lf 1053944579064422562) (lf 963883583041880142) (lf 8707773033276978577468) (lf 1053944579064422562)) (node (lf 1630405) (lf 963856089681149980) (lf 1630405) (lf 1630405)) (node (lf 136354878750888) (lf 860285394758287372) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 8117450179329202356244) (lf 7748434236364146507923)) (node (lf 32439284441139) (lf 6715398548333900709904) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434513) (lf 837765195719196718) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305913909) (lf 936839988334166054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51131384569869) (lf 963877532305375248) (lf 8707755005684329529380) (lf 51131384569869)) (node (lf 35737953558553) (lf 85765396856856) (lf 35737953558553) (lf 35737953558553)) (node (lf 7986667603) (lf 954863182198439990) (lf 7986667603) (lf 7986667603)) (node (lf 68727329235005) (lf 936859779543466058) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 7674584201973245181964) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 105564055535668) (lf 936859778536783920) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 7895963154052764991516) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 963886876006727764) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 3440955) (lf 9002956940865608237068) (lf 9731956875)) (node (lf 7315267621) (lf 1117012567442522202) (lf 9002956971651933814852) (lf 7315267621)) (node (lf 99740291179273090748661770) (lf 7084369471799921393704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194661) (lf 860277698713649172) (lf 7584194661) (lf 7584194661))) (node (node (lf 116558702747794) (lf 3441009) (lf 6936723459416915230756) (lf 116558702747794)) (node (lf 31339638579237) (lf 1116971880478572560) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 1135002771931398190) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 107764957872176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506840682637) (lf 10939367448) (lf 891803990382477350) (lf 121506840682637)) (node (lf 94300641405253634983526424) (lf 92366493253656) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1794139) (lf 1116994970223247418) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 5460866824533992112136) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 9002776796880513089548) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 1116999922186387510) (lf 7748461271151486107698) (lf 22542605918217)) (node (lf 1153027620231151776) (lf 1134992876326256668) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1135043453861691504) (lf 7852564549) (lf 7852564549))) (node (node (lf 82208726765350394861289480) (lf 3342661) (lf 6789167512429386874900) (lf 82208726765350394861289480)) (node (lf 91277957943850287122169870) (lf 963849490866044944) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625469003) (lf 954855485617045544) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 990873288258060308) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870385950048390) (lf 3539321) (lf 828752495148138532) (lf 963870385950048390)) (node (lf 64325524299813) (lf 7896071233846752313360) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995625029) (lf 105560632983604) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 936846585403932722) (lf 16577880247) (lf 16577880247))) (node (node (lf 221199) (lf 89620667072540) (lf 6936777505910978658346) (lf 221199)) (node (lf 94905178124558541550600218) (lf 138546787024920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 9150539929242110165056) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 6936714436824497684488) (lf 1007727) (lf 1007727)))))) (node (node (node (node (node (lf 90117) (lf 115457138689183988937637950) (lf 747672308155727880) (lf 90117)) (node (lf 86441664369572614215221262) (lf 878307490923020316) (lf 7231970447087142141994) (lf 86441664369572614215221262)) (node (lf 138001394393259) (lf 100063074762776) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605901) (lf 981890279399964736) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 92918464454791) (lf 3490077) (lf 891789696731316236) (lf 92918464454791)) (node (lf 26940786647049) (lf 963877535123947578) (lf 7453376416366379712562) (lf 26940786647049)) (node (lf 614467) (lf 837755300114546716) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 666607518017028104) (lf 1876165) (lf 1876165))) (node (node (lf 82209907429036952849055752) (lf 3293511) (lf 801722100888240148) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 6198808649475800924176) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 8043708250025619996712) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722499121) (lf 860280998322323492) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214797321) (lf 3416479) (lf 936838887815643172) (lf 2214797321)) (node (lf 93091568025198314593337364) (lf 954842291477512208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820741) (lf 117653516156980) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 936853738202202168) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 9002812823478508863496) (lf 1335443)) (node (lf 2214797329) (lf 927848736896958504) (lf 936846584397054000) (lf 2214797329)) (node (lf 8389107771) (lf 119852807847960) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 1135023662652096588) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624270987) (lf 3375401) (lf 7674674273965792755724) (lf 13624270987)) (node (lf 12416524425) (lf 116559171977292) (lf 8707773031077955321912) (lf 12416524425)) (node (lf 12027736550504854511682) (lf 1134992876326453276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570453523) (lf 3195219) (lf 8707691946493453205524) (lf 5570453523)) (node (lf 4362477609) (lf 6862945479326081286160) (lf 4362477609) (lf 4362477609)) (node (lf 114912858300559) (lf 1116985074618597416) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880275) (lf 990896932388569124) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627467) (lf 878294295977984016) (lf 7305757420083579682852) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 8043744265628499492880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 119854284357684) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599019) (lf 990899676537126980) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 8117234002149041668108) (lf 11074084997)) (node (lf 1351717) (lf 963877534318641198) (lf 945859281344233520) (lf 1351717)) (node (lf 105565801365660) (lf 1135024762163740696) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 8043744299713359953998) (lf 843877) (lf 843877))) (node (node (lf 702640716170477700) (lf 3424565) (lf 7453376395475658784780) (lf 702640716170477700)) (node (lf 4094042155) (lf 963886881576763476) (lf 9003074060844199149628) (lf 4094042155)) (node (lf 1712325) (lf 783718699239850024) (lf 1712325) (lf 1712325)) (node (lf 16846266603) (lf 891789698409218060) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3293533) (lf 8707773011286746021908) (lf 46732801155093)) (node (lf 92487031319405306755432466) (lf 783705507516235792) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712335) (lf 9150449847353957941294) (lf 1712335) (lf 1712335)) (node (lf 112434528969722038816768052) (lf 860288695306485802) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663780156267462668) (lf 1134986279256350736) (lf 8707800041680603316260) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 963856087935844376) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211594469526) (lf 1116992771199991862) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852675792889672121417788) (lf 945870277333106768) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 747674507178983436) (lf 13355786375)) (node (lf 127005338443943) (lf 117660831105076) (lf 990906273405468720) (lf 127005338443943)) (node (lf 35738222010417) (lf 783712100559470620) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 1117009263874408532) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3408193) (lf 6789140490831622602772) (lf 11745222791)) (node (lf 7315365925) (lf 1135043458626453624) (lf 8707854103567829532742) (lf 7315365925)) (node (lf 981897982089117834) (lf 837761897184313384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 860285395295158292) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3691192343) (lf 3178869) (lf 6789167521225479897124) (lf 3691192343)) (node (lf 64325524299827) (lf 819734304535265296) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953375891) (lf 1116992771199516724) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 114355585286192) (lf 2023543) (lf 2023543))) (node (node (lf 6936696433977169445004) (lf 116553870237720) (lf 8707709970787567370278) (lf 6936696433977169445004)) (node (lf 105565532897448) (lf 864786790262095896) (lf 105565532897448) (lf 105565532897448)) (node (lf 104576584825608357357961242) (lf 105560633081920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 6051198663690790535176) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105535) (lf 765686706665242632) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 954870333855924252) (lf 8707709972986590625834) (lf 1564833)) (node (lf 9224227824150620029082) (lf 102262098051096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51132995575837) (lf 1135012667536048192) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 11342520453) (lf 3440927) (lf 990868890009862156) (lf 11342520453)) (node (lf 10920724719606218145828) (lf 107215269232704) (lf 8707854092572713254962) (lf 10920724719606218145828)) (node (lf 1663171) (lf 7822284264148849655836) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 747672311309844488) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697043081) (lf 3244363) (lf 909808493555744788) (lf 114908697043081)) (node (lf 1071961176664227982) (lf 6862891436130552741904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59929625468997) (lf 7896161319033439420456) (lf 59929625468997) (lf 59929625468997)) (node (lf 111225898279995991998988336) (lf 860288694903832612) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1946378259) (lf 3539325) (lf 1098968476816900132) (lf 1946378259)) (node (lf 65424767508531) (lf 1116971880478769168) (lf 65424767508531) (lf 65424767508531)) (node (lf 5704818709) (lf 138546787221556) (lf 5704818709) (lf 5704818709)) (node (lf 136905775554745) (lf 1098979471933562936) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 2105597) (lf 9002839845076273135624) (lf 872488965)) (node (lf 12953329821) (lf 1135014319756378152) (lf 846777889042399280) (lf 12953329821)) (node (lf 68723839311925) (lf 954876376337989656) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135028616763703452) (lf 1135024762163740748) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 1155085) (lf 3440941) (lf 7231970430594467725324) (lf 1155085)) (node (lf 3959775243) (lf 119859854393420) (lf 7453367414664683094076) (lf 3959775243)) (node (lf 98531217821735768159698950) (lf 927827292662120476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040039) (lf 860268902083624972) (lf 2040039) (lf 2040039))) (node (node (lf 12013707411) (lf 3342675) (lf 7453331363877431509012) (lf 12013707411)) (node (lf 7583834161) (lf 7822176171160722800656) (lf 7583834161) (lf 7583834161)) (node (lf 936862535504150670) (lf 837765192095268910) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16309182643) (lf 1098968476817285156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 878301992559493136) (lf 8117414159328276348964) (lf 1286173)) (node (lf 9076653868811560468630) (lf 981863891120898064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 138546787516468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315707) (lf 1098986069003329604) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 6272631652368769122316) (lf 13221601413)) (node (lf 125355601207458) (lf 107214061568046) (lf 909834881834975280) (lf 125355601207458)) (node (lf 138551150198940) (lf 138546787516440) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 981897975981359182) (lf 942187) (lf 942187))) (node (node (lf 85771571798148) (lf 3473719) (lf 7748542315054057996300) (lf 85771571798148)) (node (lf 2885984269) (lf 1135023667417153620) (lf 7748542345840383574084) (lf 2885984269)) (node (lf 114362498449544) (lf 864783491727261736) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943787) (lf 945860934504169484) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 3309923) (lf 9002956945263654748180) (lf 83418980840614172431630340)) (node (lf 133603213598867) (lf 864770297587728400) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728595) (lf 8043708253324154880046) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 909820589593149482) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914386186381) (lf 107213658325016) (lf 9003074047650059616292) (lf 103914386186381)) (node (lf 66524279119913) (lf 819747494782369816) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120885333) (lf 864793390553235514) (lf 8120885333) (lf 8120885333)) (node (lf 139105067245757) (lf 1062964968028889170) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 6567806579146423091212) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 136352529055796) (lf 1098993765584617520) (lf 8486322024707362447522)) (node (lf 96718788228421268288176160) (lf 837755296490618908) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990819) (lf 9150566962934502342742) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854093) (lf 3522881) (lf 8707601874500905631764) (lf 26939175854093)) (node (lf 11068532865974057386020) (lf 79168327057424) (lf 8707854105766852788298) (lf 11068532865974057386020)) (node (lf 44535388921925) (lf 7822284270745919422504) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554371817700) (lf 882786897200971796) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838659591) (lf 3342709) (lf 7453250307880231714852) (lf 5838659591)) (node (lf 33538930286629) (lf 837748700628860944) (lf 33538930286629) (lf 33538930286629)) (node (lf 8929206032956583854226) (lf 1116994970222805044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 129755190755376) (lf 7986798647) (lf 7986798647))) (node (node (lf 8117414155484147122316) (lf 119859854393368) (lf 882798990016774186) (lf 8117414155484147122316)) (node (lf 136352328261800) (lf 100059182432280) (lf 136352328261800) (lf 136352328261800)) (node (lf 138003542139083) (lf 7896134310629814681664) (lf 138003542139083) (lf 138003542139083)) (node (lf 9335178535360133824700) (lf 8707529810309797806088) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 2023663) (lf 801715503818473480) (lf 1335429)) (node (lf 1237135) (lf 1116999920441557020) (lf 8707800044979138199594) (lf 1237135)) (node (lf 35738222026805) (lf 963875879145439256) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839352759550854397980) (lf 981897974504865868) (lf 12839352759550854397980) (lf 12839352759550854397980))) (node (node (lf 5033271307) (lf 3178789) (lf 6936777489418304241676) (lf 5033271307)) (node (lf 92919941079177) (lf 963877535526600768) (lf 9002857885863061717048) (lf 92919941079177)) (node (lf 11953868503918561476612) (lf 9150449837458353291292) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 860285394489851912) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 3457359) (lf 1062930883168043028) (lf 936828446616682632)) (node (lf 3288719377) (lf 7822122127965194256400) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 9298113868637915480104) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 891817740586237988) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107127827) (lf 3441023) (lf 7748434241857140441124) (lf 6107127827)) (node (lf 93696104730989123407757334) (lf 8043708236831480463376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 1117005965339246644) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 909830485197799484) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1409392645) (lf 2105537) (lf 8707773004689676255240) (lf 1409392645)) (node (lf 1581217) (lf 837765199141748782) (lf 936849882931986480) (lf 1581217)) (node (lf 4094074909) (lf 1135020364117164056) (lf 4094074909) (lf 4094074909)) (node (lf 17248788689) (lf 136347495825484) (lf 17248788689) (lf 17248788689))) (node (node (lf 1140957189) (lf 3359023) (lf 8707709956493916209164) (lf 1140957189)) (node (lf 129204361715851) (lf 954876381639639118) (lf 7453376421863937851452) (lf 129204361715851)) (node (lf 127008023109831) (lf 954848890426392604) (lf 127008023109831) (lf 127008023109831)) (node (lf 16711983273) (lf 860280996711710732) (lf 16711983273) (lf 16711983273))) (node (node (lf 12013756563) (lf 3359067) (lf 9002857866071852417044) (lf 12013756563)) (node (lf 62125695639569) (lf 9150341744470226436112) (lf 62125695639569) (lf 62125695639569)) (node (lf 1712209) (lf 1116988373152989230) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 882810541465698342) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537050976269) (lf 927848735286345744) (lf 8117450188125295378468) (lf 33537050976269)) (node (lf 31339772813337) (lf 1134986279256981520) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 8043645207327418089526) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 990900776048754758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3391755) (lf 7231862344203410636812) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 1135014320159031342) (lf 1098986069003108400) (lf 30239724216359)) (node (lf 516155) (lf 756690504405811228) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1135020364117442638) (lf 1925349) (lf 1925349))) (node (node (lf 5301723147) (lf 3309881) (lf 7748569336651822268428) (lf 5301723147)) (node (lf 7315218445) (lf 1117010368419266646) (lf 8707800059272789360708) (lf 7315218445)) (node (lf 50032947060747) (lf 92366493351976) (lf 50032947060747) (lf 50032947060747)) (node (lf 9224444023324234301610) (lf 1062926485121916940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670533) (lf 3285391) (lf 6272640672762163413028) (lf 117108525670533)) (node (lf 1089973376418857106) (lf 963849490866274320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438002440724053245970) (lf 954858786031042606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205973) (lf 105015306240048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 103914654638229) (lf 107214866432024) (lf 828753594659766310) (lf 103914654638229)) (node (lf 66524816023577) (lf 954855485616750616) (lf 66524816023577) (lf 66524816023577)) (node (lf 189124053745748) (lf 1116994970222952506) (lf 189124053745748) (lf 189124053745748)) (node (lf 141304224719069) (lf 1098999263142862940) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 22541129293831) (lf 3408153) (lf 7674611223571009454092) (lf 22541129293831)) (node (lf 1384489) (lf 954870335600754742) (lf 6936804531906789441586) (lf 1384489)) (node (lf 869299194305118368) (lf 963856087936040988) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 9298276023513268551766) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398541) (lf 3227973) (lf 6936723450620822208532) (lf 44533509398541)) (node (lf 26941189349415) (lf 79169937670160) (lf 9003002015344788996178) (lf 26941189349415)) (node (lf 51132458688581) (lf 9150449844055423057960) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 936830092729516052) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282159239) (lf 3449251) (lf 8707628904894762926116) (lf 12282159239)) (node (lf 64325255864357) (lf 9297996761853464100880) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 954868679756480564) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 860290894866645042) (lf 16712130775) (lf 16712130775))) (node (node (lf 270351) (lf 138551552344088) (lf 990885382684278826) (lf 270351)) (node (lf 94902964506261946789871642) (lf 117653515960344) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 990912328639266970) (lf 9298086860234290741312) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056879) (lf 738665108900970504) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1597575) (lf 2105473) (lf 936823494652854280) (lf 1597575)) (node (lf 1318945) (lf 878301994170105896) (lf 828760191729549360) (lf 1318945)) (node (lf 4094124085) (lf 1135012667535654936) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 963886874261880908) (lf 16980353243) (lf 16980353243))) (node (node (lf 10403029131) (lf 3326245) (lf 6936804511016068513804) (lf 10403029131)) (node (lf 11342766217) (lf 1116999922857476160) (lf 8117450199120411656248) (lf 11342766217)) (node (lf 15369674949) (lf 963856087936237596) (lf 15369674949) (lf 15369674949)) (node (lf 2023655) (lf 891787499385962504) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 3211601) (lf 7305712375291212873748) (lf 1204243)) (node (lf 62125695688745) (lf 9150287701274697891856) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929432590) (lf 9298122875837170237480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 936853736860024868) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550643867) (lf 95668450910254) (lf 7674674287159932289060) (lf 12550643867)) (node (lf 101717107859607) (lf 8043735258429244735504) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785941) (lf 1135023662652096564) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 909834883244310596) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 1351843) (lf 107214061273134) (lf 1098979471933243440) (lf 1351843)) (node (lf 106115557187741) (lf 1117009263874179096) (lf 106115557187741) (lf 106115557187741)) (node (lf 14765654176) (lf 8043735292514105196622) (lf 14765654176) (lf 14765654176))) (node (node (lf 5167620109) (lf 3522863) (lf 7748515293456293724172) (lf 5167620109)) (node (lf 1053937981793255562) (lf 113262784806990) (lf 9002920938456868274236) (lf 1053937981793255562)) (node (lf 13356277897) (lf 981870488190664732) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 860288693293219852) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3539291) (lf 8707745989688981749780) (lf 1220629)) (node (lf 30240126951443) (lf 6862972500923845558288) (lf 30240126951443) (lf 30240126951443)) (node (lf 62127843418129) (lf 864786791067549742) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329300533) (lf 990883183862710310) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 85835946946058649289785356) (lf 981891930814890000) (lf 9002902910864219226148) (lf 85835946946058649289785356)) (node (lf 66524816023607) (lf 864776894657298456) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151127) (lf 100063074943030) (lf 5839151127) (lf 5839151127)) (node (lf 68726792364093) (lf 945866978798223434) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 7748371178268217606156) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 107215269134388) (lf 990902974870536240) (lf 88859811084653856798556166)) (node (lf 1564859) (lf 8043537106642709839900) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 9150548947436481200212) (lf 1925351) (lf 1925351))) (node (node (lf 9731956871) (lf 3473723) (lf 8707854071681992327180) (lf 9731956871)) (node (lf 4094042125) (lf 1135026965952036954) (lf 8707854102468317904964) (lf 4094042125)) (node (lf 99740291233316286277107722) (lf 819747496258879528) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 738671709124853780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116558232961156) (lf 3457393) (lf 7231871364596804927524) (lf 116558232961156)) (node (lf 31339638579221) (lf 1134986279256490000) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605092925651) (lf 837769590141796404) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 107758515421232) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914386137229) (lf 13086851096) (lf 936839987327270950) (lf 103914386137229)) (node (lf 106115288719529) (lf 1116985074618007576) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 927847081589702720) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 6051162634893771505672) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740061023700435124228) (lf 3375389) (lf 801717702841729036) (lf 9740061023700435124228)) (node (lf 31339370061863) (lf 1135014320695902262) (lf 8707691962986127622194) (lf 31339370061863)) (node (lf 1153027620231119008) (lf 819740899189112860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 105014367084580) (lf 7852564517) (lf 7852564517))) (node (node (lf 82209907356971112272592904) (lf 3162439) (lf 7305676346494193844244) (lf 82209907356971112272592904)) (node (lf 91277957943850287122137102) (lf 981863889643962384) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132458688525) (lf 92366493548584) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1062930883168428052) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910025) (lf 3187075) (lf 846766893926055972) (lf 1677910025)) (node (lf 64325524299797) (lf 864770300809052176) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045651) (lf 1116998268757737524) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1062947375842844722) (lf 16577781975) (lf 16577781975))) (node (node (lf 778267) (lf 107212853116956) (lf 6936804527508742930474) (lf 778267)) (node (lf 103916399648939) (lf 864791188308672536) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 9298113881832055013440) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 7231862342004387381256) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 155653) (lf 2105595) (lf 6789149491433807593480) (lf 155653)) (node (lf 1319067) (lf 107212853313564) (lf 7305757423382114566186) (lf 1319067)) (node (lf 138001260109979) (lf 1116992771199516696) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398229021) (lf 9150566950839874437184) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 9731907719) (lf 3522845) (lf 909804095509233676) (lf 9731907719)) (node (lf 31338833158153) (lf 105558217064483) (lf 9002902918560800620594) (lf 31338833158153)) (node (lf 680003) (lf 9150422815860589019164) (lf 680003) (lf 680003)) (node (lf 1876133) (lf 860277697908342792) (lf 1876133) (lf 1876133))) (node (node (lf 79724190736521) (lf 3342663) (lf 828743699055116308) (lf 79724190736521)) (node (lf 855780147877691534) (lf 6420169578360718196752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625501773) (lf 927833889731887144) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323242064) (lf 105014366699556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3825410057) (lf 3441021) (lf 945846087204601892) (lf 3825410057)) (node (lf 93091568025198314593222676) (lf 963849490866470928) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7852499029) (lf 119852807847988) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 936849883938816056) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1597587) (lf 8658034753) (lf 6936804508817045258248) (lf 1597587)) (node (lf 4362346521) (lf 963877533915988008) (lf 945853783786012720) (lf 4362346521)) (node (lf 68723570860061) (lf 7516815384) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832803997) (lf 981902372551442508) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476885643) (lf 3424553) (lf 7748461250260765179916) (lf 11476885643)) (node (lf 828755251310133384) (lf 116561319460940) (lf 8707800052675719594040) (lf 828755251310133384)) (node (lf 12027664488512300269574) (lf 7822347314543632957468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 1062924286098661384) (lf 16577781959) (lf 16577781959))) (node (node (lf 82814444134824463330082835) (lf 3227987) (lf 9002839851673342902292) (lf 82814444134824463330082835)) (node (lf 3288670225) (lf 7084306408210998558736) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 1134999473396514856) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 1062954526426628132) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111115) (lf 783715955024183312) (lf 7453331372673524531236) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 963849492611383312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1117012562409111604) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 1062957277017636932) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8707529812508821061644) (lf 13221568645)) (node (lf 3557105701) (lf 981880387217866798) (lf 990895278289027120) (lf 3557105701)) (node (lf 138551351550138) (lf 119854284357656) (lf 138551351550138) (lf 138551351550138)) (node (lf 876645) (lf 963883577471844430) (lf 876645) (lf 876645))) (node (node (lf 79174300680324) (lf 3359031) (lf 8707754992490189996044) (lf 79174300680324)) (node (lf 3288686605) (lf 981901280086278228) (lf 7453376426261984362564) (lf 3288686605)) (node (lf 14027366537) (lf 783718701655769128) (lf 14027366537) (lf 14027366537)) (node (lf 15906726091) (lf 909804095509356556) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3318163) (lf 7748569341049868779540) (lf 46732801187861)) (node (lf 92487031319406406267060242) (lf 9150368766067990708240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14027448465) (lf 954858784151928878) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 882810541734133802) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736230924) (lf 1134986279256612880) (lf 8707809048879858073636) (lf 85837127663781805736230924)) (node (lf 35737953542169) (lf 85769423388696) (lf 35737953542169) (lf 35737953542169)) (node (lf 135254360342678) (lf 1135007169977909302) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852565098911132447113276) (lf 990906273606893648) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3424531) (lf 7305658327697637818380) (lf 11208351879)) (node (lf 100616656707719) (lf 119859854393396) (lf 1062963868517138480) (lf 100616656707719)) (node (lf 96716463925156082222497824) (lf 783712102170083356) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925315) (lf 1135023662652325972) (lf 1925315) (lf 1925315))) (node (node (lf 13892706439) (lf 3440961) (lf 6936714443421567451156) (lf 13892706439)) (node (lf 7315169293) (lf 702640708586242064) (lf 8707800062571324244042) (lf 7315169293)) (node (lf 1053955576127045770) (lf 9150422822457658785832) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554371817700) (lf 860288693830090772) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838675991) (lf 3195253) (lf 6936741473815424745508) (lf 5838675991)) (node (lf 29140480991253) (lf 9150404794865009737744) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929206034056162730178) (lf 864793387331960884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 115461539381296) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117288054694580748428) (lf 116561319460888) (lf 8707755006783841157158) (lf 8117288054694580748428)) (node (lf 136352328261814) (lf 95662612267032) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 1116998268757835840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131196) (lf 666607514862911496) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1106053) (lf 2056439) (lf 6789167505832317108232) (lf 1106053)) (node (lf 1269911) (lf 963877533110681628) (lf 9002857878166480322602) (lf 1269911)) (node (lf 9224227824150619963546) (lf 105558217064472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 9298276011418640646208) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11342585993) (lf 3473695) (lf 1062926485121531916) (lf 11342585993)) (node (lf 10920724719606218145800) (lf 927847087293972544) (lf 9003074055346641010738) (lf 10920724719606218145800)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 74771018940424) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817677) (lf 3260747) (lf 936830091722620948) (lf 114909770817677)) (node (lf 8781505959233624260750) (lf 7084252365015470014480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132458639373) (lf 8043735271623384268840) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323012656) (lf 860290893927120932) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3959660571) (lf 3359103) (lf 6789203550022498926628) (lf 3959660571)) (node (lf 93694038668630720082395158) (lf 1134986279256686608) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433429) (lf 954876376337989684) (lf 7852433429) (lf 7852433429)) (node (lf 16712130745) (lf 882810542942093372) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1409359877) (lf 17249050817) (lf 8707709954294892953608) (lf 1409359877)) (node (lf 1319069) (lf 95668450787374) (lf 882806686598234160) (lf 1319069)) (node (lf 4362575901) (lf 963883575726948376) (lf 4362575901) (lf 4362575901)) (node (lf 778331) (lf 119854284357708) (lf 778331) (lf 778331))) (node (node (lf 15944059559947) (lf 3457325) (lf 7305757406889440149516) (lf 15944059559947)) (node (lf 7181131819) (lf 13087146060) (lf 7748515319844572790844) (lf 7181131819)) (node (lf 14430101703) (lf 9150512887853136592924) (lf 14430101703) (lf 14430101703)) (node (lf 16711999657) (lf 666609717040283660) (lf 16711999657) (lf 16711999657))) (node (node (lf 14161191059) (lf 3178841) (lf 7748479269057321205780) (lf 14161191059)) (node (lf 7583703057) (lf 7895963147455695224848) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656526) (lf 864786790262145070) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9224480056519836713138) (lf 105014500917286) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944730714125) (lf 864780748316999696) (lf 8707709969688055742500) (lf 15944730714125)) (node (lf 1515577) (lf 9150566924451595370512) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 1135043453861691444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 909835982755938374) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 738667307924226060) (lf 11074183301)) (node (lf 1026913085091496068) (lf 1116988376039227438) (lf 936856480001851440) (lf 1026913085091496068)) (node (lf 138551351550108) (lf 1135043453861691416) (lf 138551351550108) (lf 138551351550108)) (node (lf 942115) (lf 9150566958536455831630) (lf 942115) (lf 942115))) (node (node (lf 1140973575) (lf 3506487) (lf 8117477196528920117260) (lf 1140973575)) (node (lf 7315218469) (lf 981902379597906006) (lf 8117477227315245695044) (lf 7315218469)) (node (lf 1663051) (lf 92364077432872) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 945832893937762316) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980840616371454885892) (lf 3342691) (lf 8707854076080038838292) (lf 83418980840616371454885892)) (node (lf 837769598262853778) (lf 79169937899536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033618231379) (lf 9150512897748741242926) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 936842187357421610) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 95668450738200) (lf 765703199339659302) (lf 121506572230797)) (node (lf 66524279119897) (lf 864783491727163416) (lf 66524279119897) (lf 66524279119897)) (node (lf 5839167513) (lf 9150449853951027707962) (lf 5839167513) (lf 5839167513)) (node (lf 139105067180221) (lf 1098993770618060882) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 6789167508031340363788) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 138551552344116) (lf 1062970465587003440) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 864776894657495068) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1597603) (lf 9298140915524447191126) (lf 1597603) (lf 1597603))) (node (node (lf 26939175854089) (lf 3547567) (lf 9002749779680795328532) (lf 26939175854089)) (node (lf 11068532865973654683660) (lf 819734300642705424) (lf 9003074068540780544074) (lf 11068532865973654683660)) (node (lf 51132727140427) (lf 7896071247040891846696) (lf 51132727140427) (lf 51132727140427)) (node (lf 16913375460) (lf 891817739512496148) (lf 16913375460) (lf 16913375460))) (node (node (lf 5838921751) (lf 3252619) (lf 7674611236765148987428) (lf 5838921751)) (node (lf 33538930286613) (lf 7822257235954015617040) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056095482002) (lf 1135009369000722484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 129749620613168) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615890572) (lf 10939662360) (lf 891806189405732906) (lf 8117414157133615890572)) (node (lf 1531963) (lf 105557411659800) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 8043708263219759530048) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872510601273245884) (lf 9002677715489687502856) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597573) (lf 2023615) (lf 828737101985349640) (lf 1597573)) (node (lf 1564823) (lf 1135014318951071772) (lf 8707809052178392956970) (lf 1564823)) (node (lf 4362575931) (lf 981890277923356696) (lf 4362575931) (lf 4362575931)) (node (lf 12839492372788973043740) (lf 113257214492748) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 5033517067) (lf 3195173) (lf 7305712370893166362636) (lf 5033517067)) (node (lf 11342766245) (lf 981891934036115520) (lf 7453367412465659838520) (lf 11342766245)) (node (lf 11953940561512599404548) (lf 9298023790048298139676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 828737104602660872) (lf 6912794663) (lf 6912794663))) (node (node (lf 936836693155233932) (lf 3490127) (lf 1098959680723877908) (lf 936836693155233932)) (node (lf 7583703087) (lf 7895909104260166680592) (lf 7583703087) (lf 7583703087)) (node (lf 44535523139655) (lf 8043744278822639026216) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 891802892548751396) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107389979) (lf 3473791) (lf 8707664933691781955620) (lf 6107389979)) (node (lf 101717107957927) (lf 9150512881256066826256) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1135020364117164084) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 936852082962071612) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 6051198665889813790732) (lf 2483134469)) (node (lf 303139) (lf 864786796906020910) (lf 945857082320945200) (lf 303139)) (node (lf 8389107765) (lf 963886874261880856) (lf 8389107765) (lf 8389107765)) (node (lf 14832771233) (lf 138546787516492) (lf 14832771233) (lf 14832771233))) (node (node (lf 1946296333) (lf 3408175) (lf 9002857861673805905932) (lf 1946296333)) (node (lf 129205167022219) (lf 954876383787122766) (lf 8707755018878469062716) (lf 129205167022219)) (node (lf 8486466157489704943750) (lf 9298113862040845713436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876137) (lf 105012756086796) (lf 1876137) (lf 1876137))) (node (node (lf 14161240211) (lf 3391835) (lf 7453367392674450538516) (lf 14161240211)) (node (lf 62126769446929) (lf 9297915697060171284496) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 1135002771930906670) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867061) (lf 882796792805621798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237020685) (lf 954852740864573456) (lf 8707745998485074772004) (lf 51129237020685)) (node (lf 66524279136309) (lf 9298275985030361579536) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 864791191529979958) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 1062958370959122502) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1105927) (lf 3440907) (lf 7305649320498383061004) (lf 1105927)) (node (lf 30239321546759) (lf 107214597963828) (lf 936857579513495600) (lf 30239321546759)) (node (lf 516151) (lf 7600815248872875294748) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 9298276019115222040654) (lf 1990885) (lf 1990885))) (node (node (lf 5301723143) (lf 3359035) (lf 8707800028486463782924) (lf 5301723143)) (node (lf 4094042149) (lf 1135024766928781398) (lf 8117513256112264724548) (lf 4094042149)) (node (lf 99740291233317385855918146) (lf 1116985074618105896) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1941613) (lf 1098983321835044876) (lf 1941613) (lf 1941613))) (node (node (lf 85771907383428) (lf 3375473) (lf 747687701318516772) (lf 85771907383428)) (node (lf 8929061901273685835922) (lf 981863889644191760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 963865985285799982) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 105015708942384) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506840682645) (lf 107215269134360) (lf 846767993437683750) (lf 121506840682645)) (node (lf 66524279021593) (lf 963862685005709336) (lf 66524279021593) (lf 66524279021593)) (node (lf 189121772027928) (lf 8043735281518988918842) (lf 189121772027928) (lf 189121772027928)) (node (lf 141304224719037) (lf 1099008064269221996) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 22541666230281) (lf 3424537) (lf 7748398199865981878284) (lf 22541666230281)) (node (lf 26940786663461) (lf 963877534855512118) (lf 7305739413381651562546) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 85769423585308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 1117012562409291866) (lf 7315693637) (lf 7315693637))) (node (node (lf 26940249612297) (lf 3260741) (lf 765693303735009300) (lf 26940249612297)) (node (lf 91276186993368266130636814) (lf 927820693310210064) (lf 9003074072938827055186) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 9298023796645367906344) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 945860935041040404) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642887) (lf 3473785) (lf 9002776810074652622884) (lf 14429642887)) (node (lf 64325255864341) (lf 864770298393133072) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433491) (lf 963875879145439284) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 778273) (lf 878294296783290396) (lf 1062942977795948586) (lf 778273)) (node (lf 94905178124558541550665770) (lf 7516618776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820241050) (lf 7896161332227578953792) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1056863) (lf 6567779555349635563528) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204363) (lf 8658067577) (lf 990866690986606600) (lf 1204363)) (node (lf 2214830105) (lf 878304193193394216) (lf 846774590507466800) (lf 2214830105)) (node (lf 33539064504349) (lf 113254932774936) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832853149) (lf 981901273039798348) (lf 14832853149) (lf 14832853149))) (node (node (lf 11476770955) (lf 3162407) (lf 7231952416195958210572) (lf 11476770955)) (node (lf 101716168319113) (lf 1135012670153392192) (lf 8707746009480191049784) (lf 101716168319113)) (node (lf 14295801989) (lf 981870486714155036) (lf 14295801989) (lf 14295801989)) (node (lf 1892551) (lf 909801897895477256) (lf 1892551) (lf 1892551))) (node (node (lf 3422724115) (lf 3244369) (lf 7748434233061047418900) (lf 3422724115)) (node (lf 35737416622097) (lf 9297861653864642740240) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644899552838074382) (lf 981877085260431400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 936838888822538276) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698127515) (lf 107212047581200) (lf 7748461263454904713252) (lf 14698127515)) (node (lf 135802102669479) (lf 954842293356625936) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 981902372551442484) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255266907) (lf 936856481008582724) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 7305577262904345001996) (lf 4630814725)) (node (lf 1368227) (lf 927848737299611694) (lf 882808885621522480) (lf 1368227)) (node (lf 139101174472891) (lf 1135023662652096536) (lf 139101174472891) (lf 139101174472891)) (node (lf 17181671584) (lf 954876378217087054) (lf 17181671584) (lf 17181671584))) (node (node (lf 86321394720907) (lf 3162419) (lf 8117450174931155845132) (lf 86321394720907)) (node (lf 1053944578863022218) (lf 1117005970372755534) (lf 8707800054874742849596) (lf 1053944578863022218)) (node (lf 1712327) (lf 1116978477548830748) (lf 1712327) (lf 1712327)) (node (lf 7315742795) (lf 846753702135431180) (lf 7315742795) (lf 7315742795))) (node (node (lf 29139004465171) (lf 3178845) (lf 9002893894868871446548) (lf 29139004465171)) (node (lf 63225610018867) (lf 7084333429808762830864) (lf 63225610018867) (lf 63225610018867)) (node (lf 1513271052884099148) (lf 7822284274044454305838) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 68727329169461) (lf 1098983323579875366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127537679366701088780) (lf 89619862257680) (lf 7748542328248197529636) (lf 85837127537679366701088780)) (node (lf 31339772715033) (lf 85767007469592) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 1116992771199696950) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 990902975072010314) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 8117306059743079727116) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 13086851124) (lf 1062960569982206000) (lf 88859811120682653817520134)) (node (lf 1564855) (lf 756690506821730332) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 9298122900026426048596) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3506491) (lf 9003074034455920082956) (lf 11745239183)) (node (lf 7315365937) (lf 136352529055856) (lf 9003002007648207601732) (lf 7315365937)) (node (lf 99740291233317385788735498) (lf 7600878305864728363048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389533805) (lf 860278798225293332) (lf 8389533805) (lf 8389533805))) (node (node (lf 954848892909928580) (lf 3482023) (lf 7674593222366639472676) (lf 954848892909928580)) (node (lf 64325255864371) (lf 7084369458605781860368) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 864791188308672564) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004498644) (lf 108858027065392) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 121506572181645) (lf 113260637044760) (lf 1062940778772693030) (lf 121506572181645)) (node (lf 136902151184567) (lf 1134999473395925016) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626072629275) (lf 954868679756578880) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527037) (lf 630578717843881992) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9740061028098481635332) (lf 3391773) (lf 828739301008605196) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 864793393975787578) (lf 8707709977384637136946) (lf 26940786663433)) (node (lf 1597507) (lf 819740901605031964) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 134153237332063) (lf 6778560549) (lf 6778560549))) (node (node (lf 82209907429028706310520840) (lf 3211591) (lf 7748398204264028389396) (lf 82209907429028706310520840)) (node (lf 96218744414351) (lf 79172353589264) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710733) (lf 1116985074618302504) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 1098983322371915796) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759285257) (lf 3219847) (lf 882795691481890852) (lf 31337759285257)) (node (lf 64324987297813) (lf 9150449830861283524624) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1135012667535654964) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 1098976173398679602) (lf 16577781943) (lf 16577781943))) (node (node (lf 188431) (lf 878301993364799516) (lf 7305739408983605051434) (lf 188431)) (node (lf 103916399648923) (lf 100060658843672) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 8043744292016778559552) (lf 51133398294605) (lf 51133398294605)) (node (lf 974959) (lf 7674584199774221926408) (lf 974959) (lf 974959)))))) (node (node (node (node (node (lf 155655) (lf 2105591) (lf 7231871349203642138632) (lf 155655)) (node (lf 1319063) (lf 927831143905607708) (lf 7453331375972059414570) (lf 1319063)) (node (lf 7010609527555859234970) (lf 102259682131992) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 9298140903429819285568) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 92918464454789) (lf 3359007) (lf 936825693676109836) (lf 92918464454789)) (node (lf 31339370061833) (lf 105564055633984) (lf 7748542335944778924082) (lf 31339370061833)) (node (lf 1614019) (lf 9297996768450533867548) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 738665112055087112) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 3162443) (lf 846758097833033748) (lf 114908697059469)) (node (lf 1071961176664260774) (lf 702640710196887568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132727140365) (lf 9150512894450206359592) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323242032) (lf 90166329212964) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84626873552489231146975240) (lf 3473789) (lf 990882084149395492) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 981863889644388368) (lf 1499191) (lf 1499191)) (node (lf 6241820693) (lf 7516815412) (lf 6241820693) (lf 6241820693)) (node (lf 13872528070710259515448) (lf 990893079467360312) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 7158066364012550996100) (lf 8657969217) (lf 7674674271766769500168) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 107213658914856) (lf 1062947375842476080) (lf 4362346513)) (node (lf 4362575925) (lf 136347495530520) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 117655261069388) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624369291) (lf 3375405) (lf 8117396131735627300876) (lf 13624369291)) (node (lf 1400875) (lf 117658683621452) (lf 8707854095871248138296) (lf 1400875)) (node (lf 12027736546106338197510) (lf 7896134290838605381660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1098983321566609416) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3277139) (lf 7231970434992514236436) (lf 10134659219)) (node (lf 7583703081) (lf 756683907336044560) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 9298275998224501112872) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1062939679261450276) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698373275) (lf 878297594512916496) (lf 7674692301558441803812) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 9150548910053085855760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 1135026961187029044) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980598971) (lf 1062957271447494724) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 9002677717688710758412) (lf 10000375941)) (node (lf 55528894308389) (lf 981891932828155950) (lf 1062952873400696880) (lf 55528894308389)) (node (lf 1135012671898730652) (lf 1135026961187029016) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 9150548944137946316878) (lf 942181) (lf 942181))) (node (node (lf 85771571798154) (lf 3408183) (lf 9002902897670079692812) (lf 85771571798154)) (node (lf 7315267627) (lf 116561319690324) (lf 9002902928456405270596) (lf 7315267627)) (node (lf 1613961) (lf 9150368779262130241576) (lf 1613961) (lf 1613961)) (node (lf 15906726059) (lf 909804096918732812) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 8117513229723985657876) (lf 83418980732527781374738436)) (node (lf 102816619585683) (lf 9297942718657935556624) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448465) (lf 95665028431918) (lf 14027448465) (lf 14027448465)) (node (lf 112434676557187076642734132) (lf 882798991828877354) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86322065875085) (lf 1135014318145765392) (lf 9002956954059747770404) (lf 86322065875085)) (node (lf 66524816023605) (lf 1116978477548142616) (lf 66524816023605) (lf 66524816023605)) (node (lf 135254360244374) (lf 864793388137316410) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792886373586534460) (lf 1062963868517261392) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13355835527) (lf 3490067) (lf 8707610877302113878028) (lf 13355835527)) (node (lf 127005875298439) (lf 13087146036) (lf 1098992666072973360) (lf 127005875298439)) (node (lf 96718788228421268288241712) (lf 7600842270470639566876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925283) (lf 9298276022413756923988) (lf 1925283) (lf 1925283))) (node (node (lf 13892968591) (lf 3473729) (lf 7305649324896429572116) (lf 13892968591)) (node (lf 7315365901) (lf 756683904919994384) (lf 8707809069770579001418) (lf 7315365901)) (node (lf 1053962173196812426) (lf 864783492532666408) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717924) (lf 828743701672427540) (lf 15906717924) (lf 15906717924))) (node (node (lf 3691175955) (lf 3277173) (lf 7231889378995314442276) (lf 3691175955)) (node (lf 64324987412517) (lf 9297978747454954586128) (lf 64324987412517) (lf 64324987412517)) (node (lf 8043744303020015894674) (lf 954865381221548084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 120959097602096) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939732) (lf 117658683621400) (lf 828755793683021866) (lf 8117414157133615939732)) (node (lf 136351858475176) (lf 954858784151683096) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733439179) (lf 1135012667535753280) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 6567707497755597504520) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138821) (lf 2056431) (lf 6936741458422261956616) (lf 1138821)) (node (lf 1269903) (lf 981891931620196380) (lf 8707755008982864412714) (lf 1269903)) (node (lf 9224227823600260169882) (lf 927847081589604376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718491165) (lf 954876376337989708) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 756683911430455428) (lf 3490079) (lf 1098955282677366796) (lf 756683911430455428)) (node (lf 10920724719606218129416) (lf 927848738507571264) (lf 8117414170323392626744) (lf 10920724719606218129416)) (node (lf 1613893) (lf 8043645193033766928412) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 105012487651336) (lf 16443547813) (lf 16443547813))) (node (node (lf 720655664502898824) (lf 3359055) (lf 945837291111579668) (lf 720655664502898824)) (node (lf 3288719401) (lf 702640711807500304) (lf 3288719401) (lf 3288719401)) (node (lf 59928551661581) (lf 954855487496159272) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132188794928) (lf 882810541331480612) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 6107144219) (lf 3383707) (lf 6936777502612443775012) (lf 6107144219)) (node (lf 93696104730989123407855654) (lf 7822347307946563190800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 981897974504865844) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018101) (lf 882808887433527356) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2483101701) (lf 2105593) (lf 9002857859474782650376) (lf 2483101701)) (node (lf 12953329809) (lf 819750800632234030) (lf 891813885987192880) (lf 12953329809)) (node (lf 8389140541) (lf 981897974504865816) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 1117012562409111628) (lf 778327) (lf 778327))) (node (node (lf 1140957195) (lf 3506477) (lf 7453331359479384997900) (lf 1140957195)) (node (lf 102816082649227) (lf 136352529055820) (lf 8707746011679214305340) (lf 102816082649227)) (node (lf 15503843527) (lf 9298086840443081441308) (lf 15503843527) (lf 15503843527)) (node (lf 1892521) (lf 860277698176778252) (lf 1892521) (lf 1892521))) (node (node (lf 12013723795) (lf 3211609) (lf 8117414150532183326740) (lf 12013723795)) (node (lf 35737416572945) (lf 8043537100045640073232) (lf 35737416572945) (lf 35737416572945)) (node (lf 1071971074416623758) (lf 954858784151732270) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 860285396503117862) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 878307490117713936) (lf 9002857874867945439268) (lf 33537051025429)) (node (lf 35737953558581) (lf 9298140877041540218896) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 864791189114060854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 936857580520210502) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 6789140486433576091660) (lf 13221666949)) (node (lf 125355399856260) (lf 1116999921649516590) (lf 990899676335603760) (lf 125355399856260)) (node (lf 1564735) (lf 756690502795198492) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9298140911126400680014) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154255887) (lf 3522871) (lf 8707773006888699510796) (lf 3154255887)) (node (lf 4093992973) (lf 117658683834454) (lf 8707773037675025088580) (lf 4093992973)) (node (lf 50033081294923) (lf 927833887449972776) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 990868890211549196) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371656237060) (lf 3506535) (lf 9003001981259928535060) (lf 83418980840616371656237060)) (node (lf 1089973376620322978) (lf 927820693310439440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222141603906) (lf 9298086850338686091310) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 1062942977796333610) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719730843) (lf 13086654488) (lf 6936741474914936373286) (lf 121508719730843)) (node (lf 35737953443865) (lf 92364077334552) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120885273) (lf 9298023806540972556346) (lf 8120885273) (lf 8120885273)) (node (lf 139105067049149) (lf 1098993765584724050) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 6936741460621285212172) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 878307492667850806) (lf 1098999263142838320) (lf 8486322021408760414342)) (node (lf 106115557171361) (lf 85767007666204) (lf 106115557171361) (lf 106115557171361)) (node (lf 8929278100447367282850) (lf 1117010363386036310) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3178821) (lf 747678905225494548) (lf 26939175837705)) (node (lf 11068532865974057336844) (lf 837748699420622864) (lf 8707809073069113884752) (lf 11068532865974057336844)) (node (lf 59928820162635) (lf 8043645199630836695080) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 891794096455729172) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 3375481) (lf 7748398213060121411620) (lf 12282159251)) (node (lf 64325524332597) (lf 837748703044780048) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 105558217064500) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 134153237332016) (lf 16712130803) (lf 16712130803))) (node (node (lf 270363) (lf 13087146008) (lf 909820588183650346) (lf 270363)) (node (lf 33539064487979) (lf 5100699672) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 927847083871420480) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 6125057697579801018376) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138823) (lf 1958079) (lf 846751500763267080) (lf 1138823)) (node (lf 1564815) (lf 783718705078321192) (lf 9002956957358282653738) (lf 1564815)) (node (lf 35738222026781) (lf 105560632983576) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788570325020) (lf 1117005965339246668) (lf 12839492372788570325020) (lf 12839492372788570325020))) (node (node (lf 80396297311661228071944203) (lf 3260709) (lf 7748434228663000907788) (lf 80396297311661228071944203)) (node (lf 101716168335497) (lf 105564055928896) (lf 7674728341350577111096) (lf 101716168335497)) (node (lf 11953940565910645915652) (lf 927827290380402716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012120989734) (lf 882810539452432392) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 936836693155233928) (lf 3539279) (lf 6789203541226405904404) (lf 936836693155233928)) (node (lf 35737416622121) (lf 8043483056850111528976) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465414) (lf 963862686750916648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255332403) (lf 909832139095752740) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537361555) (lf 3506559) (lf 6936804524210208047140) (lf 10537361555)) (node (lf 101717107957911) (lf 9298086833846011674640) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330785989) (lf 116555749425204) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 1062952873400983612) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 666609713886167052) (lf 4630618117)) (node (lf 319523) (lf 878307492130979886) (lf 990893079265738800) (lf 319523)) (node (lf 68723570810909) (lf 981901273039798296) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248788641) (lf 1135043453861691468) (lf 17248788641) (lf 17248788641))) (node (node (lf 42333143965709) (lf 3440943) (lf 7453367388276404027404) (lf 42333143965709)) (node (lf 837765199679471754) (lf 963883580894396494) (lf 7748542341442337062972) (lf 837765199679471754)) (node (lf 14027382981) (lf 8043744272225569259548) (lf 14027382981) (lf 14027382981)) (node (lf 2039977) (lf 76972189679628) (lf 2039977) (lf 2039977))) (node (node (lf 14161436819) (lf 3473755) (lf 7748515297854340235284) (lf 14161436819)) (node (lf 1466419) (lf 783705503489703952) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 819750797209681966) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306044981) (lf 909818390569893926) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 51131384569877) (lf 954870333050617872) (lf 9002893903664964468772) (lf 51131384569877)) (node (lf 35737953558569) (lf 756690501989793816) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839151175) (lf 9150449851752004452406) (lf 5839151175) (lf 5839151175)) (node (lf 68727329366077) (lf 1098987168514957382) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3490059) (lf 7453223273088327909388) (lf 2617319431)) (node (lf 56628540153895) (lf 102265520603188) (lf 1062958370958917680) (lf 56628540153895)) (node (lf 516143) (lf 7822176177757792567324) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 8043744303011894837332) (lf 1876163) (lf 1876163))) (node (node (lf 5301985295) (lf 3391803) (lf 8707809035685718540300) (lf 5301985295)) (node (lf 3288637453) (lf 119859854573658) (lf 8707809066472044118084) (lf 3288637453)) (node (lf 99739700883462732043010058) (lf 1134999473396023336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194667) (lf 1098955282677751820) (lf 7584194667) (lf 7584194667))) (node (node (lf 954848892909928580) (lf 3408241) (lf 6789149506826970382372) (lf 954848892909928580)) (node (lf 33538930286643) (lf 79172353818640) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 1116988373153480750) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 105015977410608) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914654638221) (lf 5100560408) (lf 882796790993518630) (lf 103914654638221)) (node (lf 94298575369917379513745432) (lf 981877083783626776) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 189124053729304) (lf 954865383100809274) (lf 189124053729304) (lf 189124053729304)) (node (lf 141304224653501) (lf 1099008059235991647) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 79790579942186610048679940) (lf 3473689) (lf 8707628891700623392780) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 107214598438966) (lf 7453313365971596410930) (lf 31338833174565)) (node (lf 9445602264933595545760) (lf 1116978477548339228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 1135026961187209306) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398537) (lf 3293509) (lf 6567806583544469602324) (lf 44533509398537)) (node (lf 91277957943850287122169894) (lf 954842291477086224) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 927833887450169384) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 945837291984273428) (lf 16040943823) (lf 16040943823))) (node (node (lf 14429905047) (lf 3506553) (lf 801730896981262372) (lf 14429905047)) (node (lf 33538661720085) (lf 7822284257551779889168) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704933397) (lf 981890277923356724) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 221207) (lf 783715955829489692) (lf 1098971775351783466) (lf 221207)) (node (lf 94905178124558541550665754) (lf 136347495333912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820175514) (lf 954868681635692608) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007735) (lf 6789140484234552836104) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335435) (lf 8658067569) (lf 1062924286098276360) (lf 1335435)) (node (lf 2214830097) (lf 864783498371137576) (lf 882803388063301680) (lf 2214830097)) (node (lf 68723570860085) (lf 116553870311448) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733455517) (lf 116555749425228) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 13624254603) (lf 3309863) (lf 7305739392490930634764) (lf 13624254603)) (node (lf 12416524453) (lf 1135014321366990912) (lf 7674755362948341383224) (lf 12416524453)) (node (lf 1026937276495052932) (lf 85769423781916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892519) (lf 936823495659749384) (lf 1892519) (lf 1892519))) (node (node (lf 5570207763) (lf 3342673) (lf 8707664924895688933396) (lf 5570207763)) (node (lf 62126769446959) (lf 6420223621556246741008) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858300615) (lf 9150566937645734903848) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662547) (lf 945860936114782244) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627475) (lf 878287698908119056) (lf 8707691955289546227748) (lf 12550627475)) (node (lf 100617327796375) (lf 9150539902853831098384) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 117655261069364) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 945863686705791044) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 7453151215494289850380) (lf 9463472261)) (node (lf 1400995) (lf 954870335063883822) (lf 891816085010481200) (lf 1400995)) (node (lf 139100906021021) (lf 981902372551442456) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752254009504) (lf 9150539936938691559502) (lf 140752254009504) (lf 140752254009504))) (node (node (lf 86321394720901) (lf 3309875) (lf 8707745985290935238668) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 1135020366734786638) (lf 8707809062073997606972) (lf 8633913991695749628042)) (node (lf 14027382921) (lf 1134992876326748188) (lf 14027382921) (lf 14027382921)) (node (lf 7181262891) (lf 882810539720867852) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004497941) (lf 3244381) (lf 7748542319452104507412) (lf 29139004497941)) (node (lf 92487031319406406334308386) (lf 7822203192758487072784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1513254010252525584) (lf 7896071250339426730030) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 112434676557187077582389332) (lf 1098969576328912934) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85837127663781805736280084) (lf 107212048302096) (lf 8117477209723059650596) (lf 85837127663781805736280084)) (node (lf 66524279136297) (lf 927827290380009496) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 8043708257722201391158) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 1062960569982378058) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 8707601870102859120652) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 113262784528436) (lf 1098989367538040880) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 9150341751067296202780) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 981901274516242516) (lf 1892547) (lf 1892547))) (node (node (lf 13892722831) (lf 3350935) (lf 6272631656766815633428) (lf 13892722831)) (node (lf 7315267597) (lf 138549404860528) (lf 9003074065242245660740) (lf 7315267597)) (node (lf 129207314800843) (lf 819747498674798632) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 105013292957716) (lf 7584194637) (lf 7584194637))) (node (node (lf 116558702747780) (lf 3506545) (lf 8707610890496253411364) (lf 116558702747780)) (node (lf 33538661834789) (lf 819734302119346192) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361361107) (lf 954863182198259764) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513980628) (lf 111063492804656) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719730837) (lf 113262784528408) (lf 1098969576328527910) (lf 121508719730837)) (node (lf 136901614297257) (lf 95661001654296) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357961290) (lf 963875879145537600) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664395965) (lf 6789032397843495747592) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9740061028098951421958) (lf 3440925) (lf 846753699786522636) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 878307492936286266) (lf 7305793456577180106802) (lf 31338833174537)) (node (lf 565315) (lf 7084387479601361141788) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 630578720997998600) (lf 1941733) (lf 1941733))) (node (node (lf 82209907429036952849072140) (lf 3227975) (lf 8707628896098669903892) (lf 82209907429036952849072140)) (node (lf 131403384971431) (lf 1116971880478343184) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140421) (lf 1134999473396219944) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 1098959680724262932) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677893641) (lf 3375485) (lf 891802890870849572) (lf 1677893641)) (node (lf 93089501971846011145191444) (lf 9298023783451228373008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 113254932774964) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 882806688410271800) (lf 16577650871) (lf 16577650871))) (node (node (lf 778263) (lf 837759151358033948) (lf 7748461266753439596586) (lf 778263)) (node (lf 138001394393267) (lf 954863182198259736) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 963875880890449984) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 8707601867903835865096) (lf 974943) (lf 974943)))))))
set_option maxRecDepth 524288 in
private def p36444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25cc4b85427a84e50a45e683bb179550a61e983c119b1509e1ea83bf07a22feaa12c69f0d71508e0308041011d434627a850f21a14f5e34893d6a8430464477541fa27a15dc96c541d900e20343f14ce188fe00ec0a593d9092d15a63958568980b33846024dcd891a121c2d74c859b9a324c20a8c84a8371dec25885c6a833494c88a857f24d515a609b8568a82f28a44f880751381505632f801b04dd102e22d840a9b6f01840474ce19b6e0f3c1dc8ce09b6f33cc1de8db6a827014424f4c05980a2f6c1db8c18a82304b42b5540f802a006c047540d8032023aa05c06104dd502635386a310310d0611c8340a80f118c5be8e091a870c846a14dcd884210b46e6540585ba0b9c8265403891a04b42b454018f4e102a9ffc82d08ed4ff62468568909f251442753fb847a1a7c13553f9819e0bea206c45b08194fde22d87a7081907a60cd81e8a7eb1b4405482bca7e7207439a87c08617117c18553f188b208ac239424f84761a3c12753eda7da4fbc83782c721654fbe97c82c320ed4fb6834907f05a24232988c2db26214fae18393e98dfa1be4337449388fe124a9f3c18502fe40e223dc83308f543366d48da5278e36b285ed0cd27ce42f427a90daa7cf43349f384f3217d4f9e27c90cda19e433428590b6a63b44140bf9014a01b40340bf90f89ac74c749f393e91aba0f4c6b153e987720f046bd53e7a63a2fdc5f583bb17d94f9640f87c0a5b713ec27b92daa7c700dc9ef53db84764f6a9f0c75b0e3e16b29efc675093123de4a288f6a7bb1a3c3ac486f928a21ba9edc049049d4f6647c887191be21c29ebc05126654b4e35492d2a7ab05140df53d38cfe1a7c3d053d18a8e037c29653cf88b220cc1198476a79b25744ad870ca79720cc1198478a7931bcc22b8321019e0be29e3c81f0f321b6c30187c30e164f164c0898312ad4f0e06e8114a78311049dfc82d08f14ef637986dd0e154eee4108468a77308bc23c53b788fe140433a8494a76b1a1433f91b4a7671e844148818a73708c49cd53b190664ec299fc78d0f26206245ec17f0b1a052a1a1c7150b1a04743a2933f068504664bd88bc822704641048112849b08ec026824ca76308cc320411181be04428dbd1b70cf619dc96f51b7a36a19cc8db515b850609f48ad51d7a2fa09e48eb53af8cde1d2437153ad826e15b21c8c45507214eae42488f0a7531a1499953a7806212529d2c39525a54e8e342804926654e8604f84e2a73f06740cc84e29167263c459533982fe438413c90ee90fb260c43e47a3a672243a3d0c7a30f4219ba9cec22f2737037408b40cba306476c13c901a818f031c00780ca84db08f41365327813e1392969c23d264d4b2693284f524b1432622c883107ba11ea85cd0c925a642e496450c9a19213dc27a90d4a1934b9428790c8a7331b3427284e1003e1ea4337539788b211ea9cac6810f221ae29c9c1f901fd4e460c785e4a17313f427a90b8a67b039c99e538f813e139a2afc7a90abe17d29c6c67f27171b14373538988aa094c37982fb03fa0e4a9c3c0472682009a9c2c79f032a0fda9c1c6250c794e06395813706a107b606e822f021d07ae0f5820503d94dfe1b48595023a05329bec3cf077a36ba9bdc69500b612a29bcc07b26ef2254424c97d10914dd60238154a6e704ac9b75371846220cc2a48640a6df011c0ed8154a6db03a4062536b906e23ba9b4c7e10dd14d9e06081c703a208629b2c40104314d8e0eb810901814d861bc935f8f6e1d12483c90712f623ba9aec6790076165424c535b8efe05dc2e25359829a4d5e44b886d92a621b29aac203126a260c44453538f121e3c40c53518412081c185881307514d3e3d285f482bf1a14125415982be00440ac4fdb9fb60b6416b8fe09fb73f6c16f8ffea69b0274060534789164d1a9a5c69f05320e6c034826ea6934d040aa53478da202a427253458f5e10229a1c66f0e021c7440c53418252049c10c533f917a25ec4b1533d8dfe14b2987c45f06111fb637f85308fd71fac40287ec914309049874845908a228299dc89f120725144815339931e255247dc97b120d20de41b88faa66708ec1264927890e4cca484c83b121123f627c924e907f20fc493483b907623f299bc691265d4cd625c9254a6671a342d4849e860b117c18253318d0a1a0c829489d92f62272997c23b049d217e4ae885e8ddb05c40ba80268dd31bb432986e8a65b05cc0b7802688f3116423c532b8f4a4ca60ce85f4a64f01b41375325887608ac23c532391aa263c4bf446b88a211aa990c12b06a14c7e0418087004d1d8605a80f88eb71d8432a875aa63b4c7498f83cd076a2fea98fd31d1b6e0ecc60c531d878e0ebc1e28c04a6374c6483482e523e94c6616c82d7058241da98bd04d23120b4c8b05315a396462c16f9060a6270b9416c908ea6230b7c162920a9b93106c6e4530f82561c841a8530d840e08340f4530b833206742735309a6124a8c2879294a61313f427b929ca557143c9555307847a006c32f8270a16b082410781e8a127424c828836721694c1640588050336102a525ca4b153226bc1908a3694974c14525831d137d4c1618f8335134d4c0e032806904314c0618f833516894bfe025849ea5fb011c0ae51478ae6160c8a352fb88fe162c24952f985ce0b741689068a5ef0b4416e82e322c1) (ReplayFast.packedGroup 6 0x189ca42549f88d60bbc45688e6a93b010c999549b81a2146280ed18727224072a4cc18d0381525e92785032115525604f80c8a9271404840549191d62582a47d4371b32182c6c4548d846218f2a45c0bb0dbe0bbaa44c549290f08c43205485845a18f2a41c4cf249552060fc83f8a8ff1bc4386547d921e2162a3dc6ff261d0bee37a82faa83350c4a0c540582025014386547990be2202a3bc83f11e951d64a9894ca8e7116423d5471809a4ea2a30d23923ce0b4c83e545180ba017c10c48419082222aa20c8b1131550ce33f86b8a713190431e85430a6618749c454278406252aa0fc0ff0e1650164318960a7f3005c04753ef8cf251429f5c67f28494f8e25685c6a7bf1e644b353d381a204029dec0b91b114eee8be867923154ebe36e80b521194e9e9a680c127330384182539180864ea29c4cd931b1236a437890cca6ff04dc3958352a6cf01d45fb536388be51029b0c04726cd4d4634393ae861308f418452fb847a518296dc45f27d50d0e11c8342a3af0c6c9c4515ba862507a602c2db27dd26668ad91d6917b00b445e4997903e4ef24cac67b26c11d8610f876093270c8ca19499189fa4b6a4c7c50f27c5263617194049307115c9fc4981a84e30124bec23d27a525ee22893ba92e711fc9ef496d88fe4e9a4b3c62d272125761059350928f00fc9b1494589164e6249cc03b26fd11b6228846c85f3115c17c44dd89061372251c481094512a624084a8872711541c9425d846e097212dc23704b5096611b825884bf08dc12f42fb88ae0bea17ac45705e9136624184d8871f11541c7438d88aa0e321fac45307e90bde22b82f6849308d4124434584720d1219fc239067d11a6228846888cf1144233446588a2119224ac47f092923b601d92fa892311fc248449988fe12622a9c4850aa5129624084a4894f120425344ab890212aa2a7c4850a9d155e24285568aa312142a845e18c5a17822f2c62d0bc9146631885188bbf18b42ef486991da21a242ac8ed10a923ae47688ea919f23b446748bb91da22ea458c8ed1161218e47688628407251c1014125928e049204bc947012d220e4a38882922b251c48a48df928e24e2430c94710c121e64a388788017237c005489b91be226a428c8df10a121064a28840928725144a14929928a24a24adc95d12b5244e4ae89129173257445c48ad92ba22b242bc97310ad230e4b988c29087260c42149539306260249ac9831269235e4c188d69183260c46048a9930622a2448c98f112121964c788649267263c499490f931e243a46ac98f11a923164c788c492a3254c4b3494192a62502498c953126123464a988d0927f25b449f491d92da2472485c96d121524be4be892e923725f448d464f92f6193a41ac97b106924864bd892090072654401494f9332200a4a6c9911005252e4cb88029293264c4014891931a200a34bc9510d2d223e4a786968c9f2524327488d929a193a445c94b0c9d080e4478202910f223410148699122080a433c88b040521964438202824b219c092485790ca049242ac8690249025e42b809690a7215404b484390a6025a005c84300152106420800a907b20f400548399072002a41ac835001551be02785a5093d0fce22983f287ef114c1fb43f988a60fe22f1c62d0bc51476318851c8a2f18c428b451b8c62146a26bc48309ad136e24184da89ab120c26a4555890a15528a3c58b228d51162439444a857116ca1553ff88b24ffa23dc23308f5502e11e940aa5ff121c97f5413890e504aa00c45b280150462469410a76b1a0c9da53a58d524e92a1fc22f27854e7e245939ea743122c9d053ad8e564eb29c7c48b271d4d7623f935ca70708b49c1538588a64e120afc23b02bd4c9e2459326a6f712049bd534588b64d12995c62126550c1e22f8306861b117c186424b8476092a15bc23f056d0aee11f82ba857308fc15c449f890e127a274c48b09d1138e24584e289c3122c270532184824c821d2c45d07490ea622e83a8875711741d54565891a1592207c45b081d102622d8408880f116c203426f847a09ba135c23d04d509c611e8270857b08fc15e434d84820d321a8c24106a115b6246856c8acf12342b34269847a09a21d1c45d07450e9e22e83a6a64b116c992435584820d521a7c241069d0d4e1208352857f08fc15f44b5891212d2272c48b09c9139e24584e68ad712342b5447588b211d223bc45908ed11ce22c8472a617122c9855415891250fa9fac23f27e919b63369414a8db1a3c12653c184564f029c0c24127014d2e11e934aa8d7013c49354698d021d62a33d18b0b2a45f2a32c11728c70194136487592e621d2184c26904de1a8c18454618d3e09baa2fc12d02b9517618280e301ba023a444c8890405516e01d8496a8b30534a2bd3d9092d515634086b928a719743ac48a592e62292464c97311915136a268742a8a31d0ca27c497289b23dc4b4544b823a3382451c8b3114551261158478a88f21bc4b454458d12127aa21c1a5269d510640c8303043150fe03686a9096950f607180e1004d125e23f8496a877005432b9332a873197c00d826ca86f188c31e5435a22249140d9908aa8670c941938b7aa86315d42c68589226d15a62468568a85f08ec34f93a9001a09baa16c221082e06340df488591da2212a15c7a7081150a69c981bc92e3)) (q (ReplayFast.packedGroup 6 0x208421885fb1a6629a429985350db6364ca56823101be1e6c3cc8d6b1b4a116c0d38619043236640b08117044201c40468cd517ee0f3c0a08186a9ab36243079244a77b021c9e54d339a662d627b0c87d038134ce6d48a6ba9ae29a6534954514d24ef4a7c822929aa021c23984791b522024193831519aa34cc06e9521273929a69de94f9045253540438a6b14d23d8492094ed1af610bc20a8dad1ad6066c3d3840b27ee551c05e80bf2a5e0aec06e8117043251440978026aa8f1e9c0cd840b0452044c0f481e30c520104a9dc12b02b553b604394d5277a4efc6d694ed1b5153e69de80872a7653e49df95459af60cac6d45543811a4e6a964d2c924995506118953f90561902a9ec68f049553e6a9d8c77277a535404393bf29f24902a9dcc7729aa021c6d68d8908721b8437492bcaa7305040de553788d654d60e09533910623a2a93c0d101fd4ef6a6a95271af62d641948087248210b463b84151ad6066c2178dad27ee4ef4a978da91b121b7ca859264aa63539424b552f8ca61b1c9ed952da4ca0b8c8c153bda9aa0ca49de9086aa571b6ca7f54b5905652d2a94c2090c81549e5ac94d52a4e4f046d68da9065a53b636e94ecaa4f36a463b8b5929aa02d419680c7210d528641594a0a9ab1524a6a5525811a043aa7ac18d29e906660cb8199004d548e0cf8218aa430a5c18554f5884a53d29dfc22f277d547e42f8886aa3b24d4488551783364fdaa84c19702a2079a45dc6f3019e245c4878863117625549e4950901fd5356a6a8b59065a36a2a6ac087279635eca6a822d1b52546c6c486df2a3a545c6d6551d8f6610bc3749246aa3736a404393cb1af6189c6c48dad0dd21b7c2179246aa33422c84084f32109545e415863caa2b13dc92855138eee2062a88c4cf2a1f1bd428c47258e4a2062a86c6c72a1719fc373550985a61c2aa83c04d265d5416404830aaa07540c28684fb2495540e92784f724b554063d2861b0fd153fe06786f3283d53565ac8c7729aa36a2a7ec20f27ed53ee218882108d55356a6a8087279653e62168d7aa9ab021c9e594d51af553de0c694f58f360fe2a79c6c7057141ce16b9072a9e32084a56c46b219b1f0c6d0c95311c5177e11383290172532a043c5df1b523624a5e8da91b42021c1958d7a810f3684a568b59010e36a418a8d33219a53be419822d0c7e0784a1f50cda95a15245ac4da1810e08b46d0882b0c4e18f26d0cda9219a35ec4138d89082236b436d94ef1b421c2aa77cda91b1236b436d94ad16b21bc46c9854729db1ba493250cda95a2d646c48087045a36a42088441106636b437486db24ca151c6c986f1219a53ae30e863ca95b36a41968d891b52021c20894ad088235ec11386df2952239c4ad8708a95b3624043822d1b5210446d6881f0db653ac6bd8227295953ae6d48d891b5a1b6c043822d10661ba405c908d03c218f2a71c4cd0a31532605a94e2810f021ca6e94c8a713209c9c454e9860a0c2c37c82bca99336a4a648b5929af14ec6c454c99b52021c4158b590822362436f94c90fc2535c41582330c79535ea6b8d7aa9cf07e4a6554e5913623e2a71c32d019e0aa407f93c911662162a70c61b0c79537e3cf84cf0bc953764159488a9b7035c28d54d98a6618e2a6bcc770c72535619a88270442362405b94cb01a2150c6c954d3831e530aa68c7b10bf1062e0c581bea9371bc4a4d54cfa0b241cc1609086a99b011c06154cb88d6529407f54c181b6045a043c08710661132043cd891b5a36a436d94c118ee177c22686e9089602ec11993972992152493290d5062a34cc9cd80dd010e0a5c06482af060953266c48c7701762d64063832d21194e269c494c7a9221c2aa55c6db103e183c0c78799099e1f0ca5585e4a98b24cc43d54c390fa22224c5c885131553062ef8d89297a36a2a5fc08d022552f6299853b0a6a2d646c9808d0462037c08b5479838251e407f54bb895e19baa5cc06104d9473616691cca7274e4c0e054b78d3e09b2a5ac22d0c4e18faa59c22d0c8152c6345824aa95f06742fb54a78de214629b3c7990bc9177e6c49367103636a466a8411105620cc6d68d7b0db60cc4a53822d0bbe2d64113853b295b11ac47188e712a6256c38587f90de21f0c6c985fb0a8618ea2efccd51b524d9c40d88091b1220ac41994a7082252b42ef4da192c223aca54822517ed177e1168da919aa35ec19885490c7615246d48dad0db6187486686f11b26037c296852f099a12b42ef8da0a95b33546d49367103620246c4882b1066529c1168dad0db6104429985351b26037c296852f099a12b46d0863b0bbf17ec30e86251b4a36643cc854d0f86177ca55c8df1311529e6bd83311b5a1b6c2088c770c1e4e2447188e712a6256c3e187f90e0d52063ee85b2932f1e6c4cb86f30552255445988d529020be2a4cc4ad0a55523e0a081be8e1f204c2e347098e1e1fcc3845389844252a29b3cd891b523354a53938926ce528463b5367882252245ac821f016e14ec9b3885b10be21f447394a91af610f41198d6b291e5262a54c82708d54d9e9b38102a71336a4a538411295208b49c454a99b5236246d686db103e529c66a841118ee183c5fb821d29122d6405b853b00ea040c42d886112a6257c3e187f90e15529e66a833329122d62a52c86111d1528e06e930ea943) (q (ReplayFast.packedGroup 6 0x91cae2c45d08b21adc1f255bd8e3e56ee340875cab73077497e55b798da31ac20c8c78ab6b027415b535780b212a279ec03902964d5c1244f338e32048c2a94f319e62091c797c45d08b21adc6b14f2d80821684780c12d02b5258e2c5814a848f091c79795b512c53b763a18e8992a2225a123c2471e02117422c95bb12c71174ade84591aba332422f8e88848f56f422e845f08b23cb4ae58f2f27ae3ccc12395bd08ba116479e94711dba571401d85952b72357438a8341117e0464437896302961d0c1e995b6ab97116c22e834f069a19540089332ab7356d41b48f2e848f091c79e867b0cf2572a123d5b91e0219f41238f3328d63b72adcd5bd08ba117c22c8f2dab7235746648e899e5a34a2123d5cd1d1256f422e817f1796091c5f555cd8ce25274780867d098e3ccaae5cf0127ae3ccaadec45d08b20f8cade55c98e2a1d0aae3c7dd0889571622d845d023604741a68f2eab871c7ca0855bdab7a116479895c1ab820edc1de8becab832f241dc8ccaab7f117422c83e2ab7b56d479795bd1e0256e479e836928e23b72aded5b51e5e117422c95bb86b256daadcd5b51e5e117422c946d1dba0d6cadbc3e31e613cb618b8f2cab6b116c22e834f069a548432a872100223b749998f3d06fa3c02ad9c45d08be018413455b188a61e6c44855af918a2382ad6c827044e0cd4a6555ab847e08f418347258e521c92ad4c76706720ed41c755a78f361f0aad2c0b7043e0702ad1c74d0eaa4fa2ad0c8070b8d567e4048640ab3b1b1c371559b841a17e2a87c0d72a1d566603e93770491565e02b803100fa56569d58492ab27069c3d885f4ab2320a43a88794ab1f20bc3ca558d81b2036c013558b8c4a56264179484a94b52942365587831a1e6c1fb55858efa0eaaac1c22f2aeb0f84aba5581861653a44049324a9ef10e415494f6aaff232446c557da35a40b41419246aaf7235c4a655798e0a256c40155778cfa125aabac831272d4e1e04e823f270d448e04e80c8a05340a40bf9122aae70f040b195718ece0e4aab7d56f20fa0b64827556f85ca0b7c8bc556da1520b5c8cf556b81764232ab4c6dd0f8d559e0bb85c8a59b42f44c892cd0a1e4baa09ac13502620862ab1d5630dbe312aab2c2df2391558e37086dd18495586006801701915576112955caabf08b4312863aaabb10ac41083c508d1556e22d819b0431556630e863eaaaf066c20655558dfe039c297555385963c12aa8d17b20fe0b2c8f4554f813a545aa8fc08d022d545e36382baa9d710fca8b54d78e421d729eac2272792209c45988e108d94e4e19280b5209940760c7860127a9381610f881f016e54aa6c4c21f10c2220c9c947f1aa3e03fa23dc03f018103b62ac85c481d70634229821f01da06ec07580ef10ce21d40c340ed90fe21ec43a886501da061a0cbcd890f66021c3f881971bca1b6c80e847b0bf618243018df91c0a06742af94d70f6217dc37480b9248e42340ed809f22260314024918906fa51a493854d79b121fc40cb901d1bca1b6c3d986e9088a491a6bdc05704b911ee6f286db0f6635ec374847a9af71ecc04392450c4a1d6c6bd8df8a03b0cb43f84dd38dfe535a0cbd01d032e0cb46e985fb275f20cc31e528b8d9e0af26e9c6db0f661ba4923847ba4da0784aa4419788b21ecc0438dd3251617ec23d86e9065a1b749d78dbd0672489c1a68011003a065c09580c503c94ebe04383db19fa309c122807523124e4480f528b8f66021c374832d0dba49b4312875b1c421cf493847f19b1238243f8901d88764f2a3f8ce330fe218247318a6990664e0a3f8c0871bb24f2c22c847b0f661ba471986e1017240746e18339075a20cc3cd8c4902c64ebc3e187c50fe21cf41c88e63118e189446b928b270a29a473a53af92fe23549c294eb1ce940761ed8d2318920c9480e81e121193b460fb83f89b1336245be8e09065a2df46498e091bca02dc36d87b32a8d36263d980871da2207c9d78b1b17161b6c30780c70dd202ec86d8aff027e08740e29045110605644c486191b121f0aaa6c13f043a06fa9d7ced10f66031c374832d275d552e3cc87c2a75f4ebc65086db2a9302e48465547818e1ba484655459b3206fa768c4590f66021c5d88cbd1c66087c05b860f08f60eb406386e90dc23b4c768908d064a348c1ed8c491b8604fc0b181c5208a21fc43d815910ea061c076886521b618640c78e74aa5f0ce490d476d86724e120b6c16d0ed95486095834caa3705dc2e3476d8c5e114c3b68339072253e6467894ea9db50f418545f3891a122c2f954d781ce0c2a80ec0871a4601d412283252039535699e93f5031552f600c8154a8fb207c10f86dd016a507aa3dc869122d4ef60d082189b5b51f40804da9900a20242fb820f0a5929ae1ed9397100e20245354da5931607026ccc88311b936263cc8bac9af71cf49244cd5808e4d325acc98b0f8129ae130830b04260ea2534c34f069a04cc2af418b81ce51ea09ec13d0315021e6d4808714d24ef46bd833119aa52f46c440879b5236640438a690a6629ac5ac82290c753666a8d80869b27012ca224d33808251440134c7780822fdea28808e810f29a4299808718ee4ef46bd8d3317ee08c431f882b1b5a10c4a6a4d6b841e045a5fbcbf729ba34ca5fbcda91b1231dc9de8d7b044236b4a7d88e510ea) (ReplayFast.packedGroup 6 0x18a622d866308be0afc7818f291e3e3c3c76c857f00ee3c341bd862918c70bcc782462988b6117c22c8d2f1a5634b42d88419082e34d43148c6296d7116c22e9609069e19545b593db1da92dae22d845d069a0d3c32a866308be007415f871102362dac73d80771d763aac9ed8ebf1d663ad4179859500760dd422e845f08b234a4aec8d2c9d574f6c7554ebb88b611741a786552b964f6c14f8eba9d4f227412d4e7b86aa39ec33c86731e1e3afcae98fa49cf70d5422d845d1cf619d4aea8f291daa574c7ea4355866e0d5433e867b1ee90d561aa8f731d4e3ba45b583551ee63aacaf18ecb007a3b9403b82751d693dce22d845d069a3d0e008801d01893bf600b80c49deb0044740c01d01850d56774803d16d6578c03b8e81075a09dc7b98ef52c123bf41aa857d0e26092444b89511e853dce7408ee90b1601dc01e827706e254c27a1c7430f0658ca776c7e10dd53a06774803d16d6578c7768e811d963aac7728ea7ac123b52740c03d1d023d0c753859506fa54c2753d60901d2578c03b8fcd1d4e15fc7b94f43821657da772c37d1e860922740d5e3042a205477a8ee52c123bf42be8f831d020a8c2e285af1a161304b054f83abc63bd4b048efd0afa03a403b8f7380ae58f2776c07704ea09cc22e845907c63d52774cb6b2bc60cdc03b8f9f1dd200e47768e7b1e86092413a8f589e871c4c2c0811f1126226444b892110de25442a9814b0b9e1d0a776c37d1ee93ae62c0871326bd3a4e2e785529cf70cdc7ba4b6b88b61174a904b698db6507a4b1c45b08be1b1cb0a49098302052a227c313065235021f8c90909b10e2e38f93fc86ab0dcc1be8ee4848f584c1244077848e117422f8f8327f60a5414d8f4300ee0d544b1838b007a00c4742438b88ba117c34f8271003200349fd829b052a3a4c7828f2911423c245b58f0d08c60e2c22e845f27f60a5414d869f04e2003400c8b6b1e1a2284784845b08b20fc46e383ef2bea3c0a1f8c45d08be4fec34082950d3e09c400c800d07e2113c2d38156889f117422f9307047a20441088f230a1613cc7928f172be61b142fa871f0cdd0fc60ee8f230a1613cc792938d1e2d0e2e78284631d0a39ec22d8217089e082c22e845f08b2043cb208eaf16ba2cf45b48b7507161adc1f8850f0a06501c5bd88230de655e25b5c45d11423c24742845b042e082c0aa81db03be043cb208eaf1e4614345a68b6b06722d7a749c45d08be1a7c1388019001a3a4c1b583592c2e3dcc7a9815503b60b5c75c4e938cfa117422f93fb04e63a4c1244ee383b60322749c89911ee117422f869f04e20064006961b02b5258e22e845f27f60a544b1435580ee3d0c22e845f27f60a541aa89639e1e3d6416095f51e890d5622e845f27f60a6c34f82710032015413995fb12c619f401e83551d023bb474982491132213c74bc1852c493a4e1ac96171dc50d5601e867d06e2092444c886f109e162c0c0814b023a047c1aa807d1d250d5622d845d2bc60d543908fcc92c7117422f93fb053609cc14a95fb1e263a1476c803102fa5894426886d1d2e258c1ad96171e113a5e08e811f1e12578c78f40779e86117422f869f04e2005c02a800d27f609cc14d82952bf64db403b86791d2e3c4c7428ed9006205f42ca96252756125a74bce97030a06047404e978cf200f41b98249113223dc427807d1d02165424b40779e1e3a5c7ac8ee90cf60dcc017817d04922264427807701d203bc0628ebea6db3d0c22e845f0d3e09c49fd827305360a54b1a8f0f0cf63a5c017837304922264427801700aa0034b1c818526da01dab1cc67b1d2e00bc1b982491132213c7ac80551d7e03bc0c28076ac6b117422f869f04e2006400b8055001a4fec139829b052a58d433c96390062125cb1e88f901d2226c062964106e60922b20cf0501de3abab1cc6792c723a12b1fc1dd019158f60188497275601eab1dc6792c730dccb1bc03d2a6158d62b7815a9e87117422f93fb05320a547858f55058257d47a1563388ba11646b155f588b6117422f82b92bea0adab18c8c910cd58be32d86e2ac5b077c0ab562b8d0e1d5c33186e29a7b0cd41908d3cac531b1499356278d0e1f6c3ab55c1ab823322a25c5952895589602c807cac4700e40be82852b315886371961f8cc61d62b0ec71f025a16849fe55c7ab8e3c32b0dc56f092d5866006801902b554c6a988248ac2f116c22e845f1f530d3c1a6865d003209c27bac45b08ba3ea4aea8f74ac2b027415f5613913223dc24a5611865a507ab07c00d093d583661395f9abf236f2b05cef50b6e3bb2afcc3b9078237927c1c2472bf2130c7c1560988b61174aea56078aa6581641f8900ac0719ec1b382489f07117422f93fb08ba116414c86b71ac63e0a9bbd37700f9580631880d7040557fe0bf807cabfb211c03e55fb88ba117c354806d04e157e629995f79016082c32055f58cb6005c13855f38d8a4e3aaf8d533037d57be0c2807cabdb1a0ca3755eb8a3e4d1aaf4c5e7271d579634695e4abcf1c7c3ab55e58b464bfaaf1c45b08ba04dc3958354abc31b1437155df8f661b8aaeec45b08be56d2aedc45b08be53caaecc3bb0772511e0a594470e85575e0ed8442abab1c841a755d38d164f6a6b6c4171ad95746026824eab9f169c0ee8158ab9b00740ad4f3188ba11641f242479e62)))) (q (q (ReplayFast.packedGroup 6 0xbfc38050afa15e13d485556bf81ba08a408b56bdad7646c427e9052ad77143c27a9056ad7313dc85956b7813a0312b5ac205041e043a976d2df25da13dc86e53998e024e6427256b3807e0312b58c22903c55abe67d86e11a495ab6b568435085e10e463a94491af15ab66d58433084e32fca248e0aad575aac16e82db20bd5aae82882df23595a9632986512d495aa6195832d2d5211e41178b3508722c0ab54ccf508723142b53c229021d5a9617f826d002e0aeab51c2ff057153fe19094fe91770cb445d54cb844e532a75cc37b1d71095e1b38256ac470dc4b115569903e55a2702c53b1c09265e211899686870da41a156a18b125a5ab2cc0392cb1508601b9420ac03115cb0053d5866a4f52a88c0d72a21537e0ca94dea9df53bc9e5569f8cfa5a7aac3c4252b0d55661169558a9f70884a7d5437905650da4c7c47f131d570e2d095c2ad3f00f424a520985aa0b049044a1f86220c3c50f569d848208fcb4dc445089a066c20756998b16125ab4bc679092d5a562f384e6ad2753a415b5691809a58b2a8dc77f2a351a6e34c869b10315a3e3b38390ad1b1a14152568b813a026498741d9803a004408681d901855a26116863a80cf019c10c451d81ae1bd428e56878452036c10c5359823a4d62b42c2a127215a0e03b827904ea3a3ab40c72506a527a606f821893cf279c4f4866eacff0884113822515c959f649f8924acf759ecb3e8d73027e3042b3ec14502822fb2b3dcbbb18da050c645567986720e0ab3bc6d10152188427356758dee19bab39c6dd103e1c2a28dc0d10a721bc428d53af84664ebab38c7210ead59be05385ed09cd59b604e82bcacd708ac23b56698b6e3912b33c9210aa559962db8f32acc7076c66a5661823a0d94670565f8e3e15b2b2ec7211cf5596e3908758a6b300e49ac8248acb30dc412456578002125a99bc051266d595634692feaca7076ca664909823e15dc48456518b021d0a744ce890491593e01c814aac9b0a5ca05564b84b622744235649813a0aeab23c1db25f9591642889049dcb15e42798ee4ab33015cacc56438aea396ab20c351081d58e613993d6ac6b1ce47325633803a0572b17c01d02a9586e0958154a8271a44a0956158a2a129ab09c041281a056ab05c6c7057957ee39085a7089157de3ef875ea8f751ec28c5445809e5112aecc5db0aa9575639095cb82560d4aae3c68f2af53ace3908eb2aaf7010c99744a780b61a54253483d907a242c26c55798ca258baab3c68928dd54de6ea88f8aa6302a436884e8aa331c841a955038066047c242857f2822263a9b6c33526d9539e6d087bea95b1a3c9ed549d87f61112a2cc3fb088550862868498a8234f640a354078baa4f3649788f0a75b0774063536d904e1bc411385391feb3fd4236535f8f3e55ec3b65307904e119a7fad3cd11cd3f9e6d087c09fab12349d64fcd8d1652727cfc37d04913e0e34595069eeb1b142704f738c1e14ec05b821f103e10c419a94e72a6d3ca63d881a708193c8e32184969e3f20843cc94ac9e37540ca8c4e9390de24a4749814a9e2f016c12d4f138d3e3aba786c2cb20213c2e785836706d23f8a785cfe706fa3fd2784c3fb27e93c0e1fd839506993ba63d285f09dcb176c70e4ed98d8e1b9a76ac6c509c93b2e36884e69d7706742fc4eb387f60d4a26cc0930d7a1362757c39504dd3aae3d387e489b313f426c4e7b872a0d426eac8710295357e28784949ab71dfcab34d51803a032269ad477093134be2f394109a5700f4abb42578cf61c5412483410232224a12ac23704aa095c4204c63a9f621944704b6b844254da2aac1230e321552224c7db0d0e1d7a1f7d5dd1e890d8e475897886af0d54787835708923c2c78483ef1e1a0d8c794845d08b21e441f243ef88b6112478683551e123abcaee8f0307de01dc22f8c631a55258e412846c88930d547848f0f1d5e116c22c84492bae3b62224ceaf12c604745b589691a5e3ca438a8369089134be22d84592bba111478187dd1e4a0b1c7824b6b8076116c22c886f11ee2dac79484450fbe1f747918f2517c3142c4b94b6b88b6116449c81ab0885112633c803b08b611643a287b3089206aca2c46298a3e027c2f384e286af3abc3148f0912c63c341ab80770712117422c8d5d08c63c124b1c45b08b2160c79181e10885205632986630ead18a6784807707123abc31486750cf23c94794881506b634bc76c481592c63c0c22d8459102a0fbcae3481588b611746ad46299e1201dc1c48eaf08ba18a476c8d2f1abe3c243148eaf1db234bc5b583ad1016117440a845917c21e546b14be180ee0e242d08f1f0e32048c0c2834117c23a1445f8f1b1252154c2db84bf1e2534be22d845906ae575c7864d29a75601f25f0c5a10b4e3c7c791871909fe0d04a10849096d701dc1c4845d17d518a67848eaf0c5201dc1c48f050302117422f845917f62f8418e8aec8c533c2403b8389075a094422e862902163c1474282a504f605f45e548118c920d02314cf051e363c2403b838908ba18a479285010e0636ea314cf0906b601dc1c4845d08be258c78182f31a510d561aa8b6b1d5e578c22d845d08be11641a69521069e00743318721057e3c0c31484451e3e3c3c76c857f1022116c405845f08b2110c0f0932b1e4616c43f195f31e2e176c6ea82a91aa1) (ReplayFast.packedGroup 6 0x1d4c9f9c54920cd408e0c78da52a953fb60bf91309e17090c7858fed06ca408a591c809045e11e4b67803f01925b9c04e8b2328b94266b8785f6a0cf08c4acf41c3838607bc0e249818e6a207c43f888312e226249f987f70f0d1d4e4c08753213209d416c931905ae5a9483352198bf64eba88fc4bd2a354266340911f16420b6498c82d724320fec86e83672131486632a865305b24c6416b82bd21ba00741b3835321312c865908cd2a23f0b5416c82d721651d4e3a989809647203c40488132cde4d8a3a9c75316460914b9f4b23864e1d4eb9d89931d02447c5918cd305b20b04063872f0822194c220843b1a4a59b467190ff0f361d4c1b283f51a46235440e897f0f7d2c8e88f872f2e76264c740865316420b64160832d018e1044220843b166a59b4591881f21fe1e6c1b287bf26460fd288fd73b1d02194cba08cd305b20b0488f837d06ca4864b7c928ca23f454487f83672cda0fec88f5741818e2c84b9d89930ca610ec0ed966d05b20b0487f837d24315cfe1928b5696430cb4590573b93262024a2480c6ae4f0c9c1968b02ae0f000424a4b5dae820cb4b9d49e996ba27a4b834b5d86560cb4b518b5d076a2d2a4c0c6b513015b5e195832d16ed5b4eb9696a386560cb45be5331858e458a98fc19f263d46fe0f0844ca09300fcb93803f2d6e0c124c0c981266220248df96d32d9e4e44b7596d72d4a412413d86810d624c543c28db4a37f260499891bf10125a8cb69c8092912264ab51c03f272e5b3c9fc894693034cc48df86530ca2202440996d313024e5c103973f2d1a1a14b7582ff2d460aec1fd8017074e09c2ba1cd5706262ec2ba0d7412e862bac1da8aecae870f041e68b48ae832d9404383b315fd5cfe4c088092d9e1a147ed96d7050e5cfc0c28bd8ae7f0a1c196818515cd36d6599832d1a45260635a898093d327a419483af16c527a670483b51b6926064c98cc513d21a14b7596a512ba5b5c3588980adaf55bc8cf56d3a6622024b6993972d9e5b5ab9ecb0515d204fc59b573bae76021c6b083c117e95ceeb9d83cd076a300ab9dcdc307663122b9cc32d064e2caab69c6b52da5113e227832b065a0c5459e56d3ada6264ab9bc3d5182d5c76034826eae2f2f6467883b919bd3fbe143827b1fdd5baeb8b971ca66346fcb75846f266220242648640add74cc415196eaae6b378c1888d46ae6718649d757319ab20c4c5d94197832e2ec2b7ac09b2de95cbe04f80c4ae5b2ec41948e08a0a7414c8da572ba36a417c27b91c0a0a70b7c8295049a2be0b7c824570d97b2348c2e78d16ad975c341968315064e2c7a4c9d6cb13260cac1968b24ae532e241928cfaae4f03840625725a3860b7c82c5723853a4e42998d6d326615c8670f86dd1c4546ce36e8de6998b33141958315064e3302458c8b112c135068d991c1236a13cc8e44cc59a8233c41888cc4addb01b413656bba7560202b37c0692dd94ed636e86df19fd4cc635a91bf0d0a4cc434193b50ca65b2cb868b3108de4ebc5c496c91fb609f4b3796bb1332457c2879048ad77203c404881326964d8ab37d66f039e5af458c80bb20bd4cc635a8325276a5b2cb8686ff275e33ecb6480b92662417cb5d82c7268e412a3a9c75317b2050c68753b58ce20cac19683272e421a0435886b5097a2ccc5928b21275e2c9cb6486df1fb64c549da91b90e725b92b90c327065a0cac35a93b116495c7e02b96c6ae3b45cc162905eadb70384b6d571b9a1e0c945ce5719858e3fc2b8bc2df058e412ab8acf0b200156be41282252b5d5c4e8e182c722d95b4640788092da158d639a9634ae230b7c82356e1841e5b841824197832e39e2b87c1a7033a112ab86d70d16620c3c5a1570d86260c94662570b95fa0c4c5f4570996ae0c4c69857079af20ca45ab4b7b918621fa227c44f16f60c445a14d4186460c3c6a056cbad96264c5985705975e1b7c05d9703899e433ab80d4ab17592d56a558b54adff1b7c05d9044ac971a54b25807aadfb0ce4b4756fb8ece058ca13405f80c2017c1d556d38a925b4ab7cc3fb2cd95bde06381e1275d5bd60e580c0ade713d44b64e81808e3a02b78c00d2dcd5bbe44f890326f55bb61cd826eadd71ac41f556e989fa1462b73c09b03960322b72c0592c7956beab995af08d15b4e11886530ca24e6cb6956e38a924e6ab70c401014a53a2b6fc40105795b760ef8158adb7027418256d9887a0d4a9ccc521268e4e62b6bc22b018d27a64f496d58426043ab69c11701be1c02b68c6230fc55b3e1179396ad9b151408b4e8183b63a040aa56c983c2031ab54c603099e4baa8dfd6a90d025b224f4c6530ca2205cb5a810f13d2037438051b3a37e46cc27c91b0a37f13d428591bea9f31d9ca7c56c98d0a203c40487e52d561ad4b6456c780625b1ab64c8092d9211e4a24822f018d5b2640496c92d9a34941918e0aad9b2024b6486e11bc60c8cb5756cb86520c9467856c986560cb436e8327166a4ee467a56c780f65b169d5896cad531a0435a96a8ad5b037418256a9901e20243f296c50cae194c16186852d56472c8b9809d2cda0aec37f83012d5a0b0c8b996ab013a205c407880906560cb419396a92892066c6739347164a33d4674840b238202fc11487b9099e08648e48cef0dda17e430f8568ad8b1a148d656c399e2348c1e98bd8ad83)) (q (ReplayFast.packedGroup 6 0x2c6cbdb80c72dfe2e2a4d0cb1b010e04fc37f8b952f762ed436e89a1275e2e2c30c970093432ed40438b9f02b21d6cbc641959342268c5b68b9b27822024a248dab264a35a43cd8453103a1bfc6c88631101e1bbc5b08b571ac2088c068876702c6252c48a8203032a368c30e9559213214cca714b6d93462db45cdc54929dd2db64d089a310121d4c9e097bb28924f049c1875b2c6a17449d78b9d1cca387c0f080b90dc24372584c0bb1981268e37e89a32a862c224d1c9a113462e6c119943716d92e6e4d189a116da4ebc063861918ea1bfc37c84e113421d4cbdd8b571b2236ac6c38da3016a31f25b6c5d11b2d2d864ae973e9347268437f8b6112ba268c9e58233286e10f4bbb8b6d02c62e6c2e88cb297370f342e88b9a99770b6416b904497372e746eb8e3d0c6203aa5b6c5d11b81268e5b0895d13421be437f87530dde5eec9e5841116da4ebc06385fb0c3213844d184550ece058c65d881d173532ee5d98cbf1ca638d473b80d1044618c4a69975297371cd45cd8b19193e32ac65d80b918fb1b84b814b9b843a2cf470a8b891c5a18c40689426934731f46e28dbb103a268a5b6c7532f765ddc0ac96350eb62d548a893db2e212d864d0823316c250dc2e8971a96c35dcc2199739103a1cd459e972896ab05643ad8b2da1da0b648a84b238dba1b7c6c54b178c464eba4d0c80913425b3c58b954307cd2c5e40489a10ea6561a584c54916464e6a4d0c9a112ba208c19686ff10121bbc5849325270617449d78b6116da2e3c5c185fb0c3a11543b38b54961326844ae8b0908aa1d9c9e58411134225745ae8823065a1be437f86ef0ba24ebcbb685fb018e2e6c5968b0716222c4c5878b1d0c62186436f8735162e1f1c3cc9474973717ec1199437087a186c5c78b8316da2d564a68b9a965b0cb45968b4f16b62d445a6861916a92cb62fd832d027e2cb430c84e116922e5cb828b8c969304fc10e8823065a1cd44c08b3d037e063c5c34b2d974205643ad86dd0e6a4542584d3cb082208cc1968b09286e17445b04b09865a2d244118b670e6a2c224d1c7351679268619683270ea6268c4d093e928e60f9c19683270ba2173cb8d971316595f7e9e089c8afbb01249a657db858e4592988d31127d955b6226840aa87f55bcab64b23964650fa87fc2d9058243fabecc0ab03d92a5e4ea83c114dd26f64d583c1133926b64d689bd06522a5a4d6c32b065a26b2bebd7d715320ca44df57d786560cb44d757d5afaa2a641918a26afab0c9c1958a20aef3268c1968a2696432c84193973eae4f5c9cbb957719b6a5dc2b9cd779064e0cb459a571bae725c6abe9c42920395f463ee875eaf9f011c0645009a0120a0c8ae57cd844210a423457cb847a08ec15256d18c3a5b42be4c65d0cc61c024a6c63129be1e7c4a657c7840e1712be2c213022d5f0e109811481d7107407557c18ab61712bdfc20508f15ef625685c0af771b0437257b98d9659224a6c9351299561ebda86998d321ae2aa2d587084a0634aa257b78d821b9abdac3db2d9d59d637d9674af671ce4892438391ca230c1c156b9a5725ae49575149a29215cc89d57b1802a008406457af846655d2b68c5612651568ead196d0af5b5b749d755438a92550abd5c26102ee4d6c39583aaaa6b54d423457a9891a12242e04a6b84821234395866e8e1f081c387495d87b629ac130895caf4f08fc11e96acaf4b07b4264943eaf471c7c3ae57a18fbe1d6abcfc55b0b815c4e2ad935aa427484cb89579d9a5a0c4c5a5579b899e51eabccc3c5010d5d7e2e3975f0b815e5e05082baaf2b38dc39c8d8aa1e3094c878521385b2484abc9c7330e6a2fc2bc8c799031e1f044c5c98b037d5e3e39e8086af1b1cf48a85781af0225fa909d2130582470abc5c22901915e2621783d312f55d4e05d9752a84f1e640c79426a8cb52e4a32501185824042b75c5d116ed4c6698c96eaaf0f5aacb249172af0b2ba41888af096bf05040e146218c4252ba584cb0916be2cf605d813f16795e0e1fd82b8af031d9cad84cc18866207439a8b3d8dc2183c0e1898b0f8d2c7e6608b1f06460c3c59e4b1f99822c7c1888b2499830c94194831319815dfe0bb83aaaefb5b6ca74577b864e0cb45735773aee63172bbccd25064a2ecabbbd7792eee31d2bbcc13f0282365abbbc14319655dd62e78b2ca6bf11549af4b37862a0cb459b5061a2ea0b148305773864a2c626dac3271b695c5669185d11a1d3c2e7859714adfb5dcc1898d372dfa34e2bb9cb6316de5bf60b196fcaee3348c1928bb0ae7f5cfc590576faede413c160906caedf0b5c162916298d32c641898c68968b0c541968b4496730c541968b38aedb1ba43f093aeaed75bbc78b5769a7821ba2bb3c2050be95d9660b832915f95d8e31185b2aec35284374575f82e215aabaec20d07555d6e0b1968e9073212441c57598bee17c40d093fcaeaf186c2fb575592f63684aa547538cfe1d4aba9c13f03855d46ba8831506562f8aba8cc1706222fa2ba7d6e104315d3601e8498ae974d040bc57498a8e521a3a9c6590ea54c260998218a1434c24854909d09ea4282ba3c69509555d1627a8972ae83069c0cf856aae77150c9d856f982ee0ea2b73c03d04911d4e35a87529e2f1a5478b56a584620452b37c221086225eaacfc93511c5517609a856a8ea7) (q (ReplayFast.packedGroup 6 0x4c00f80c8952f2a5c6d153dd904e11b26dac3bb07a62ff254bcdb507a62a5a9c2c8270e154d7e10e9538a647209c383531f904e1c1ca4894a8a6131e640c786070bc5262e4c587c2a603123400a8487004a40760aa85ac9b47368c4f84d99883a4e146cc901ca5cb230cb3c52cd8d92148427050bdad1e07dc1fb4991a17a4b344c885110a1a4b3a949c61d29094a363ac85aea4e7016c12e52098c1a523a8a8c6db2b4d4486103863ca1db188c3f35047883a107c64a4b0b8852104c58550118b9e35d26a9c61d295d34f645c88ca838b04fc0e24197832e379a3f4c6230fd10c7669e831d1bed2c36112821d16190c7618e8d52967f2ddc5ce831f167d3d466b480269deb0f3457d4dff9dea4dd26abc4ad2a35355609b856a96fb186c3f14aff9aaa2bfc5be83cd15e12bfe1e283c715fd35560438b4b07a62baa69fd5331ab12de602d9746968334fc5bc8b409a7f34fc190831d1bfd34fe69f83351aa92de65bc831f1749350e7a88d431c120c746ab4d43a602350a7a8cbb126022df273bc4bd2a360f926ecc12d0b55372e9bf95d50b593716009801f018537069cb8207075136ee318979a9b6b2a5c1dd89d09b472a6c1dc8a789ad71a1c3714d69902e358609793088347068c98f4d59904a11a2698c4f72275330639083509923037c2954be997d235e46e5841d192132fe06d806e990f00741a94c83840e5b5263ed29322420da49394c758e725e4c61e4c45882610a42158c869883081cbe241c588525f34a9981c4981713d4601c6752d8d2fa65f48c75082e35a25f4c4290826320a5f1c6c909c92eae39093dc8133026c04c8218973f56040634b9b902e0bfc180974e96f74f0406349a1902e2684bcb936496e3013c2cf849e87fb04cc1fe834c96db40447ff4b65814a08625b0c2d924152d5e0e380c896ab08146b540eb901252240754b498b5a16cc5a1c71f0eb12cf624684870b5529ae53585aa96330f346654b05a412469c161916c82db081cbe140eb81d605b4189831515f903ae075816d15d20cb45f44afbaf0a0c4c1948be293db53dc99195a682db03ac22780eb02da5d0c4f693c1279603ac21e816d28e610441d696cb2e1231a41ed821d027e5bf446688c71106235c57d831316de2d8c154818d06720fca57dcd391686063405a81ba93db05b4075970902da2bec1898bb30e6a20749e5841101d6202458281ab264a4e0c4f689a116de1d6c1548f50960b05b45d98735103a03ac6348b3d17112bee075816d1a6205b40758809279610446ac85d11aa62bec9c18c6895f71cd440e8b3d1a8d2bb606f808d2d9927b6189845710121bbcb848b1917665b2c1e6822b264a4e5c5b783db0f365bf4a7c8b62935b02acb5a49a3a1be0b1c875416d81d64fcc0b649a18d960ae20b6c32d062a113c5a2816d0ba24ebc3118b3e82db0c54196844f28e62cdc1d693cb08222d1c2e893af167e17ec312861916922c12075c0eb02da268460b832906462bf4aa18bd8934305b4075832706560cb45e6954315e105b69f9816d01d65cb44d189ad2fae1d4c4f689a1065217445ce49a3a7e61d4cbdd816d01d62024b9689a306522ecc112978911d2220c21785d1173a4e0c0638b191712183c05d81c10dc2063c86d86191755268e075816d0ea65eec4d18e0b10124e0c64880c71bc610e405d86e1089a42ca4d1c16d01d65cb44d0c5d11bed05b63a989a302da03ac3a997d7135a26844f6d7b72b4506563a997b682db05b40ca880927050656075832b13da065470649ed901205b44f6875301d60c9c19597bb0df21bfc36e8aec95df17446ee4aed845203742a49543022a55646748ce7264e33bc29a84cf25c927b60b6880927062686075832b065a5bacb51416d901252240b641978c0e37820cac5d11bf505b63a997bb065a0cac07588132d46264cbeb89ad16fe2c349f486dd08722d2c22683cd2522173c1f297ab16f103ae0ca8b9b10120654075875302da4e0c0cb416d901208ac9cb83ad2892104499293c10dfe203c37789ef13da31246188afd17ea312c60593e90c620c9440e879b17b22574601876726be05b462296d11881065e40481952892104499293c101d61bfc377832d2ef62bfc57a8b0115de257441186310dba5e4c3cd8aed2f021efa0cacb5701d606546248bc515fa4f2c1199473043e0c9405a8411075a2f644ae8c0317ea065c21e8c0b134250dc61c49a1831a1ce40a2967916f606ea0cbc19501d62bf437f8bc5016a1d4c37c97bb1896065c5e28afd016a30c49d780c7184a18643708c4509c25c0a0cbcc4917ea312c39a87532f762f1461c81590eb6051482393db16a9065607586ff0ea61bbc196977b15fe2bd44ae8823279618c457684110ece2bac0ca843d15de4d7c57d861b275d065637f8af515ca5eec58086dd032a4ebc579861929562bea0cacaff15d62c0439a8ae515ee05643ad814522a103ae230819513424f2c119841101d64f045cd819681d706544d09473279608cc37f8e510c6232f49f983ad082211845d8977112ba370c043819702c604fc21e80eb1bb126860ca89a117362024043875327825eec992832d1b6a2ed45b8895d0dba2d9419c9383173e1d6c0a1873d251a54848a849a1901252244d04b578ea6268eaa1869893430cb40ca875316364f2c2088087027e26849d786232dba) (ReplayFast.packedGroup 6 0x24faaefc84b1f5618c4317883b098e12e4754932b9f6e3df602c84a4924b3f4c73e884b1f56013c243862d0c5e1a24362849f0ade167c7e789250a9e15543888f7d048219bc9959593127d4cae316862f09c23894259877b0b8124fe2b7932b1f9d24963168925127e577c308532b8c5a18bc2a8854f0aaa046c38883531ef939f69958e7d1f814cae4258fab09de13b49954e7dabe639f476b55f390963eac284850726573f5cab38fd29cfb212c7d5809f1cfa07747e985051fae1a24a2295f30d8a167c99586e29cfb212c7d5804f0191212e4258f2b1cfa3aa4c1c9837302d60f60ed9494b073140c27f84eb1dae3f4c7e080473071605e3189816b07718c4317805500c612947db4e7d90963cac3188f711cfa3b5c28180f3302f5a7c479853e9cfb3dc44258f2b0c6239f4b4f8f3f11e2246c196853e9cfb010473e84ff0a0213ac7e98fd71f820774362809f264e030c06f810926824dd279fc631302d212e02693a92d0a09cc754804d006260dc425807b00ae3cfc14a93a890970134318884b123a14fc28184ff09d63b5c7e98fc130730774a4a583781ee3dc2c1ac719068160ce4168474b06311743ba8818b05f09441854ecb81523b2a83cc8090a5d418683082d7058241e2c16c013003e031243fd30304e103ee111813f016e070c43f888110ea217c0c381fd01f560ae05c80bb160d60a63bd85c6a517100c94558278e4a0d3ac12d0e106d245dac11d82315962b8c39c8a6cb0475e3c564873514c160868a6913b09e6450ac0fc307261e038c137578f8e665e3ac0cd34730321392c0ed81d0c1e180c65b581d9c4a38ac3038c9a8e471c9c3918818b037388c6c087351c416066070930eb02f5a7c479853cb02b0a7c0af581386723662c08c21d043e2bca479c91d11e5603e38e871b1031603610f8439016a0702c05c68f0ebd60263d3840eb00f1ebc368840c8bff1e642ff87bc8ee305440a9943c85f7035c17d476f8ee21dbc33758058de214e438557f9844e5fe2c01c22701a2209c3788539280960063118638afff12b49f197fd842614babfdc22700ea0cbcbfcd4a502014f7619a93dcafef20c4b6757f58d561ac43d057f390521f8abf8c543095a5552bf7c7e103c95fb612282eeafd7167424f40818ee6171a03fc081000201fabf4c82f2fcf150c31c57e5a4de160c9294b3f863a2cfaa63c6f1298d1a963528818afc70a749eb57e1905e18f2bebd5ab004e50f4030830aacbf16ccb2f85acadaf089c2355111a94a03fa6e4c71f0ac92dde5bb832922212ddeb6b8b769acf372421384151acd37266e48d72adaf0cac5ce5111adae37da2c8c591249e49bc2ca9110ab5b14e4ad65023843e10e405a9022af9b10ac4108fe72ab95f1636684e0af8720bc32054c7904e531c233414f8cfa15fc08f8f3c8293053c0028148af83365c6b98b5126da3632bd5c67f0cb61b0cbcfd33f0d712ca629a8b292dda341a382c4cf0de2207c36d86030f321c144af88df122a17940fc8518837306d40dc9106ad3300b4b4c4eb98ce63ae2702c3211c09265e18a8996a62f4c6498b46a38d961a8aad1c1dd2b45534e36a94d2961b088c586575b8eee5f02babc7a52ead5ca61e0975aadf31ddcbcf54db8dea536ab50c0312d415bb641794888c431e94310552b8efe5be2354c6a92dd951ee318947a9d27047c74952cf8a7654aa661c331063e330a85cd0b9259e140428484ef216d5c16b8297ab2e523792bd5c3d107aa3032851d7ab21461404284909ca147428c2879296af574a9494e850321515e6e2779294ae5b08c431f5729879e309a9f9d14b27e54c6e27f84ed24954c5e98b972d26360b2c84656a3a39a4772a18d6a30b12162c88a515b95a22b5c2a68ac6a297456c8a552cfa86213c428192cea86342fc27590cea2b70b9c16882e32095452e8a59051059a41ba8a5c2e52e51351e8ad94310b1615cc8a54317862e351abc4c0612df95e1610685f4af031844bbdc93f11e5091e33e803d048d5dce6ee842d19315d3e33c803b0b2a513c3a357478a0e143492645918b2244542c791088b23164c2c89252ae4b152408956c1ae4a4f729c2d38527b91a8e35196c099b72f3c67383b919b55cfe19183271bc55cb698b82cd26355ca616982e722c95c96a489322a95352a49c2d49127094de633d9378a887510c76a5711a09a43840da91869083016c4205705979e33f41e98ce6a0070a148015701823e15fc67056ff8cf649c2b7ec6a304d95bae938859522255b5601893eea7774eec33d867d24a54de613c9378ada31c543a256bb8a02300ab51d2530b1a4422ad1c0470b36517a772d10b22224424772910e9aa300446a855878e261d12805d01f1fe60b348055521a4ca0b348f854f981360322786cfe11e1a3ffa9bcc05726f153de0bf92f4a6f300bc9bc8248a5eb25b401896baa5bf4bd496f857525ad4bd62b9858925e93d461208f50a0cb016402b9064a3cb016402b91e4a9df00ec2ca93eea3b3016402b91d89aab1cac6aa54e38cee0922a69c675236d52beb9282d921aa0b5cb92548fa306509e1729086a5ef4bdca13547589de140492551eba3d60b348be51eda2fe0b348f652f7a5ee47d416491888e031b2c38051e9a3d20b4c92352f9859e4be48fa5427a3d2491c166917aa7e742cc90582cb2359371e2108dc69b47))))) (q (q (q (ReplayFast.packedGroup 6 0x81c10482310b8e020440388130c72600429785fb1c9e384c6f68e4d185e32a45c9843107a634fcad244b18c6218b425882070412171c04088130a5e1bee71d8e4d0ba230ba258d7c30c82201c404882b0b8e5ff448c44af8cba1bec3208807095e1594258975e895f1bec32088092f86196c9d886310c5a50dc37184af283612c410981770a5e36fc3578e131bda393c6178e4b07720fa436d8f88895f197432d86310c5a18bc721856d095e007427385288df718c4316862f040e0824a0d8e43095e1bec29749198c6218b448c8e3a8b93084c2e44fab834e53427bdcb991e7f14ec72c4f279c5238ac3998e1a923318c431689189e4313bc7d34f0989fe15f428184eb0b2a3ef47638ef11e0f568c7dd47a98f521eb4337457b8cf615ec3dc83792b0d3bfe06f852e9db719e47db4e8797521ccc5d34d2f91de24842ca8f2b0dd63f2a49fc0130046055a48fc00f2c65246e70c87331c2d246672687331c9d23c62c6857528de3bda447c0490181000e318862d0005215e2c28fa290ab18c43178e4710a720bc31c48358b1a3be236bc6c50cdd1a5e318862d095a1564709453f806e01cc48384948a7b18c431680950d7e137226bd5410dd10be632d86e684bf135448c814c80ab1a0c02a42599f96568c77d42018c3a5a220ffc2e31f1d04961728f1080ab015433f8fa70d0a3c4416c8f5a815f011cc1e40918122125a04bc1ab018d000e47f8837121623bc26b8003092902469e685d280e718c4316893e80ab010c32980550cfe1a1412f88ef015e23ec0398ea51d0e140426a803d10963a7475095e905ca39fa039c8f1123623bc47d86530ce218c40188fb70122140426a853f0a7a03c407b80731d623c84af48f1880e703a447788fb09aa19c40188fb70caa194c04b8073048e0b341be81251d9a34bc756412583fe3bc4af48ef6812f23d4498862f012e16541be824700ea175204bc8ef0ce223d449888f9012e049448f41ff92ea027c04e8f4a824b22dc31788370c62129411a88fb09aa00c47db889d08fe20043ff81fb03fe080403a8247059a1b5c1b9836710a60be441a812510aa23341c882590b12174c34b88438e62193a04bc62f106e18c4252823511f6135433880311f6e227423f88010ffe07ec0ff82011192247c03a8247059a1b5c1b9836710ae0e442c485d300161cc442180970c9e22d444782f904b134be3b08ec692eb0774a66491f8b1218bc2ea48f38b2a0df40a4433f8e2a0d9c19f425f8ce2097c018896d1f6e4edc7d5425f9d4a3a1c01e93b6815f23d44a080af1d4a3a8c280858f029902be2c488f5128219c40578501029a23cc07b8f68815f19c40188fb701233bfc7d5981701ee3db2031c8f51262247a02ac0430122140432a86710c6218bc12f805500c6162424888ef11ea20dc47d89211282129426a8f2b029a3ec47d68fb30ec202ba12fc0910a0219c412f88ef0b12124212fcf27015e010412f47618b3634ba12fc6b5011d02be04885010d0a18c40578edb26ba23c448d853d0e063c1a0a6c62d12e902be0488501302e3cfc381803d2d3e23e417188f512822544438889d00e219c4400862d03f607d410082e501f2217442c885b114a2324459887d059a0be436e80af048e3b842ca974f0c221d140e086490e2a05340a49729000e0f5412f828c815f0df4770409180e219c440086310c5a07d410087f51dfe00f47db8fab302e5a7c79f88ef11f223ec43888370cfe3f2c7e080911df60cb4383895f10c203e43b080af05960b8449c84d71e9e3e5c7bd8f091f7d024632c86570c6218b4020812d004e024426b8fbf013e02a476982cb1e9d3f06318862f00aa018c2528fb49f5713fc7d54fb78afa3eda793c5891e4d3eae28184eb1f553c9e074867111e6140c27f850109d63c9c7d58fb7892e51dc7954fab8ca619fc7e88ed31f7e57a47e54f2b8c5a18bc389854e9e4f00f477fc67f0d0a3c9a479c6310a7e23cc2484ed78c5a18bc389857b1dae59f42a74ed78c5a1ed42bd86109d53027c013484b8c5a18bc2be8713109625ca4bac7b50c21212ea3b854e8087010c4258eff0c5a18bc4ba8fab0076140c27f850109d63b5c7e98fd71f821b14af48fcf023e15fc2a8883f11ea125c33e95d31e5525d64258eff0d06131c7548fb71dae25d49954fb7898e3aa434186310c5e012c24f84b90ade05fc7db85d500b224b441b84a4a6573f3c7c5c62f02fe15dc2ea8925124224b24bac0430a1213c42838fd71f823f4c36285972d2a003c24f44d58c6218b435e84d4923f05fc2ea40f380f6214448f404381e63aa4318804311fe2474c1b853e808703cc75480431f5618c4317932a81e7010c2638faa8087212c77f86310c5e577c2c588ed11de23d447888371262246c2ea85d30a7a14fc0bf8ea9307603a47c588010ffe1fd41518787011e25d401f804312b63b5c79580f305ca1c1aaefc84b1dfe18bc2c588ed0302501a73ec9310ba924fe04984d6924b18b4317811f0aa1246647d893c9097212c7d58e7d124a3f0449f89190c6214fcc1b84c71d514cae25c932a927f18c4316862f11f6248426a84d70c961af400480931fae155c76b8fcf0b3e364a492c84b1f5657b44258fab009e2494341849e924b24947eb95df10963eac2cf893f2b2639f43168e2cabbf1c0c7b8493f90963eac2cf95df1246) (ReplayFast.packedGroup 6 0x158627f85051f4d157e24586870dad01562998055095a14ba259cfa70ae6160c7e585e71fa112be02186870d1a0c7669f8fbf09d63e9a02ac53300aa081c320405590264f8a021c53300860154257855f0e66190410485e9063a2a9ca4c431d8bd214cc39986410416082410384af0c721864a43855f00aa158418e8aa5154612ca2b0c9b7136a12ce25988f1102659d42b085c491e31ea440c852d0eee137c337431d8bd214cc39984af0c72186430d85fb2966157c9d8853b196637dc73281fb0fea10c405b8b6b2fe20c722f4c4af0a661ccc31c8619290e18c459485330e6619041058207095e18e430d94870abe0154021863112361dcc04084c10df617a440c97bb097223c435b8631183a2e0467b80750b123a62478c04300aa12bc29987330c7223c461a491b9682246c29d8d4e91e3179c4788e568e67157c25780430c6214cc4038805162a2cf4399863b040a081c11885f70b8e2ca425c8e56965338f45c7853b1c1d1cce29984af0abe201c59e8b15105620bc9d888010c6207d430e87331bd2390471f8e3d194a383c36d8b290a7610c46808b8f263e550c18f8d488e672c54415882f008618c448d8d4f0e661b6c72a87391b291cce3188043105e20ac58a84af1236353c30e853327621ccc6f98e55165234bc6844b29900207d41e88d8e8e6718c4021882f10562c54257891b1a9e14ec5a0861d0a664ec440081f50e6632c46f88cad2a8610c45948331263d353e72987331ca134be58a882b105e14cc9d88043100218c40fa853b1682550c6588df31caa353c697831f2d8134fe27785011f3534be1e98c329963200431881f50e661b6c6f88d4d195a0c7c218931e96832e5c3998b94967b186407682070c752c562af898b8a6620d640488072ffd12ce32e8661096634fa2afc4af00aa010c318862f0a66157c41a8809105e20ac7238e731cde38a429d86db174e08c49e8863b0bce578430c96431f9520d629986310c5e521c4c584af0a6618e430c94870c5e20d45cc8f3f1c3520d62998641041212bc31c861b2966521c9d88055008618bc58a88351cae4cf429686f70dc62d0459e8c359e123c847cd4b3d83f607d43178ddf1936308421894fb2a66482241ac835097214aa58ac533095e18e430d9487159f18bc5d48e6d1c55157e2578055008618c431785331e4e157c3998acf0c72190430d82091c922a9c2964acf8086157c3998f27095e0154318862f105639247158e8727a22a9e41a8e568abf14cc25786310c5e157c71c86190c7608c44c5ce45172214ec708455f9e4e12bc02a862f0a66262c30c8dbf167a18e4b44863b1b520814104823109be57842af852f159e2a9ca5d4acf8c5e2c5429d8acf29752c563178ba9174a2c5436d860f1fa1262e2578f270a664ec402a80430ff607ec0fa87f50c5e37d470d8c351056396472e853b0db62e6406f823127a214bc31d84df0bce57842fd861d196212e426084311f4e3a944c58d2f2d4130d631793b11bea07ec0fa87f50c72521ca5985fb0c362e646588e5d016e30d421883d32a693c9e3c184af008618bc29988090c72521c30d86191e4e3dec743c7830e663a1c736c53b1ce120d62b7849f009e161441a85e70b1a15d477b4e698342009a72bc5890b0a15d47d185e71f41363e19896c09a97003cb174d3facea14a429784df042660a43374697ab361712258c17f1cfd12be316862f096212bc7368d3f1cd620bc34b4d3f8c5e18b425884af1cda010c3998aed9cae2466317862d1cda1a5c7348533276237f4712853b1746557c118981d15da18ea34bc5330d2d1beebe187732f8d12be2588533276212bc02187fb0c6218b40fa87f50df617142e082070c765f0c2fd89190c4a34fc6f68ca9185e39347278e4b1c260f4c21886db219a11a269fc6fb095e5ef248cc4ad12311bee2578533100e190410385c30c7217eca5994870ee612c49d884ad0c6218b40fd81f50fea37b46548b931c2630bc7268e4f07a610c4ad2953308d112c629984af008636fc41594870c82081c69f84b10b8a1dcc25686310c5a1bea69fc62d0c5e2e8c712853b1cd112be316862f0a6612bc69f8e6d1b7e52d44158e570ace32dca438011003a04b45d18c3f018638940a080b71d5934fe29993b10c5e18b42578dfd008620040fa8697105e39ac73487331cae557c65b84311a7e17ec3da863b263e08c419a8ba29a7f18bc257862d008614cc34b882f1cd61ccc72b8e69276237f4576863b04622e8c19a8f6895db18bc31685332abe32dc2188e690c62390c3fd81f50c6e389429d86db174653c41988aed1a291a5e9d8862f0c5a37f431c9487296617ec5d18cb708621a5c43e88e329f60cd473446978c5a18bc0fd95a51c4912be2998055095e010c318862d1a7e12b434b8e3b1a96393c39e8d8e9a9718b43188533008601542578d3f095a20aca438b931a96384a6dfc82b30011a5e3188533008601542578d3f095a18b470986310a66010c02a84af1a7e12b4316869704622e4c6a5c53b1c951a5e31884ad0c5a557c65493b11bda1fec0fa863b286e17ec7258e4f0d2e1b6c7b9843129e22e4c18f83311a96550c6814d3fa76218c431684b12abe34fc31d97c30c8250dc2cb88071012132c2e386b9042602342978ded19522e4c7258e4f1ee6384a69fd55f276218c431681fb03ea)) (q (ReplayFast.packedGroup 6 0x3e947ac82df058e0fbc75f46d79eb21b5caed82c31e891b5e7ac8f8d2bb63d141608f0f08b6082c10884591f06111422195d32fdd1a5e020815a837345242c5857725ad06de0dc9037036e41fa31bc6852a0d172611b88408ac319ec744958689bf011c77144b1876a0ce43b3879b103a1cd4258896f0f0d12c646288d5217912be97288d887770674116861d03cd0c7606787f08403081c9cb41fb8ee6170202ac22f2a3d010e0218533063a0eec02a81f596b21a3431d8639040a20bc551871f0b3a1d5a02ac533077608045ac8043276201543fd863103f607d43fa862f0c3212bc6f58a07194d12be021831d0d1a0eec30c849f001e015429984af0c821f4c40388050cc61c7c2728696895f0c74021868d0776186424f80450026003caf285fb28d614cc1008b59090e4ec402a872f0ff618c40fd81f50fea0814103820b046218dca0d84af09be12c43ff44df8f523b542fc871f2c4e19bc3b986c1103112be5df8af5181e30cc60e8431016e12ca1ddc043063a1a3402a86310c5a137c2d195e51c26127ca35804507761f6c2588c2e87770c74021868d09be168c29987f503ea07ec31686310ff6015424f804528d6384caf293b11bda1cbc72785612f8630bcb1584b0863b14cc9d8805500861cbc3fd86310c5a07ec0fa87f50c5e12bc7218ded09be172472785612f8639341dd8055008618c43168e132c561b5c18e43bb8bf64ec46f6872f2abe16649ad8ca907762bb236bc05509c24e8436287328b93015402186310c5a1f6c709831d27421cca2b0c22d195208c45c985fb086212cc05b8e1289bf18c402a862d0a664ec46f680430e5e1fec0fa87f50c765a2431c8231185e32a4417882b172639347258e4f066a0f4c21886d708d912be29993b100aa010c39787fb0c6207ec0fa87f516b2137c34386fb10aa08142578aa30ac217242ac8b28895f0154021872f0ff618c40fd81f50fea12ba42ac6fb0086137c2998b592762015439787fb0c6207ec0fa87f50c7612be30c8b2900861a1c3298055095e4c9c39946fb8086137c343853304022d6402a8631195e1bec31d8619195632944da8c968df714cc02a8631040218bc6538205177e215437d8aa3195a18642e88ca490ab14cc10080550c62137c42a85e7095e325a42ac04309be14cc02a863104021a1c2b08c9689bf14cc1008055008618c431784df0cba1f4c10388552836329a42ad41b0b9314cc5ac93b100aa010c39787fb0c6207ec0fa87f50c5e37ac7248c2d086223c471c861910aa0f4c2e48e448daf1b5ca7344df8a6608045ac93b100aa010c3fd863103f607d43fa862f09be1c7438f89dd1bd6329c503861915f12776021871b0a662cf44ee4a079c9238e43978b4093bb010c38d871f0e3a198c2998b592762015439787fb0c6207ec0fa87f50df6171410685f90bea1874993962b0e661ffe5948c9689bf14cc5ac93b100aa010c39787fb0c6207ec0fa87f50c5e1f4c11687ff09be2adc55f8a0713ba2a342ac88f11565137e299862f0fea07d40fd86310ff6010c02a87ff091a1f4c1028b590f5219bc58a86190ab2137c2b08e1096b320ac30d8638962b14cc31787f503ea07ec31887fb008601543ff87d304164ec43978757105e18e42f38b1516520c7436088190ee638e46f58e49168323c46164b299bb6386460e88f11c1d2c56116823100aa18c45888c970a7632aa3ffc7d3045a08149d8872f0ffe2a8c30c87570df638e46f58e49185a23c46534aa38bea201431c47ff8c364d3a3e9c6410c765f0c3e986190ead1cce3ff87331f4d06960d28e68931700fc754491b8cc61d7a3ffc5090a023b02258c91b0ffe142425847ff82fe3a9226fc7a90abe17da259cda50f8101563ff8055106620ac317898b0966137c7138ddf1c562a8c30c8aa71c352a8e021872f0ff607d43fa862f0a665a246108c9b07a610c42e4c6d729ce356226fc7ff00aa20ac40280430a66172430c8da90c76137c1028d6b0bea16742b045c980aa20ac4178aa28967262c3ff8055105620bc2e48809008618bc2998e6f1ce638a429d86db174e08c49e8863b0bce1864b1384b31cb52bb62188b14923308bc23947ff9316010c340805510562bb43c185c9008624643ab46d780861cbc3ff81f50fea1c0c36b4aed80aa262c316862f105e39aa4c5c98b00a92b3e118863a87772b3c1e983bb18012b3e60a83c11b65172602a882b105e2b3c2e48aec962b1f046d08d5895db18bc3168e6b187e18bc31685d115d92b3e02a8533100a010c38f8acf15f317d4102863a959f186402a80430fa620bc3ad44b389663f2ca3585771df5172602a80430e3e20244038533095a172429745e987ba59aa02ac53329b201542f486191b7e24622f4c0550bd218bc70d8e590a7652245cc4aa78ba23082551c75b008526d625786db0965246e0218efb0a12140475695e51dd511a67f384688bd3015431681f50fea18bc29993b10c7252cca4385fb0bd230fc6fe8cb7174638946ce80b7038b0f140e245e98bf60154021872f0ff607ec3fa862f0c362b3c2f48c211786304c57c843116b256922f4c05500861cbc3fd81fb03ea1fd431785e9191a5f3463945e98e5e17a421b84311ae923c621885e880ab14cca9480548e67140c76946d788da0d8e1b187868ac315847d185011fa117a63068b592411) (q (ReplayFast.packedGroup 6 0x6ec3854289845e07c40c482a701ba4c3c404939708f204440758bf12d5a062c61d80b3187a1d6c63a844b05560a3c93782910512462a0f8c1f1277e02cc5e08bf108662f9c0f88c39062a044461d875b18ea49220f8c18917ce0aa46048111187610f461e875b2f2607c2144c0b302b244545f882cb048a0d948478bd3245235441ed93810c560d447d58663264d07c661e8c390dba0c5437492708223560c5e9883103120a9c117845917e2044461e824518720c9c14480dd2d5a43249df939706122ffc21e828b003207c41a691768513560c5e98bf1022230f412280b3178210cc0c482a7045e2f9c1548c09087a4fdca1593ff033e0f741a88bff0cba1954129826b049645620fbc81f22a1044661c958317a62fc412280b3178210dc0c482a7045e116436e83272fee0eb41ee8bff03ee261c45682ef015604445f380dd2d5a07b403083088223094c08841f797fe0eb45e983270dba207c5f8824501662f0421b82ab03120a9c11784592b4e1f0caa58c090fee1e5c61b81a7081e0cdc37e8be704a60e3c46388a92916307a088c6f3064e1b744c2897f130e229445988ad12b60a2417d82ef2ce601c461580ab0a6604420c4c22f031243240fb8c3b0eb607dc61e979328e62fc40fb8c3d17260622147cbd317e209145b28c3c83ef0624117882d2f6a2f4c0fb8bf121924efc9cb8245087a0a2c14780eb0df24584b3697a4851f08bc9cb80dd08b20c2c987839d2f4a5a2c945881885175c8c9d181ec83ef062411790c9187630e40c4882d2f6a2f4c5f3830f0de6208c0598bc117e210cc122819103771b7c60f419185d622c438341899872064461e8bff01662f040dd958317e22f4c21983b1064e09140f881890ffa07dc5f393bf087a30240c683f311b2236c45288ad051e0ba403897d883ef094c17b88a3051507c6416822f17e20ce40fb8c088313064461e80b3178206240c682f5181106260c88c3d0376560c5e9832717fe08bc5f883b101662f04219845903e22f9c06e93bf087a30241f988d911920e441c7818904a25b820f8c6f304a62e0417b41bb845e064461e882d18764e5c1d68bff070230245f8833901662f040c6842107e62364464968f03e2236c45688dd110625c441187670f0e307c05d86df05da0df40dd4381832230f417ac82d045e07de21e847883230aac61c881f17fe08bc0598bc108b227844f284390dba0644193831517a62f9cac180dd187603ac5f88767076a12c439a830b181209444c087c7130a23241c981f103ee06240e081a313590aae0598381178106465f88bff18720aac5e986dd01662f0421c881f045e0ec412282eb1156229c45688a91186232445988d5130e255ca7a8c09032220c41c087c30fee1fe48eb870b17ce14cc9ce847901662f0421c881f0dba20c41c0954b186e08bc9cb815917a609143d9845905ea5c3c37e83fb2e4660921c0c60f183d0bd60598bc108720ab690c95688323064461d42ab81662f0421c87b32b0630ec155815917e21d6cbc984b1249244548fb8c0906ca0fec91442ab98761b740598bc108720bac45588ad1186261c5f881918dba10e43d983b50e6a0e143ad956924e2462c0da95d3211d06260b08218816708ac5cc8c3b2aea2f4c2f493c1187a2e6461d822b2aea2f4c4189397075a43245ff9325181251242088bf106720bd45f3879b048a11641fa82a705560ab40c58c2b177e0fdc0fc81f703de06240c886fd15ee30e4318833913c6207c36e86f117466014a0f895912be255405988c311922454ad88381071a146c3b4876b0e76172237ec0dd2d5a4c3c10c86fd2e392efe9e08c3d173230ec115957517a620c49cb83ad21922ffc9928c09289210445f8833905ea2f9c1fa82a7031630ac12288db115a256c61c881f0dba1bc4c0282ef2ce62bdc055853327850fd69e08c3d173230ec115957517a620c48648bff264a3024a24841117e20ce43cd824507ea236c45682eb0dc2307a17ac79b061e094c15482f507ea1ff446d88b905ed2e9e328865d0ebd2e8e29d8c1e97331e0c9e08c3d17e21d6cbc9843517322ffc2588c09087630e436e86e925852e665cc93c1187a2fc421a97930f061d6c40e822b08e610ec6048c390f361b743df898712b62e8c5e9895d17ce1bcc18a870697470f2c193923a97334f0461e8bf12f261e0c3ad8b9387b62f4c1228b6598720c9c36e918b296249c22f4c327187112c620f84b087f320c42f442f588461e6c15482f503f207f41fc957f0725235e073872328b922de15b88b581422d9217ac42305521e6c17a88b7116a232446b8ed107252e0669e838e968309dc13c9014967b400c8e94b29901e202458ac69b27292be610f94c895db606cbc79794950f2a2c543802693b7276c4ec8026957f2afcbcc8c26957f0f1c1e98bee956f048cc1a4ab390265e241d44aa7ae96086218dd05f059241da18bc31719ce34ec18d8de2862f330c18b8cfa954708fc98b4a8d8ae6162486c4a078cfe1ffc37149dd87a25cda4dacc49079e38224b7c96f0b961744621496f9cba173c61e48f18dbe1b8473248558dbe1b8473c48419082215471485cd184d21562e58aa69083307c70d85cf1c411ffe32d86530d711fd632f86570d71198633086590d711f4e33386590dc51cce33286570dc51bee9ad92d28daf1dd41d343ef8dae) (ReplayFast.packedGroup 6 0x173c5124db382c61154a61954c820726a405a81ab0042005406085fb1ada195c33286e51b662574081832d211a070636e8dfc820702d40d5848b091a2aec5708a770872070456b8fab0205070622a80d10c62087c0c781c110f621940b189ee9b6726a40d58021002a0304a1d86570cca1b9405a8db3065a413484686dd145609145364db3944e36cc5334e099a9e38e40d58021002a03047048e491c9a0f743fa4e4da87620b4334802500360084332865f06a209bc6d494e9057a082498b87e108f1392633480250cae0084332801512ba0d449978da9057a1b9c98b4e098356008400a80c1105a195c0108665002a382423a4b81890e42fc24590cf091a2e0456284cf1569391e9e29672935320cc6b689b30cae00843328015279626a44cf8627264a078471249a9a796195c0108665002a06ac06089a9138e382621e87e1057a38224d4c01503564f2c20889bf0cd2009432b86650f661b7472386e5136e26a40ae875f028a5e32081c8330466040a723c619136252ac4dd4e3f8dba569a71cd3af1a9d38a632b80210cca005421d81db1c4b0af43728e09a65e4c5a6fec6df156137ce3348657090e12343ac85aa9bdb08ac22093fe9bd7121c245848d0b22497c937926b0bb62b126f4c48b091a3ba26d9c325016a09148264dad899e29926d4c82d087a5efca004d8fa94e54744b345e9816e17a2549c489091a1d9c3b28a6f1ab62a4a6a7ca99135e0cb45458d4f144235b45478a990de226bc29c84870916363c6d68da91b66257c38586db153e492c6f48627031137a654589af0042121c00a8a03018602dc8404db38a720344430891501fe529c05b84cf1bd2280a6d6c53901a236b46d980ff043e280ca508a9f0e0a37a654a8dcf8c3a34fa6d9c53901a213dc28794a70f4660126d6c6f110b22184487895f294e13d43854d8f90461adc54d4d4f9ada2a3c54c89af0666363c6d68d4f15322a7c40f8539090e122c3998a8b0db640c4819980509ee257c43080fc9a9f09cc6a74dad891612346d68a950f4a186c2f84dad935e09cc6a78a99066635b4547853901a23694a53891710c604046d4c22313a93696012801b004200546cec4cf150d363e139940e9adb1bfc244848b01ce14c26b5c20d040e079a6a7c9af13aa01d45104d498ee65ea269fc19d0be51bbe244848b0dde1bc42988ab48fdb122424580cf01a21fb269ed305289128fe27b8aa48fdb2ad43f68a3e9a5f0f743ba83a7040e432267bc73520c13366b5e972a998710c41f94c4587e631146b64cb187aa0f4460d4caf99f60cac6734cada26246b41be92c2995708bc8644c8d8e4615aa01ac03520ae00dc8d84035806a00f485b4c7f84625f0a63ac3c507663362639c6c10d862062621ccc5132603ac46d4bc397860ccc1988af0987f1c7c3af4c3b85fa548cb054c37a7d219bc363930e978b5ddc5e2814517e90cbe1978bd8986b06641148219022a02f49964c2f8eea5642616c6c10d8e528a60ac1dd2d112ffe6e98be317fd3046329961e980b4a2c2388818980313d494f4bffa68e0c1a5f8c82f29652f9e1b8858b123d0cbe57e832f182d2f0e5738bcd066a2f625e0c71f0ad52efe3a4874f0cdd2e8e21b8dce973320b47554b93a27a161489c4b818ae6435a5b4c2bb056e1b3c2054b658a0600dc24a4745a89e1d12594c7532f75278e2d396dc93031b1c4c049e1ad1603224d6c71f0abd26360598c10930b15dc7494981ac160ae4050830a92b35a2cbeb491f8cfa58da48dc7db2bc124063ed8d6a91fb499c2c4924c91b7037418545c58ee61712382c5350e092356363966c8f7b1ef49e287069197515c0a448b188224fb460292f8915f104445782d52d5522be4c6918905c24232456c77f2efd22ae91483652229229e02b88a68df71beca0a44858aee1212453c27f2bdd1e5e2cc87968bd71b342f584e68a4739f448040a38146148c27148a38c3a05623fbc5b724fd1e6e2f597c48c9b09bc9fd8065261d154e28985d909c112160bf811f090a00cc02c85b70aa6193432484a9120a21c4428800b028e02b403c455382fe047c01980590b6e154c495887110a2051c05b80788f2f1c7c3b5c5e70ad51cee1b3837906fa4462384c1632c625ca22f4c18d084a07022e4c65312350fde9f0875887eb079caf281e287e756dc622904718fd0e3e2c79420871b116c22c95d68703179cae1430f8b4a247a17dc81f16d10bde19a853929510bd634386e685db10a404342eb8b665a542d742e98e26047ca2342ab8b460a5e346849e83e713dc2494103889611e207ec0fd03e6040a148c45502c621a2147c0771d0a09f4782428b9042063c3038b6a83e30344ad641bb81a236b428d418989ea23f2088c2451fe502ce61c80b31782062461d823317e210ccaba8bd3048a307c119811115ee0cb40598bc1016a062461d88310a76522c457863d0bf636220c4cc391046044457b832d031202cc5e080b5043e031c60f86df29fe2f9c384895f10c203fc0688c2b0a864cf49c690d4831314cc9d8411182220624153822f016611640f880dd2d5a4c3c0ac8bf1101203ac9cb81bb17a60f9c1458245072a43848bb8b2905130da48c541bb83e208bc0c482a701ba4c3c4048479051210f46049397022230ec61c882301d61bbcb56825117e2257414b8bff273a56a429988cb12b6)))) (q (q (ReplayFast.packedGroup 6 0x133c2a18a8e83ef04445018dcf152a2a2c301822d0f661224245863f10122a6439985290db64b8c54792f10a2a4baa088ca8b020628dc244848b091a04442128a7f1f5610fc5478a991c0a07dc4d7443f952a2a2c3078103146e133c9ef89371226544429a8a9882232a2c54c8103146e12242458e05135e044454781f78a8e3242088c103146e38144d786f3103e183c245848d0c6252ac54a8fab14fe07dc4bf95b115265bb454d4103820604442d88a5b0206044421f85b1091a122c2fe8fab152a280c54f84371ada2a3c012801b0042005454c94ab150d17f60888103087e16c45018a9f086e195c0108665002a111c99782bd0dca5ec49f945b1af625e9221fd4dd02050a4e30d8de8838354e44ea41118206044421f8a9f038235b4547822901ba195c0108665002a122c2468a990dca1bc440f86dd0b620984b5688db29d2204c7d58a9514b64cbc14984350bfa17ecaa583fb03c2261c1d2811512b60f7c29980eb2ce516c60818111087e2a7c54c86dd1ada2a3c32b86650dca122c24697d50b623eac54a8a8b099e49722d8d7d5153e2a6440f86f114fe108c54585352ce64f1c4ab8a9512a634fc2fd8e3e887f195c33286e71ada040c0888a8f0916188454a8a8b099e070406e802115321b7c336925d087e5f5413094e88383070408181111ada2a3c32b8665153216c454586e70dbe19b62458621152a2a2c267925d2572122c32b82db05aa433c9ed91c08b63040c0888a990382195c3328a9f0dca040c0888d6d151e1b74245848d0b62108c53f8fab152a1c1454545b1820604446b68a8f00421994245848d257219b415e94a3101e3aec2d8466d9ada040c0888a8f004a006c0108015091612347d58d9d152917f601086650916123446c85fd235a4ae4160866d241517f6245848d05aa108c8e085fd14fd236601086650916123497b925d0cdb0af42fecfab0b63369454a41c18206044406e801b0cae0084332865f03822884137943b29d22a64bea843f153e1b9452d86dd066709148c441c1820604440108665091612340e082bd1f5610fc54a810302222a7c6b68a8f0452037432b866515321b9436e829303c25492149c48b2d522a2a0e0c10301ba19a401294a3060a203c14981c103365902149c2290cae19940f0810f05263bb498b41c18206044453f848b091a528c4078ebb152a03741828251101210445378d6d151e296c222876d11b2237446488df2b522a6c0e0875115222a2c2fe94de8383195c33286e70fc5044611480dd0cd2009432b80210cca121c24693c1022234fcac081c106a219b44fd9575057a1d64a51880901d6512471483328383044469f93c10cd2195c0108665090e12344ae8cab0eb2070421d82bd294638a407583338b62608c6f541c181ba0084ac082290036199432f847908e6202475794a313f60af2088c11112ba08a406e801b0042199432f95810382528c15e843b13f63abc23941c18452204c404880f2d9e51241cd81cf26c5044606e8669004a0084332865f06a256044fd82bd29462024b6794492c9a07840f641039ada353c71c89a9020604444fa81c114be299c29c8a1b14320ccc511895f14ce297c37896730c4e29b2511c53901a22454a53861d1b5a297250dc9a90382299c11586690cae19949e0957514da1d64372832d0dba49c4312982293f710ec69e41c1935235b433486570042005430e86250c4e1d7c39980c503822b2c5528ac70dba02e45c041c18e66121c24581c115c22ab439e86e125d907060e08487091a4b7a4fac9a9142235b4504853913f619a41c3802506a2006c32b865f002a286c999826f13ea0ccc1d88a2323a648cc8bc84c91681288e4fa8657002a4ccc4fd80250cbe2724a07815500ea4e547854a1b8cd2009432b8487002a1234a3983e1142627240aa85d11416188c94649cb9046272a088c1031a9e044471c49cb81a214e437883332809044632b80210cca00540888a1b1392288c4e581e108763892513c39d04dd272e3348657002a4cbc4e8895d07ba27cc4e789cb13e21d6421a8735048a46ba511c6570cca1b9432b8015265e008433293f103c210ec15e931694375f7c088c9a90222289c511940f145229541ee8a1a94ab195c00a9333004a37b44fd815513ea01d41e48fe91fee0ddc1be90250fbe40aa514d3c11425289e0888489091a286c6ad93c11c11286e9e089fc822326a43348657002a4cbc52a81110f061d645138735143625744fe8435145249241968a769453195c010866503c210ec15e86eb262d286e1e687830cae0054997940f1452286c1f38075048a3fda514c489091a356c51480751bf928a639a8657002a4cbc3348025200210d4122902f13ea077c21d83531e15289e244848d14f6356c724411194aa195c00a932f1352288ca07811114f628ac571824500ea0f241ee8ff6944725744fe8a79143b08acaba411194aa26a42fd8d6d281e044403a9417144627d450d83f9086a10ecbbc8a27143a14e440f86f11c8e38fa088c657002a4cbc0108665022227d45148a1b07f2078421d86e51c9a289a088c657002a4cbc192811094ab195c00a932f135200843328489091a27ec5368a551ab62574531940f143201d42e7808707f2078421d86e514ce393615e86dd1e1939262e78ad49c13173c50641039a9e38e470481029bfb) (q (ReplayFast.packedGroup 6 0x280c3128a049407174455249fdaf52201c244848d0b86081c3b18d5b1a9226a40b089ab0722231447088cd041a122c40685f90426204c4fe8489091614c4012801b004200544ed8aab154208740c787c12c0228ea1c1c623070527f6bd48807091212342e182070c8214cc3b18d5b1a9226a40b089ab0722231447088cd122a237c109848b102614c4106880d0bf217ec4fe89eb13e627444ef49fd8912122c298848d0bf208743e089fd140659bc9e5811094072b04a888ada93fb294c51e8a4713a3133c9ef49ab89121234bd488071a92356c4e88a790ba229cca4493830c4629dc4d589fd14e229ec7b98e05020628c24d4c3ad14051f06081842d1ab10e0e244848d0b86084c24597a9102614c4106880d0bf2081c0b088071ab6009400d8021002a0e0c38489eb13a2277c22a94a10c8252244f789c913b614cc4ce86f1031e133c10f80d128f51c26244848d0b86084c24597a9102614c4106880d0bf2201c6a48025002a174456c8abd294252240ab8a13155e27040a080b7099e40fa1c1c489091a170c106848b2f5220342fc8213100e35246ad8a731592279456284550c5a5284a448a0b136e08740c787ed0e11064e2fd84870912122c246841114b6064c1c18d5b2f52170c6a4880d041a273c2fc87c10fbe16bc5398ac913ca2b14b9488cd11065284505818f2a991f063348657090e12343ac85af14e62b244f28ac51596608cb948799103a1f044a988c68707296c1c189e514ca296c1c18a5f1592064cb7689b7044619a432b875f159626a4243848b154a299c5058bf11b9e150c5628ac70e662ad436d8cd9099e4bb41be914294cf2b2c2fd848b091a06ac09f95450c563eac5404a6594b60e0c52f8ac91586064c4d48489091a2794a5096ed14162a944db813f016e41042db903c94c31dd43ca4a5f94b60e0c56185cf13c928de13c827520250e0e0128015146e0e0a0dfc48b091a50b40df8a831f562b320dfc221031e06fa1c1c3830cd2195c6e687df14ab1e443ac4a298f3220843e04989827e43c2375ca1515aa04fc5154383832619a432b86650cbe0e0c4c489e70cd200941a983fb0912297c3ef8a290dd6298452a82cb213e0dc481e4a55a3fa0dc487d46eb8cae199424685b714aa299482d916f05a61bac8e24a65891a0dc482082cb21f9297e334802506a60fec2468a5f14ca16dc86c91c70596485a532c489218e46ec165921094bf122452f8a6106e6427c16591fc94c312248b49055058a45fa52fc6570cca12342db8a5506e6416c8b782d31dda471252ac48d233a429416591fe9313064c244848d14be29543fb85a714c20dcc4c44a618912123494485b72509297e1c186690cae199432f89e694ab12242468a2b0fee0dc44c4d2750b6e49e23fbc489091a464c2db91908707064c3348657139e373439787df0eb22954ac589cf07061fdc4c48a2b8912123488e85b7223526262458181027e26221c1c9cf1b9a19a43ef872f0bf60094245848d06a63eac1c1813f141e298450a4383939e373433486570fbe1d64397848709160e0c55886b70e6628ac1e490a08707104452f955d078a0e0a52ac1930bf619a4012848b091a29541a88353185e3eac56a8acd14c31e64be68a5fa8e6044252ac19314aa562c5064a55804a00540d5813f02aa445c1e486b71449064e0c989cf83be27d24c4d09124ee13dc50247f7890e122424687f72501178e142891e8327064c52d8a5488d3173c56441f3865202d45b5419394b610442fd8669004a195c245848d0e5e1f7c514875914da297c1a883531f560fec532879903260eb41ee89cf022220841128468832735245318489032616dc2f1919903e6439a2f1cd4914c616dc24485e3213e07cc81e45e389120b2c17286e9241d064e246848b1f562994208848703264a6489b81f38302273a0c9ca6d0f3217ec245848d14ce4f945308989233a416c8de90e911be060401b81f30bc623e40c98dd494c3195c332848d14c241d437282cd21ad298632b8665091a0b2c17286e52429297e3348657090e122c24687591a92298c53085b72502425c52f928694c3121c244848b250649fc84a8a5f89ee297252dc56f004a121c00a848d14b658b46a34a5b8ade19a432b95f6949700f433e8a4a94ab37345304a4b89e634d4aec4a3783be0552514c5a71351288e33e96e694431dd41d24a1b8a2a2d9448384d89433066c20345578c5e18b42ab4a0388ee2a5a4fdccc3188927d6012801502a9275633486570eb2562c3af49af827e276a4d4c025002a58b24bfc10305752376418847491b319d4b79466d86ce4fba31fc10314751886012801b004200544ed45fd8de61bc451d8d6d154116e69b584968b635b1403e443f901a20143ca41c18d2a49ca088c1c10222537454f41c182222a7c0e08021002a528406141c1935e044454f81c10b62189c21f45b18206292c243848b0b6107060888a9f05262a540818a4b091612340e090850bb642222d8cf1b151507060e081031496422a0e0c111153e0a4c54a810314962a6451b89af019e17ec31386231516280c548853b043e063c07f885b10fa070221fca8b016e280a0fbc5b90bc504460888a0303ee189454587b315321ccc36d8a910f6619a432b8487091a1d7c96f41f795161ecc0fb8a990e661b6c0888a031b9e2a54301848b25d6) (ReplayFast.packedGroup 6 0x14c4106880d0bf22b1455a8ac70e0a2b2a06bc7330cd2195c243848d0ade17443ab8ae30c422b7201ad4a10c4627240698a0a801706fcbd48807091212342e182070c8214cc409848b042614c4106880d0bf226ac22a816101ae0cdc0d58035043a034c0058623158a2ad4563818f099e1bbca3d948901a226da005c1bf0356035c19b803501a65ea44038489091a170c1038641041a122c40685f902c226ac6a48d5b0bf608e40058adb15ae52244dd81039c0a3dcc0818a4684731224bd48813091612342e182130a62201c55d8ac1291203564d98e051ee6040c51e400b843a14cc22a85490015034e244848d0b86083424597a9101a17e42b787090c5500d60d584892f52204c245848d0b86084c298820d101a17e44d584550ec635242fd8025090e00544f889eb13be27bc41186f1129a274c2058411295627cc31187df13ca055c6a3400b890e122c2678035031e18b423e800b126e24ec48988eb10d2543c06889a7138226f43e0400b831e08e44b385e10ff2048c799947b1256034c06a800a8707272431289e483df2b243128a12837f06fc56181ef141a528456a8aa9090e1234568873312fd07be0df8ac30cd2195c332865f13ce174456996ed1372080c2a18aa915a22ae429c8383043e02dc0f74383866a0c8437541ef8de2034417d80ff15aa2164149890f159a133ca5341bf837e07bc1c18ad315aa207420885fb0c4a18645068aa9159a1e640c785471372087c05b84b30e6a298a2a3caa915aa121c2458ad10e6652ac85c854715710e0e0df81ef15aa1044312882f0c3228345548989159907be243848d0fbe273c2d741bf870606fc3128a0d01ae0cdc55487b315a619a432b84870916298c3ac84370e6a424c95884f7257506fe3128a0d0bf607bc08881bf0707188c56a41bf8cd2195c332865f0862298c4f3813f2aba54cc0df41ef8c4a283433480250cae199432f801508c220c408189e71486188c56a838303de081423b83e107ba298c0aa8a25287229d421b813f04a643ca1c1c81f15a107be3128a0d08c2188c56a81031486035c19b85fb0042199415d8439080e452c4f68a8281af07bc06b8383141a1fde31294a10cd2195c561875f15aa121c2468ad10e662aa4310c6db25bd0e0e06b81ef070606cc31094a1139118861c181b313e60e0c243848b0c42172c5058dcf158a2a9439990b9118a150c4664621870606cc31083830cd2195c4ea8ac90eae1fdc4d7978f145527561c181b3139226a65f88dcf090e12342a18733118a23345628ad712ff1b6c4ea92de919b121c24684cf156a2aec2a686db21ae13dc96b48c5890e122c24681930db6456c865850f2595064e244848b091a064a0d9c489091612342e685cf14162b246e78bf129422b14552854315962b1c39981b315690e0e244848b091a18943118619140a283c50a89c90b9e284cb7682030a8628443998a0903671b6c2678193a5ce16dc97040d781ae06cc4668193070617962e7862081af06cc46685cf0b96035c4bf8a5d016e279431189f3133a10c4a4488330221035e2148437020604449d885330a92150c4f28623156217ec311861914a6271c5608adb043e063c06b43838706179427b88c4919b06cc0f786690cae199432f88cd15aa188c56185d113cd2336243848b0f662aa446689b90e66152485c48cd95a238147b986eb8206290a0d9c1ef032606cc569882f0dd62b0c311861915522b5456688cd1313262455c94ab15a126266b69749148626e47028ad0919b10dc53146eb835619a4012801b0cae199432f80150ade1bac21681030222290c9e783e107ba279c0ab8a2504de298c53a835113111bae2b78025090e00544d489fd02ba449a0d9c193119a1bac0d9842d022128ae243848b091a4ba427b92d8935f121c24485730aea16dc96347f7890e123454690bb0aea43020d9c1ab0cd2009400a93cf036605743fb835107ba27c42e68ac88fef28ac1bb87f6836706cc04346eb919a06ac0f781930c4610b40818111279e20cc37581b3155e293c9dc8add1c0a27020d9c1ab0cd2009400a83dd02aa0d4451581b312fd1bae3348025002a2b8c1ee89f314da05541a886ea919b064c012801b004200541c185e5118a13dc51d88cd0b4e29744d78489091a28c251dc1ab118a27f451f8382946344a42db912c93fb009400a848d0ade26a42b9815d225926a6243848d0aee162c956497f80421994246897f0b6e416c21682c902060aec83a497f804219942449055059210b44bf9070926b4b2c2db92c4919b121c24685af035627d2462c4870912123495685b725511796244848d215a16dc85845bbabe25b5a101c4870912132c35b940e83ef18b41018889129624d40fb43838912122c24692b30b6e4ada06bc4cf08ae544437a80d7122251ec49a85bb0bc107be0c98489091a356cbd485c31a92201c10389a913fa3524244848d0b86084c24597a9102614c455e820d101a17e456c876302c226ac1c888c511c2233448a88df040e201c2fd8641070614cc5718aaf2a221e642678a4f0bca040c0f7948908c22084b69846c93fb064cbd48763091212346ad8d49100e170c10389a902c226ac1c888c908aa084c24588130a62083440685f9004a00541c189fd146218ac0ad81e2946318945078a09142a18b43cc881d12921bc45084a038c42))) (q (ReplayFast.packedGroup 6 0x487201ac201145e273401a83b3145900d601a8a172b062694524832d07c20804517801f14660904a978a2c806b0804517801f146600d40618a2c806b09541398035145909561398201145e007c5198a2d07ce030a100c9cd048208f44568a4104020f742e78a4c8403090411e83a50746201c10040c38672030a011c01f146628b420e841f004629420d3c22300ea061a009ca2d0026294439a8a4d034e0f8401a41a7945a004c5288735149a007c519824104761964333823d144228bc19c8a490dca1b7493d83732329030e120823b076209148c64035942e091400f8a33048208ec1ee8a2f067245dc1938a488027004c011d3c113ed004e51689cd03561cbc1208023047608fc009813f02aa030c01a90e1058a368c81a4035847e0904397823b01860d9c1609102803f090411f803513ee28b400f813f1399007e120823f006a11a4a158407040a083c204880508ee09545288669047a083440683ab145e27dc5168437034e2914303801e84ab11640099348803f28b44cd866b048208ec32c801f047a004c89791332232439487985eb0eb20aac19e833b147244ac1f0912709a2134c50b803d0cfa0952334c9f7145a10dc12080230476004c4e68155027e1cec8724469848208fc01a843d047608fc6d187d3262d069e0d384688ccb1be4186465f845a18940f246578f8e1fbc3e2463f8282050c637462188763ca22fec69f0536502a2fcc00b2fe917ce20584070d9e59222f4c6f1065d17965fa86dd17f117860ee85b1813e53322a3c03b2822125a259c8211fce119a246c48d2636496c275924e891b496493184f32499122ea358990891310ac65144878b1215d496a447d8b0a160c2b892d8836f06dca1a4425884a35f2234c241047e1ec42074453a10a492c287925c870759fc232432f904e3fd217bcbc3065d0a4e29d853515e908e633f86e284072d0459e41f788a2063c63141ef8eea0ea20dfc0b5206d06ce21d966a832700c42d84157a4da062492d4111901a1f9a081d2ed21a24b4427e90c081af20e403e40d5905a5b3a069c4332ea5030e86f90f706ce440201ac43b14310056bb78014804b479c8bc82cd247100861e483d5010d00568f39179059641f2005c489091a00542e1820700165ea4403863c80371bc417b4015801619a432b86650cbe006c4f38015294256246f98ad30ba22b0a00ac00b004a121c00a848d203a006c50686650cbe195c33489e7001600942438015091a2b0c0ab8141228e44e42b891368037002c0128015006a030c9808157275e20bcb7697e9022218f431c967f08a2081410485330be6006c2e6816514162b1c56289b7156a1bbc3f68aa5031e36ea00dc0250036008400a89eb13ca277c06b89da818700d40058487091a030c4f885cb01a62792061c00b090e123406180d393ea16b201ac00b006a52846f980c313ca172c4f840c38b9a11a201ad5890017034c0f781930016008400a80d5018606ac01a40d5890e12242a481f70995034e0058021002a20bc06a862501a5035606a81ef0326002c01080152dda030c0d581dd1b9e52845f881b30a8627943998487091a06e408180d715b61b6c56b40d7891612342a684cf01ae162c89f40d5801619a432b8487091a080c0df81dd0c4a528406a8aa4837f20bc0df800a84072abc0f785e5032507be00586690cae121c2468d4903de077431294a10eae351c11c8aa483ef02343fa41efaf62002a0dfc021002a034a0c9c00b004200543fb80c881a75224061400b8016195c00a932e8017034c005410395821b6c55d40d7890e1224245848d126903563af8d4681a7035c06985fb2dda080c2998543037e05940f786250c46186439980d51562281455689b130222aac550881f0f32063c2fe80d103ee114422b863e81ab040c5048abb01aa2b02081c103137626fc4e384cf0db6064a081c103099e064c14980b714221b6c50a42938912122c24690c30b6e432a081ca0f15b6040c56b41ef82ca173431785fb091612345528ac7036626dc55a821f016e034437881ef158a3eac1498a811596114c0c694c30bd107be0c784cf1d8a51ea0dfc0d701a65bb41018543004a006c0108015091612344ce89db13be06fc4f281ef29420a4c4e489eb016e153426790ca83df279400d8015004a00844ed89ef0b6a121c24689f30e6626a436d8157037106fe00d8015004a00844ed89ef091618943118619139227cc39989eb016e1b6cb8140d7804a006c0108487002a122c2e585cf13ca188c30c89f313b627ac39989ef21721b6c2a18193099e277a069c9f10b9a2b24311861915b22abc571848709161ccc56e90b90db6150c0c984cf157900d601a89f10b9a07ba01ac5cb0b9e0e0a005c1bf1a92002c01a8a03155d00d60d58035004a006c010801513b626ac10e84892f52204c245848d0b86084c298820d101a17e422a88071a922abc5558aa1156218b40c7881d0f32522455689b10bfa0344b7d4035804a006c01080150c46276c0698aa4801706fc6a486690cae121c246800b006a1ccc06b89c913de27cc31286db13ca1d5c96f40d7af52201c244848d0b86081c32085331026122c1098531041a20342fc89ab08aa1d8c6a480d7291208e49c18a0f1412284450a899f0c5a133c40f86f10f3203444a58915294d08e624497a91026122c24685c30426) (q (ReplayFast.packedGroup 6 0x2adc93e4aa58cfa5982551c68d2fd52a869618cad0b2a247a54fc67928b52a762ca8a9d226124e62ca893927b25a5a54ec57d0b1e4afcad192c09537169cadc4a9980824d2254bd689159e031a54ac4e509c61b342fa4a93821a2732548c21903324d22371c6e3030a05fc87146e39fee06047f1401f844210a400f86e2951f071c9a440f38a2a01640798540951b1e149f74a8b806e4fba543c061053652da327c6950c9d1d1638987449507263461e841918112a060bf8a5a94ff195435c4a7d805e09e4acc4a5b8cf2296a53dc851030529e633184e894ef19743ae4a758b4a5b72539d645149d29c60179577275629b2537c06114cd29b6017805704f201f2533c2991e2529963c883ea94c75a649d5818294bf2bec0a18b3e94bb0034a5e4a5b86d2512a52cc02f050a158252bc7b30e7d093634282950499295601d953711d912d634e84b494a716dc52796051e65292e33e83711495294633e8359149505560208154919700ec4654a4f8b6e4dea526c67b06ce5b42525d74d29ca288a524ca230cfa5394ba64a4781a21bc436e9610948b19e4a26974c94872afc6f28c0d079a35ba520c6630caa1b9a51fc6890dcd28f60068efc91af1bfc22f88d688ef0f4423b4a3b831e18b40689355134128e629a94c6946b003c9fc4a33807e2fda0e2c8210c1e02dc0e249fb8d0a27ea518c29f27ad1a463489506945f0dd40be82e88e8b19f401e857d0e891dde3bb81710b8528b634087912cb528ae2889250944b1dcc3ca4a1f8f32181c25946ef831e1bba50dd22324ce0d9c8c14a19a09a41ec1b3908e942f48ec8bc83672435285610f80b528f1284e09f903694231e44add4a0fa22a440c1b390e0941b1a1cbe84a0b8d021d7a033c06b00cd282635886ab0cdd28163039022940702dc6c447bf903e1cd41e387bf1b424c1a500c0b50652532a3b6c0a90da20aea257c4af0ed927fe207821905fa518a4fec8210dc210bcbaa49fb853e09324fcc6810b421c7c3c8875c93ef1684ade47778b82546c3bb835093eb1a249c5414b8002001c0a549f3807a0a149bb8a228137026c5ab49f1a64e3eaa4f7c81f0db6552a4f6c6190c7a081c076459f809e04b42cf815a83835bbc0e049eb8e3e16749fe49e78d3e08f434086a58f1e4d4cc0786cf0cdd060e01695fe81eb03d40c1807e8d431a8435244ab8d2a016c17984ab26763c5a005c00b186d27960058c3493bf002c5df49db801653b24c5c00b13151ea600587a8834b002c0d249d580165f5a3b8c00b0ee1066600581988edf002c3b749d380163d420d1c00b034527460059674939f002cac649cd80164e1a4e4c00b27d1271e0058d329383002c96d497d801625f24dfc00b276526f600593508f43002c3d049bb80164d0a4dcc00b26591bb600586ec804f002c013466f801619ba32bc4312cde368432b49b78c3a4eba4d9cb452e8526c64d882c120e526c68b682c520b126a64d4931492b3002c0448959022926be17f931893570b5c16c90be93530b5c16c90dc85130a248bb49a7806e124a4d2c21110310c8640f8320890f161424345798af2292a4d0c60313a1267e33a8a1a933b11844fd428b88620a2a4cdc275168114fe27b853e93130cd4c01470997361c224bfd69d01850a3eb41828e871f19e41c7494d844e4f724a5ca1f002524de04e928a8087010c779493580863d8a495c0431f3923360218e9e918b010c7e2483980863ce23fbc0431ef11fd60218f848fdb010c7a647e780863c723e9c0431d911f1e0218fc68f8b010c7dc47c180863f0a3abc0431f5d1cee00582f1002650f2399c6072f210c8619092ce838b08940e247098d962682209c413208d1b8e11097d28cb30ee4ad7427f840645548bc827f1fe5108e335865914a90ceea9091828187030c19d441ba0d20b24826423b80ea03e2061c0c304764f0420d44218a7602e436f941e8837106c120823f047650ac210842714ad108620a841b848208fc11d942b14fa106c52c431190565402061c241047e08eca1584211b46030a11dc01304760aa4211823f0fa61c24905423b8dc64f2c009823b047e29f418887d325ed1c2611f823b0846004c154916505b21b5497b46e38dc6090411f84070336368a371c0c308471b8c9e58241047e10bc21c842314322802377c6072a991bae0218f948dc7196433386e515be004c11d823f062a4bda334c279202d1086210841b086627fa210ca57084227e2269d8090885134606897f888ef4c8ca48930688472a742118a7c88d32014a42401b844e006a1d2c3cf2ff50bee25e85c6806b14ec17d40138026008ebd3823f2b56008c6e2823b006a4c5a19ec4cf1b1d008e4049485047608fc31387d30749004e00986670cb21b9c19e4013802628e452486df146a0cac33386590dce008c120823b1b46076c8899189244e0d94516441f8cce1964373823b047e0e96c169316867b08ec551402380460cee11d823f006a4bdc19d82c116c10cee11d823f2fb646b2061c23b047e030c1008255a0a20b148b2420185820b5c83740c3847608fcaa840358cb2199c3734023802628d42138a2c803f21f44718464802728b40618201145e273401a8a4d0782008c009801f14660ce4258972914a2231c22088c113ee04fcb3c40c3840228bc011801f1466090411d823f145a0ce48c791f90582) (ReplayFast.packedGroup 6 0x1ec4238851106e23e49bd8a4f2d4216d48e291cb026a16649fe48ab9ffe457c02b80c3238631045aa85f3115646d402584b9237232fcb0a8027120a04ac428818321d52c1617981a3235a0b1c8b2876d234a2c1426191a109ea2bea582c1a305e646b416391650eda46948d384ef15f50bce0d18aeb198a1ad41328083053209cc074827b2a9e0bcc1618ff122a6015c58284c30dd208d49c68afb006245ac279807b22e221443ed88f92d4245d2582c1a3198a1ad4132954f05e60b0c5828b57168a459a5abd54f271a45ac2758afbae6a0cac18a8d3a85e7068c57586b504ca553c041829904e603a413d8ff922b2459402b82f315f6130c25e8235234600c4b254afba34e2bec8d08b459b2636fc3744afb80ae00c403d884710a2227447c825b0c8625b4275938d23490996132825495d74f2c22748ab81ee22aa54ec04b2d6d22ae01884eb00f65b1c428867911f2472c249856f2b7509ee0d1808305462a7416182dd115609ec11793bf08f21e4c3ff8a072f0d2a7604182a3034622ac13d822f277e11e43c98a070ffe5aac8d696492fb509ee13d88ab81060a8cb654843a35a0b1c04591648a635adc8b9447fa35a0b1cb5b916487af469428a91a284ab095416182db209508d68d082c322cd068e16c82c105aa020c1eb853115f609cc15183e105321ad40d184c3097a2bac95792b5241640b48f1867d00b21a54b248663046a03a49df963d0eb21624961423585820b6416a920b2c921aec4d9823525862dec60842358cfa11fc11a8a9d2d42247c42188ee83472bec0418299054609cc1eb853105b20b54455876d2a9e4ae495e902d23c600bc07b81a291570b0416a8b05201e03dc4554afb81060f5c298845915f65ee4b24865b0ca61b3cbcf4afb81060f5c16c82c105aa482cb65822f277e11e4abc8793286514c616b82d905aa080485995170d8e19fc00e82b92b3a14c49df96ca8a630f841ed80eb0a612bae23d88d3aed2031a298c459105a2b046d4447ba77e1ba208ac22f02290f5e16c82c105aa020c23d8cc504e60a8c14c86b50d6e130c25e844f01d20f5c298954f2c9240b4957866323ca19f4b1e856f0b121d749614531a416403c8e792031482015c33e963d0ade16243ae920c87af0b5c16c82d507ae080223dc2d905aa020c298847b198a09cc14c844f01d222ac3b6954f257240b495e91e3005e068e02b807b108e214441b88f92c2a4ad425c81a3255d22ae16c82c105aa482c582900f239e00bc02b807b108e214441b88f91156480c9c684b9240e585490248abad3e13ac9c692068a6311ec089844e88f70a8c13d8b1e834713acb4f408b807e5ada041c0830116068c29842659db25aaa0d1c08b123209ea041c08b1232099404188ab05b20b5c13d81a30d6a0f5caa782d908f640b21ebced92165068e0d1808a84f70234662408b84ca020c45596cb04f6022c7fc86b50d6e113c9f898332b3a5aac8d69649013a198ca6690e502fa1d642f28375235d022e13d96cb04ca022c35a844f27e260cc9a6959d2d5509eeb65826501060b6416b86b5089e4fc4c19959d018e42ca132c26504f602341eb853181063fe448c8b45115509ee1eb808322ca0b1413d905087af020c160826511560f5c046900f08f724645a243d784f60802041c47b07ae246416182d5010622ac0468b451fe111ee0d183d785b60b0c16a8083209609ee22793f1018d020ea86808304cb5b2c0d1c9191989020e457809d056e592432d97b911560b5416e827b0eda118c35b847b01d2246404182a51ffe068c006804704e243ac1c3836d02fa0f5c469884f00fd068e16e82d5238222bc23181a301b6099403680690a6246e4575955b01912bae08691c30a2a37c46d883c1181d068e061802704e2067c1a385f28107027415b9649018600fc04181a315d617ca23dc8af013a5acc23d4aeb856a358a23dc47b115e027415b96490cb60b7416a8f251156030c1528fff15d62bec0be90eb299a011c0e385f326060ad443f4aeb915e027416e82d51e4a118c103820926c243ac1b6979c88f722bc04e82dd05aa22ac9f894cd08f643ac7ff836d02fa2bac1898bde968b0614ba8427b84f60a1c8af8a871ffd22ae45582d505860b7416d9163233e553c8274b418256009a455d19705820b6416b91fb2522553c84d47bb8f6a1eec924428991560a2259ec68d0b3a30fa572cb3d16822bac0a28ae4968305040a18b06967b2bdc5a8813f16252bd63d087e295c70dc41ba918a95c30dc48c142b5868e0ad40134adfa3164c4c9384adda95e523c93245f5a0ba55948c341a5834a17d256dc7cd0d352b668c1908705c24902484c329065a35e2435c11f121216dcb33886a95af04bc0bc48ab86fa22aa56ad1ed24ad2b4e8c391f3059a49b2568d43f15912b3691b81b520f92b2e33d80391f3d2b26ab79238958f1b1cbc14ac5a33648cc13a91e0958709ec140915c8677484c19d49b1a99e02ac4d89183059647c2560c72506a12afe3d281a8957b0ddc1bc9114957745e41b690e0957305f414392f4956f18ec31c82072b412ad61dc83d31b792ac6b439560955f420492684f124952ab6964947524ba13ac9284aab87f64dfa554c82b29c11cae107939f26161bdc2974137826e1cac73d4a6fa35a2aa41b28a6f24f92aa601d849711de04642fe8387072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d664f842d1bc506561008083032a012c06280c72d1620243a99383093d06561eb82d5040201b4041845f018e06ac0ca853104c612f411a8329065a0c941a582ff2d6e00a427482dd1ffe46d48dc858b02fe14b4b1286710cf221348e5886d13ce0524a12836d0532467a274cff9235a468433a852c846b0f5c04182010a6212f40ca8263018e06ac16a806d08be13a411a82ff2d6e00a42a082dd1ffe46d48dc858b02fe016403c884d10a221b447c81492d425a641b691cb0ce2467c4f38547853250922a0d1ad23421b7c27a86e10a1646945d99677235514c6063804703ba0314b458809290914b62c5817f2d32151c47c800714f50d2e10080c700da020c0c593cb077637bc6f193a11c06133c8d282c322d508d61318201018e01b4041818b046a4f2c1dd847f27423504312858b16ed098e03690eb05ba43920cac201018e020c06188d30dd2065452089932d16098c062804706960bf433f800a86974c3c1078209069511fe5c4832b16e90f5e1008083018e0f5c02580c52d16202407594490d6e264a1ebc201018e0f5c16a806d0106117c23f82c305ba470c8b98fff236a027417e96b701ee2bac00690eb09d213ac27f91c123921b449fa938f26165a542f5861f238a102c2bf8a6727e22dda274cb8906560c9c5ba8b2705324fc223fc201018e0f5c03691a7235a11fc28091a088ff01b416a8ff90106117c10083d7235a0b1c8b282fd15d6439404e91a701ee468433a8ab9232e0a649a5899304565124aad88310ffe0af223dc17f11da4eac03f43d7aa1a080404181952d1603140418201032a4c3c104820f008e031c374834b8c4e079a16ac3d705ba0b0c100803f00da0b54085852d0a610b56100803f0106030c16a96db08f60374042977d004e067c1a5447b8402020c16a90488697030cbbe830b101e1d4c205834b13910b561eb82dd040200fc036808308be030c030847f01ba042404684c12aaa0b5404e847b004e470c8dc813509d2470428a854106560c9c9e58ce88a8334141918def277e364421a8e5288ff080401f96b705ab0f5c16e82c300da0b548b943d780da0f5c100810b007e11fc296c10b03450f5e100806d0a5a46b41639165013a00fc04180c307ae150406e8109010a5df41858027033e203c3d8454180da0804296884287af0804036852d235a0b1c8b2809d234e1c0c01f808308be030c03082fd004e13042fe8b612aaa468ca8d89b902124ef409a953123520f5cb3444e9813a1b449fa89f109d114b603691a70402020c17884c709824684aaa91a32c5246941eb84eb0a5a0b548ac452dac2a241447f8845123a3c5c19283270a810b5633f8201007e1a7c14d86b92dda36da12ac07b2d8e211c3218ea6840301b412a950d2d5501b604180c305aa0b0416c82d7040242cc90588d501ba01b48f1830b04ea1d4c29689c88f63274c205452d81ba0c2c407809d2d26478c074852d255e012c26184c716aa045c816840b04521c84b0d92c3195a4de2296c09d23c6374c07482f10cfa00f4296902d00ae5b1c03d884717fe227495c8f1709d64ad425e92bc8a5b042c26092bd256a3c5c44f89032c2a29ba036c08311aa037416c82d50582080490582d72166027403692af0096130c2638b5680db0bfc074845f13aa40b4abe806d0cfa12f495a80592c7a16242c58573258644c495f89e713ed01b64ea957d205a03745aa811704524af433e82ff01ba027453194d50a5a14bc158806d01924e3c02387b12262102c5f38a67252129be9a392b894c703a404e80c9268e011c95c913109d653da4eac67d05fe037404e845f007e018408489d5139a04d489892bf160a15fc1408a6f2521235616c82d50582080490582d72166020c17888d523c609d453184c3255e022c816803d097a4ad478b976b113e213c47b8a6d0b9a55da531d2bd1542478c13a809d0cfa022c816805701ee5b1c2758bff2571235622f82fd16c240b4abe88d509864abc33e84bd256a01640638aeb14c644c246ac2fd05fe2d84abe902d08be4af446a8aa1953a4aba46ac0f711aa027427584ff018e4ae49608aeb0da24e3c9fa930b0bd659dc550861f0816279c340967091ab19f404e824725ea23545758fec96c300fc14d8db696af5e2c08b4b45808e2a4e549809b26052c162bf891f14de0dc49484aa1954244c2575c09d26c2074403489cc91ab0304a668011226232b41b883652522597493e48ab8b2a0df448f447b813a235417f80dd08be030c01f810912b2067c61d89b9025e5c74a00957885e720a43ca4201aa1a080213dc7d1301d080633f8083040230b4373420185aa068c1004265809603120d1c6e901e75284063408395d603a413d81a30106099411793bf08f21e4c17996ab01e60b0c16e8fff22e61db4b24809d056e470433187ff04e60a648af88ab1822015c26191cb236a19e42c4963c81e7068c17996ab01060994575822f08f21e4c074827b1ff246b416391650eda592404e82b7234a198c3ff827305320f6c8ac805701e6130c60591a081e73fe40748b55234e17cc38184ef2642300c87291a1005a12e407991a285e7099423d8aea84cb2bac074827b0346020c662827305321ad435b826505e62c1416182dd1ffe45cc8af8f250eda592404e82b700ae470433188ab098612f4083810d236a46e457d80311a82) (ReplayFast.packedGroup 6 0x3acb4580dd08be03ac1f3830b29460e746024bc398e6542a3d5c7af0f5628225dfc67f16ad2db65b18541177e331256dcadb2865252e04294c08a8351cc5b680dd08be2d8c4a5806d0a8208a405e81cb017e0654b768c428a8315245b68b63129601b45e1803f2246528c40988090ea603ac4e485410f292f0e9cd8b6c832b1a7c981819496db2d8c6624909a7461b440c08b3a91b7076c4ea42df91b60b7c4844b6396c62db45dfc06d173711c4a444b818cf219f4a6991ca9303103c3d5898096f71a04c078758816716bc6a380b296df1df48a74b6da8e62d8a43fc69f10fd2daec0787230b5d2d9663986e6829f05f40a74b63811a1f64b92432b98720cac4c64a978dc60b6448490288fb315240368a97290e07843ec844c96c3204c404879496bb4d9445b4b5798e61b925a3d43f168b0f3455a42b98d9e0ae259dcb3b24020b048cf4b3b85b24cc2313d34d013a10ec15b41d783ae189a59cc03f2dea28ca59bc6872c412c1604c80c884c7005c13142b988060ae218ac4b106270c545b783131a710c56196831516752bee15b82b9001e194c9974aa196722a82575d731065a0c545a34ae9aeee2f1461c4ab9ae160cb418a8ae8956b2cdcb844a9395265c24b85813f18d12a865b183131a6d2a4e19683152e7929ee981826894df20341ff83aa94c72db416c971893a757d410489d2947f04340838218944f152456749d3af2e196c43f406580da274c41687cd08be0c1c98780651381274eabc8b29303d2646032826e8dfb10ec06343bb88be0374b56822f03da0c2437e800d03960eea193c73513510c964e98325064e2bf237cc6f9146a0af20e7c1cf132127de226806c93e320a4c1849d59aa24dd24e9cae7065a2f624e0d40904dd1dde9c087768ef7544c3bd866e9357198c15e49a3a9aa50522adc72d026a156c0bc49818f5e19ba48ec0ef00fd24260c281811fd5236e9f381811fb1235602496b691a71c8c09a93fc913f227c16f9028913f4f9c7ef47b1956a1ec2436cd312285210e81d904509ea40fa3d8c3c11b5d1de60f0934c858b1de4806817f058a3f7a3bec58b0b1a161c96e4779a0720b1487c47038efa1de4337408b81160c1a368d0ff1345189e7a180c502f202622f9c6cd103115063a4844c83730b64b2f8b770ace06e2298c9ab20a513a665d903505be43aa23fc981060d0b0e363866e84c700740bc4255814a582a0f1c7cd0fae2062036c06d03c6057a100c47308ea0824a8241e380da095423f93f109d2078c3429685089e541c13141e389d2095423f93f1040201b434296850d6e541c13181e305b60b0a274c06d09531a149ed447f853e01b20f1c68b03c6118ebdb830a84c75ad4b584255840201b41318685053e1adc48c847308ea03ac10282070412201c402830b07524f6c997800f0022118c5ae825488c75a4c15d840b05bb198c1a84263840201b4342829f0d6e03ac131844f08c60c1c16d8ed905850b6e19196d315fe0f3448442638d6e03ac036829f2d0a1a1410088db266e4f6c9978c832d6a004457d975104c64c4412a8a410dd2358c9fb83530745098e16d876d1db2098a16dc2db05ba3b6416181851fc1118e02493a6865311fc194832d1bc50f5e04e85f3056d0eeea7c96b48403080403641e3841e08247c181e2858f1a9c51342c3858e0b7416d90a884ab095416182db20d90c8e191832b2ec90c8e578832d182d0b56b9f8cae858f426c16f929084c75ae416f90ae84ab426c16291fa846b061497a4201852a057a0cac26f033226e410c4147af6e0c1a041c20f0412079a036c2d50402020c0a396db00da012c06280c901ba0c8a036c2010106051cb6d82d500da065411a80c7018a06ac023826304aa3fe48ac827d09d109561008083028e5b6c11a8195018a011c5ff8f43018e0b54036845f05e20b0c16e9173236a3ffc8af91c1058e083c104830103ce09548e1862527960eec3198b77191a06e212ac27d09d603dc018805704a90b1e18580eb0d6e264cac0972708662c8211ac083028e037418596ed01d506560a380830186290433f86e70d8e27020a3c2d5040201b4041819501ba051c025823508c646b416383d722c9118e100804b0106037416a806d05860b748b983d7813a0324191c2290986045a11acc2d147d051e041819501ba03a416a820100da117c1eb81471ff246b48d082c722ca118c1918545046a4d1c13191a509ea05fc6124323832a03a40a3806d07ae46b48d0846304020b1c8b2809d05aa3fe404180dd273a045c8d382290a0203246f18047064611ec13144638cea01b416a8ff90dbe1c0c19396c7234e016425e91a2828f06542a48146846b04345a24147828e080416e83d700da0b0c8b9809d236a0b54041819501ba2d549ce8117238608a40649561046a011c27584ff238247249fa85eb0816299c8cf86e308c6305a0a3c06d07ae0b748da82d51ffe00c410082c322e60274041819501ba03a422f80c3064e12a40d58229017e045c2a293471526098c25e91b908f6162c0bf8d412c4a0734426930310da009c08d814689530c9c03683d705ba46d416a8fff006208041619173013a020c0ca80e9019235440238263273615149a384bd237211ec2c5817f00b23504b12963d108e190c33c88370952472c2da85b7238a16641c543d7810606541a5cc2d2a15)) (q (ReplayFast.packedGroup 6 0xb3c8b042d780ca106a0bdd5db02f50b560329550858b0194915907d05c245e2160c065115e45ec83f82e5248d08be3b98178837301948f5402580ca00920cacc29180e12c45fe417b80ca3d04aa98eb4828f2abc28184eb210904560329460820730346f285cf1bbd03ae01d90e081c319dcb7f408bac1a022c6da8c0c81171ec4afc406d830206147f2406580da040c045867f01c25b2c4c98115037203ac1ee97b700c903ae0dc80e1020601b4045811513265b2c418939704124c3c4098b290fba1e52070c08b01c203ac14d867f0372051a075c10301c20a8ca39844e81c3022c33f806d0d6e03ac070817b032a0a64183847f087a56720cac0e102f61adc07581b9261e08249cb882d0dd2022a0bdc0e108b21adc075822f011619fc081806d08222ae44d982c502f60eb423883db15422ad418a8a93032a0b5421e8313304e0ce4b9488c711820dfc16082d720d50b560818ab500da022c33f82c513662cdc67b8aea82f701b4081808b0cfe0b1435b89b3157208bc0bd8b452edd05ee0368103011619fc16289b315722ad474083cd02f50b16162959c81c31adc075822f020601b4227832303724c3c18380e1053209844f480152ca605ea162d4f3087a113a117c08b0206605414a8f8303721adc075830715720b7c25482c483735434045417ba01a0b0437140f5814a5b7a045c08b0206107c036817b01ea117c11781b9064a057c98c82d50f1a11bc1ee82db1fb605fc2748309135e0c04b7083270ea6272455393af27625b7425e96f8864f005cac08a5c8613117c602800f002e007497d89da85b7022c08181b9045e0b5459083dd00da11bc3c6817b01ea057c98c832508be17f4b708c7717ee13a4007813f180a5c9c21d86f8837306e4117817b0116040c03683252ee21744b8d82d508de4ebc9d8943709925ce47ed817f09d2169c1938b2085ab51cc11741b98116057a0bdc08b020601b49d181b901ea117c0bd8e8105aa1b44117846f1672298c0bf832485ab01b4081845f013a24dc99f82ff06022e7c4c9417b82f6022c081806d037203d41178831272e0c94104845f002e0274b6d890906124dcc697417b8116040c03680f5064a117c9d1965302f62a5a117c08b0206264a0dcc0eb01164e8c081806d037208bc22c846f167203d4b459653064a0b54531817f0da10b563ff810300da1bf4b36422f81160fac0dcc0eb01164e8c081806d01ea117cb45965302f62a5c192417b928e2ce207ac08b02065b2a045c6b7011603ac16a845f04e601b40dc895d106651cc11993af27620a7c151829926323f6c1858dd3042603849458c050d36130c25e8531006208bc09d89e303be5b742cd89a90ade50dc30c85c30cf25a843c088f911ea1c44428895101ea05ec48e906500f905ee081806d082205ec16d873f06520cb47198dc31ca232f473a845514750ca65d88b1b17162eb4a558b9485b7040c2e782db065a389c65c8d9f161239c216dcb530e6a2ea2117c08b037251cc14f93b102060b5414c84c30a6212f4419845f00da4c64075830b01c24a2c34d8c0504260a8c7ed895d083e13a4029817f0b16276c195855d16d61e020dcc08b01d60b54081841f00da5b4c19181b90ba22ddc1178ad105460a647ed830b02fe082427494370ee21132117c10305b506e6c0a86852d0a08ba045c06d020603ac16a968b2ca60d2c045862705320c2c6e983070412084cb7b806d126e040c33884bd06524d1c7a180c72d92354ca4288070b8e130c08181b91a8119c6081806d2d9218ea313c10328e62a5c191434b852a01241a5454187f60d3c331966c85630ac41fd843f8e060eaa045c29b01150d2eb5b8306862b040c227831500d90b5635b82d505465a141a582df287d0d2e08182d505465a14227806d007e189c59d82df820626cc5a28ab885ab040c22782df07c22ae41a582d50696040c22782df15721acc1f0822e8697040c22782df15721acc1f08a1d0d5a01b41a582a5152e594c9b980171a5e09c21a5c103089e20c420f94ad111e5f7404f8795087e204c369876e85bf040c227845900da0b7c1a5829f08de11c498c8541278210f445b82b70426003c9a48a9309d115060818ab5136603ac227845915d62dec193434b85be040c4d98ab9168e040c55c82df0d0a08bea83822e85bf040c4d9844f00da0b7c14f83db156a3a04550834b0da22a4c18ad3c108760c54575434b80da040c7408ab51366113cb2495b50ca6198c21d843d0eb22a4c575873516590b7e0818ab9020601b416c8295152e594c04e8a63030a2cea16cc2a52d1a4f6a16acfdb030a50fa117c2df113d07b643f82a4832b031c081c06d16c6040c08a8195069633120cac4592fee20c43c68bc2822b19fc50394250fae310c22c83ba82075bb45b187ff032a040cb4284c92632045406e96a4822b06545b18cc52f2e0452081cb630ffe03ac0ca80e90226130c25e8545045e037418581ed3032509416a86710d0a1a040818cd91fb614c416c82d705061624b7290c4845f2d8c0ca87ff198a08bc2a0455d8aba170a2a0c10f2f2e057c98c43bb95b6281a0cac06d16c615045b6819501ba27dc3ec843d178a5df46558bdf05fe17f41dd4bdf88be528c49b933e832b5e9c06e845f045202f40e580bf032a0864ac089b907c527de5b6854116c601b44fb96ed178b) (q (ReplayFast.packedGroup 6 0xd64870472ba20a48ec1b4921a87630ddc1d846f7a2fe4614b3291768d2f309471385cf1c6517ce520875c88a7114c8408a2b249d114e229850b0a1a4232229d26d0a1e422a1e1d31707f60b021d8c36524390c5e707882709a10bce569845285130f241e183b117f5086e3ed86e883ab1b24366933f0ffd05b633f821b04710176263805d02da0194484416da71a0a220aac7dd30650226390875e80bb4ec40ea831700ba05540ea8089275205b428984c12aaa3bfc5438ab316420bca18bc4c1062d075603281552dda0174144802103aa48e49c8956e83ab3f349a3801482ab01749c881550a2607542609555150e0bcc01097c3040e2ca2273c3c907863032253d22d0b164412179d22d22f248bc8e984a72d3d086e3b789bd05e505569c8828904360552175d179220a0d9490d421b946a3b541444155a68e4c5a02ed3b102aa31fc0aa83e30eea117402e8289146a20bc31c805f164e139c0ea8b59098e08e448441d58982555458f4155a7620faa02fc6c90be501769d8806507d65bb41f583e3051228d455a841f0982131c35586b10f221e4c3ba845d128a5554543805d28625f0c5f886390436081c10485fb075614bc19b86f713a20bac27383491b02307c64c8b591ba204fcaa28e2280bb1174020869702aa009c395805d00be514429781d50dee29aa4a2cbe312890c5eaaa831695c701141554ae195c643841b9911493370dec8c5432995c24432010c02106521f6458c8cf285130a24b5293b101ba33141448c7f27620fac5b284f1098e266a5b2c4d705112d8e41586e886270c4c8bd4aa7887210b46be49f1a30248841b3925e85134e440328288877320c43ba8aa68513131c0a383b9276227c45b1882f17e20a2431c489f90ea069a144d3b1262e0b044d7889f089a110c6df87df07f60a246c04b63828e0fac4cdd7050982266a5a9d10d06fa499a4f8cab52c26557c0aa43b9898219fc9d88b472f861aac104852b028e107c0388a410dd25edc76c800b0f4227c4a5c83b8968f1ffca8543bf877e2faa5a2c7db166d2cee22e877518e5283e1448a0e87730ee41f183f08b8f171c3b644f196762d14278908c968b142427790849677421c92c84fd24c913c6278925c96731fe4a784ad395a654548464945928a2062569c4f515a52c9e5f185eb10312b4e27e908093bb00f456949b5ad8627744da489f9366162c4d743b9913e2c9cb8b8ce713120ee22e3d555268d05c62e385c102e21e5a596d249220e165491e44a7a6d6129a53fc65d14fd0ee65e88cdd077233a2594c1ef1643227c66d4aebafca16242c2924e95bf476c92a922314a6498256dc6c12a152b664e8852e95ab27241854ad3806e4132562c6870fa22d9249cc93922ed0be632882f895872bcc55ccb8b0b9e2e1255ac01128192abe929925f09ee423a553c3dd1b810ad611f82b4935326a456f4aa180ca2b4a52cc06515a928061b98a588b0310b450045318b0214c223bc33108ed27f630189fc83ef08840fb400b8046002a54bc0652fd91b4e21386d293a70bf44e94939807624e24f7c60313dd2a4e03292f694c70194b3942ef80ca0bba3a9c7290ea528ee29c949a945f179c2cb865309ce007432a856a940f0fec32a8653190e0af237ec2510df916ee10f85ba8f7b08746d94421903e1ef20c8c06503210cb6196842083ef18b40fb49f7865a51f2174c58105d107ce21681f28d831b04bd549e9a67a1aa24edcce7179e0f146664147828e2abc92c84f7210d230601088c0936745f492882e5210126be03290e122260b9481b499f807e3bf404744eb89d6140460044eba54613ac95249478b06251a3bec77d1725266e83e9233245a48bc91c899f246102568bf918122aa460c04a91609327477492b8a4f24d1251e2c48b6e913f4df444f493787860f2460d491d8a16498a484c909211a524c8434909921249342879264921314242819250918f22c49194283a04e0a0c8cd48c19a2233ac1e98bd2916348e4280922c832b065461348af89ea4a8244fcc0d076e2ff2447d533038521fe40e87350f0d10962128d648827104c5d140a5814a0afa3ecc3d32f311dee3bd8818851304ec14447b19ad20d323c0c20322f23fdc13e91568cd345ec33491d48407080c4cd8283050240123a9c3ff069d029e05384e284ef2b1456182768e7f02f405f802688cf209423344d389a6113237ec077281112ce3cc84b2839f4e7c0e746f986920f8a371c2db18da10bc63c4415882a10b464046d3882a10b4635419f881a067c560840884c7098c10c43d1803a3b52010c02107a20f0c1e58c1887a3021c1ea83d117d91b469169231246e486c91a857922f11afe8c1924d221a48cc5f38277a306476c13b92328d67116c10c4671933240621f8d1e72466474c918922f07e248b2313d341026a16ba2aec065239a455218dd3f306360b3c17091728a6300b451745158cfa09e4b8f44e980ca54821f8c4eb012b1afc04a851507e258520dcc065037111fe3678818883748ac8bc82e324710cae19590ae8697019475a8f6b05ca3c12195c4fd25550ca65e48bcd078e2f6a192d07d24720b9c9154323916201948f493ec837306e4928431580ca402a189d10706fa4922184c0651e820b2478242df80ca45e416491e685b7109c219843519290b5e0328ad885ab019416a82d705c2) (ReplayFast.packedGroup 6 0x3292393c9b9075514966b98d971b1a28e46c04487869a609c1a78d610a4a5f2223ec47d0c1a182c67f447d98c21824629440988fa102222bc80708ad101e7948d55080d102624392dd0ae64bca203c409080e1c9cba04457901a204c3bd431d88ae0c72350c6f1006908e63608238825f04bc1a8426b8d4219ba03bc26b0dfa1e9c128807704d609a453d86fd002e006455f4415882a371c6444a6b80ca41f2510cc51016e2c923f2c7a10fc9279630d8cf483af031c062801703ad26ee92492470f6a49124a2c0652226231e87a82d3206d22be47a89511d7111feaee847f2cd91e56104877103c90ebe1d787950a1a143c9534795a152142c85347818f4e110a363d5571e525f12352d3f71e52029a275c6a509d6142c457406782a2071c03380268d4b4a7495384f325451a8e3f094808b8f1d343aa866e89d74a6c27c9294875f4a7494d851121390a1e6858bd30b9e34420d4d0a3274206a2140c7230ac9080e14082871ff907be14481ee835313ac94e979b252d05b600c81a8818315642de805e810b03040b693d7010a5bb410184c3083e05ec42986c7075d05b604280c104065bb420f86ab28e619fc417816d271a1ba476c8b3b02be019416a80150fc23c6c59043afa6d20b52101d6ed034507be1d795c08183057c060820328e6021435586b12dda107c417806506962b4498b81ef0a86130c9a382f316421dd4ac786a5145626ec3c086a3144107be0608203262e2b441a580850d625bb403297c310a62b7410481ef097251bc2e3806d09e214ac3bccc250e0b2bcc29c8c1c83df5f0c10394730d561ac4265890916421dd40f7958f0d520bfc3524203810a5bb406396c92b1101b6036931c822b045405d80b91625045664c80b51705030604296ed0182150c08a8ad3010a01949d180c715265284ac4861d2bba5adc0ee800d00da1de41018bd917ae2f745e7870517a11de697d86a30eea279cac740c1810a5bb4060811582be0b02060c08517e2031a042c0c100ca1e54a39894501090306a3980c10ef2008408a4779818251cc03288c70a86130c9a389e50ef1231e060947300ca231c9eb84b915a2171c55948c7818251cc03289092e0a1de60af8ad081830304a3993a3004200923a3c4f324b903060328795013a1d1c261804b163e1de4b4480c08e8f0274a3987470a92594c06387ff294259b41fd802128aa4c745354747a7460274a3984cb163e594c010922d22f2231cb4f88f911ea21444988746963f08c408b939b0ffe5e5a3a3d22d202a441498e84a7154a29b42ea921b23a616d41fd8746963320ac3f0863895c302d483f4ad985be48aa56acd6106a11e565a38794864b01941924ad380ca106c915923927460b9c83e49e585e65c123cad3cf02be008420d46c78cfe1b1cace876f10521e54273869b13bd1a9611f86a48f0327945b0427fa306406c1429232840709fc3c082031fdd2ad63419424861b1bfc073830c8c9b1a7c3264ab389e25c120d4c01703524c0a52ac00714a92a6680f8ff305ca3f7203cc03100f129ae882922d2476296c90d49bd937a309251ac6dd189928ce5048a2b8d961b3c9a9499faa36267a4f4d1b31bc5272e35484ca934701d411189ca8f474d0497e474793461aa23a0c7470c8e1d02359c9e9282914b6c0287a30a350ef636e881f14090ede122852c875f1acc1d7428985120ef45f683b717d50ef61e783bd1ab9279639089c893c327449e849bfa60652da4dec6dd1851267e969971d0101262e3c78789137e603c50546a7a6b64b4c2e085c30d4e5c724acc0dd2f2d251e6b083528837019420d493fa76a5aba458c50f20851df64a3877c90db16dc0e046e59586122434b936d02051afe29a853b171d198629c84d08c4f2dd429c8dda8bfb17f431385cb0b9e2632313cc190b9a37e22fece01182617446fa455d8ba22f5218dd14b0635122670b8e110b9e307222fc6f30de2319a20cc14502862ef21dfc3bf1ade31bc2188d8a87e310646eb43bf877e379c21b8c88877f10a424443bb9c1e2e0c29c8e1e811f3b2c99e40618186076c49f405d80ba023c03084c92f8504262ae91dc80c30174030808f8212267a042c7ff0cfe0eec3eb86e480c3117c1f88a7f2b7601744cf808509921ffca85845f011e0fc433093a30982131c01f8061137a0194a1885fd07ce1e4c35f8d81077e22c22fed51b13ca032404f8aad1081023e10781051465018602e84c908be198401f80610bfa2a1c04780dd13ca419c4f0445f88b2117c22e8cc514550fc602e886d020a2564264866114fe1ffc26084c70c4e1a0435c8ad515b25924993875907e24efc41687cb0d35189e02e84c910da041404289590cc21304263803f0c4e009c4c5809d2db64ec41f8ccc507d600841f84a2b87d225124acc05d0992131c01f95b300c25094543808f0d020374313906712b126f6082810913790f063289452877f021c1df808719920f045e4499b933643824ded3411532076c061873e90db267c02ec4c900b9210e9a0815a873708f41cd8a9087ab20bc415875a875f2f2c1d78bcc877f0f541df46b3879231d227ec84310da13f4287913489cf1a1c63987c90dc9138627386b280bf017c270476bad2a198c3b546b397de0f3c6b7413399821c84097c133025e1acc1a7494580423d523c9cae122f244141be923a8ebf)))) (q (q (ReplayFast.packedGroup 6 0x14a4261874504324d0405e89b90dda056c1f2806b0ade4efcac086e90eee1d342f8434791b602fe35b8347053e02fc52f80bf068e0a7c16044d7a30649941719240817f152426b83470462152408b8b552a864f2c14f8669017e1dec1f24669868e1ad435787e50462152462093cb05320a7c582804b00ca0b6c596910722f649241be86688fcb030c41587e4868f5c945cd94dd0d6e0f9414c844d045246fc222854918825cb44a58a6f100e25fc1a383aa8be317c418a4347888a11341a3873e93c308c406f96cc8dcf1b9c36289e093970ae4384881880d701ac0bc499991e25c8249cc6df1c152156277925a8fb7215471b86dd1c651f362928ad68be317c40dc47bb8f721eec93847ada4da1edc9374033805600cc7f2470594fe56ea16ac3fb0e0909f613e900884ab0b0412a82d48e031aac380933e8ef7030c54989cf07ae0d1cada4777ac920f5c331812e8e9b2e048db45ed8ca229da1cecd610bd90b6e16d839c8cd345ec91e8669123d17c6b728a5880f300c4aca80788adb19542b645ed95aa5f2456040a78bda029a195c32b2d71139e406880509cd0af6ac993f5057a1eb42f846e392d221bcb274687a4a2247c8c44671950e272a332c4ff24a10c76111831c8be719c44cc8ffb04ea401a2aec50b09ea4502292d51b0eed10263ed8b60833f2e6435b819e86130c247ab419f833e102459b8b450fa218e2227c35f2205105634385f28813067c1a98b190dd10f465078938873b2a9c371419f87a21a1c0cf85f30d6e2e620cfc6e907a21f6c3e487d10fba1a1c36a841f0ea21d345898543286e4e0c1f282f92f6e1b9c76c82090416031c1ce855f1032067c332877f089e3c6c20a8b7a873b11741ce8ac487a32e6435b835307a25db473b43d18dd20d4c3e687d708222e7c5b086d5075a150cbb6948514820f440ac80c708122b4c2f88b770a4a1dec78d8ee5027e15725cfc6e916c22c4c2a1943707ca2904102822d0b66352c76a9757223e15b2589cb170dd10ec688383b122f52b065898ac0927324e48be910926b2487a49cc91f1272462a5ccd5bf15b509ae639826a96db153468f4b618fc20d4a49cc91f127243822aecc1d184a303400d8af2850759fc5dd427fa49a162c886420384fe080c14142878aba0a1a5a8c79128a92d06023815a86ef460c920837722190afe2d4944484c7089ca5280f8814b0afc05280a104c5227e44f8086967f12d42654ab18b46589a547c84f000e01f24d9c065136528f65588a3c8e8b08443a246d3903e1b4a363d3470d8d1a969a386a4948f169cbd0434b887a2e620bdc17b0695274e10789d286031b2c180455b84822d02193c2130ab5038e071832693ff116c4ff486b843e51e20e7c1cb039d0ac611f82b08f7f15dc4354745840a2a3a369c539148d118e21587be8747054c0a88026861b1d148c1408f811e0c321a9d76106a63e0c5cf435386a62d1a1bdcb6d23bd0d4e9e586d52ec209cc5d1933716c22d445b08ba30d161b9c99780111db25d8452086d3053e1a2c99780111db229043748ba506f60e8c23194fd06a51b4e6b183e506a231f49a28c851ace1b4c39c8b3e96c32e8c34582f90dd2107c5b043a384c20e8c1098462974b0984227836e96a30194a188065018e31c45a88d971ae6045410f8827085a527c48f90aa960f02e45834ba3aec22e7e0638a5e86030c04bcb4b6f84c254aa52fd50d05a91cee39d86bf93924c3a005c73b00150dee1b78a5f0d7d0dbe1b7837a96cb201c8904b3facf644921b7c36f222a0db4924436f86de0dd48834a5f9dea350a44fcc6d07a62ee235fcd43167e297cbd943bb8d7e0eea1bdd22b24760dec88247059ac20d322aec55d1a3217345ed455d8b961572361c21f0a7602dca0f46a98d5214ec29b8e528d5338d429c8e188c4f189c6f14197832e32221d2cb6f16ca32520fec82708da0e9447281fd113d0a4e1498704833f1b0c22d9345033e11741cc8c7281cb4cf435480e4971f4434933918306fa2e3a5cacb930b9e2e5429d85371ca12e565d8853517292e4e5c9853b0a6e39125c9cba50a6a2e425c7d10d24ce406c8c191db0cf605fc53e4b8582fe3f725bdcac30d2e040c00d848896df18143078e0696db43bc1be915496d71c4c38a922496cb180c6474b6190561e848764b3b896e546a529d23f23aa490c529921c96530a8c02e4b279cf619747574b1f810e360c2e78bee947328e40434b1388b60d323d8c58907dd0236046805c8adb16ac3d8856c880b10141f24a91a316477c13c90208f5717346ef4745a4ce49343a292608d7f1afc5ce85371c79019e0e8806684fb09f413a8ffc88171eac20549a58f921f4458a47b19bb216ca381d24124ce0de48c143498e060d24bae940086073ea4c1383030f611c2e411870a933b317c05b8b328e1f1524a66452b8e1e19021b0c361076245da294d375025337fc0938129147d0396295852901ca5bf2212c425292e498a212d747210213fc8434413982210fc1f24405957e056c4dc812b07550e5e1cb8399080a269410c43f3884a0fcc4ce8412884b267421283f284cf030c0f5930d216a054cac2826715210446403811095a7510c7ba43d18aca4ff41e89758957f003cae643f187e23992559c227270929ee34d94329473172c2e88bf2880b086420289468ef732cc6458b130036) (ReplayFast.packedGroup 6 0x2ab4042814f096a1a742da93950e9a50c44b688f5126217540bf90e10a2a43ba0a7c33b00ca476404a845d04f25a8a064c0af09ca07540424025820a0c54083833b1526019406f80d901d209cc26f80c9037211ec556850109fe138c8c49113154219f42f392690afe053cb1e802500ae0a648ee447b84e6019422e805708f6120c87040c981b2041c02586830192127eaaf849e890709cc032867d25ea061401282992d451176b5d96c70cfa462222cc67b07d30df4335428f8906024c41e42838cee29f20c8c5cd1ce502be03280ae82f706445868282815f1eec7aa817b015e1e0c3eb40af815e3b7c78287bb1eaa0a3c7b796091ea60d943c88086851f3c140578edf06fa19ec3dd8f5508ba11642c6828f1596226444b865110de25447b295e31ea60474ae488bd0f063a3c15183e88faf1eec7988f548f77117422c8f2f03dd05ee14f95be815f02bc0bd47b1ac0e4d5a3bfc35d2b9103c684680f124c91dee2ce97a281ef03bc07b90d48eef019480b476b82fe405a39dc22112c51c3614f868505f1193e2c48a8a85f30be435c44818902193a168cdd11c460b4470f470790461c32373c05d1fc91b2639095f68d7f28bc2cb849f001e00443b5412983ba04a454d466b80722b2c79e8a8f1131199e1b882851e7919762ba95868ca3225c4a8889900720df4389898514ed14ae2d281588a531e5ca324217842e14aa247c0af0ef511b601888a688270894236439b815e2732138c82b04e10e66409839884df123c556426984de197411e86510d7e09a2193d65b0825085610a8326866311741cd41fd866207f220ac6811315102e3649398869319ac1a44067808e019a011c0230e750d86061840a8607585c1814307815e14a2177c41106c10b7e1188aa885531d44bf942718f4a2df2123c4cd2ead08d622a881d0ece200a0dec0d1031e133c0de887b121e24cc28c87f912cd064610e821f04422bc206ac99b19ea335c2148c608117019404587b10d6e19fc76c80d50fba1f843eb8191046a51cca5080c715d6388460f8ddd07a6005211ac4c30c7106463f087dd082219fcbdb8ed90daa090c14a94131f060c1c2c88e1f1a8a3884379882303221c1c15489571ba222a4a75811505dd035604587b10d6e10541a9408b8f621adc074808d01aa019411a9413011640549168b050cf2105491d408b852a1adc045952b108108d62a4808d0f620a9406a86b72a1630b403287770cce290433f86e701d23b6417c827318822d540898d93147a09c416f93bb048e45e47f9823522f9091e521824685bf0234562877f167d091e6c9922d048e0b7c91595bb154d1ec65cc87e48f5b1744043456b86d6091a0ecc1d9104e208471a41d99bc6207c6f34135abd2179c33180a30ad6076409a4747a67e0212387c27300b9116e0329114807f00fcb9743ef818e41fa1c6c0f12e3d0d5e10983a713210d5602380c4864326ec3dd87ac861f142c3a342d1932e3512108c6750325082e5f68223064102be1c6806504223dbc057820b0f6102be055820b015e0d5caee8f571e820b447c18f6a815f08447b780ab04160d547a980af03ba082c1f7803d0486116c22c828f1eae580c44b8951149a1ecc1f940af8156082c1aa83ef04220c3c2548357007a01947b78f531ece163c1b396031492225c27989511ebe293405787b91ead0c3e1399471051f09cc02e828e86130fa4042420b9016082c31e864103ba0c3c3874211aba20194aee845d11420c24aee821108b2076c26945f580ca17d484582e524d92c1613982952d8e015c8e94817902e20244098bbe95af14942b4479781ba1e5a56ac04b2e5d14ae050852a958317ec5148d1c860302841808111267d2af603583ea954f236c3c94a9f82fe0ba2392d5c500d504be392812e8733201c1cc8ac094c320c41ee8a6094ef1c4cb284a6f8a8636fc256884088af115c2e04a5f8b2a2a7a52ac6b7010d053e1428371029d0f661c383d8946f19ec0178373050a09224f6c7dd166d27a628180f10a29276e14d805c80f3295403c49ab853e4ea2465c17f0b16232a14ec29d00d5266e4cd84370862332a4cdcc4f08563142189c313157a266a4bfd30325f51576c10855d227213e489a43d18b220f424a5d77b093114ae945830110310e5e37886f31a9904be1cb812e895b14ac256427da2ee28dc8e840cb84fa032a117d831045d1e8e0ee87a2858f0a641634939a7a6133c42c890f147520d62678a3a88db0cc41e7846c8cc31adc3f2452f904e1982256c543095a20d4a94852e916f4e144748861122a5ba407f452b8a8612b4404852a901b1adc04247e580ba021217ac6c505e91f0ea5f805d02251e5e02e81168ef70774294434f869a0d3c00e89aa89c313844ed477788ba022c7aa474590421f0a376c909148519a60a981e5009616b232cc1350f2d17c630c855913da18f44069766874b130c0cf4197874a065a2adcb6716fe2ed432c8b00880b53344ba9484837b087c05b81bc87af27a43708938821f320c08780dd116d0d1eb75925080d71adc035972482231b3c15d40bfa11e143c929406b817e011c1a380c3053201ac5aa8c4107ae275451e86e9017a07741d18111277e10121ebc06b18822d5405f89fb068e011c4ea8a3d017a5afc2ad815b87ae2a4a035c299017e27ec1a380c3008e09cc0748107021a)) (q (ReplayFast.packedGroup 6 0x18b427a868b1c3a0c44711438f8c5e212c3864125824a253413a87c709b2231434487e70f6a0e3c99b892a8d1320e43e085850d12250c4b482e105a622f437587ed15561fda26cc125129a09d43e3867309b224ac01b850f0b12126447a893105ca1f9c2c4862f0ba617543c287f52d0a27ec466817f0085136641c87c10c6218bc35f85970f8a1364486893105ca1f9c17386eb125e010c2c685d30baa1e140bf87f52fc62332497c12d2d2120e63178839125624d446285751e56248c49789470b4a010c17287e71f16174c46687852fc61fd24a3c8391256504c17287e6926b144476b484b895a386a41cc0370a1e212a3f0c6310c5e2de2344c511029904963448275024a130c7d341258d12130c25e86310c5e3e642648e9900560164252890510a2049474c8f7f010a09cc74b4125b02a0492344c94d0b1212f4344803704ea2534b4b88ef106e1f4c2878fb50992135475247d38a861c36318862d0c5e384470985591c1d1a2e2c4894c8d13253401b8edb04ea3f2c4a388ef106e14fc322c4bd1f6114fe26a82cf89923a82000c6310c5e3b342be8edb1e56000401889231cfe20ec25f84a51d8509d64ac858f271a253413a89850cf214fc37487b3071e3ef43f08f9305c23c643458ed9059e3d2a13ac4c312b21f4c344894d13ea1f14049898b0c8a1e0c3c287f509722d1c3868ed90eae0a643f387ed107209d449a46458c6218b431785d3125a24bc47d89650a7a13743f686450c96295cace498b8ade1634a228042930b18c4317892b0cfe132425e8e991f32016425288ff12163b649c68f470a7a3e6a4bfc0651269163e0328eb6871f18b41c7850d0b1e5e024b3c82f1449258e0328f5a92b31ba4a6e81a2929b01947b849478cea357a26ac6310c5e3df2255c4f509a909d6318862f04ea12aa499c1ef0dae0082469cb231b0e1b846d547bbaab61eea2b1c05d0452158a1dccb510faa0ee245ec7b50b0a29320f3c19b0876079a45bc2272221058631294a10eb502062508161010108c6a6e808d0a9208c42b1c1130dd2045e0358116834b009c2b181a4916b117464c48a98e8a1d1a3f5d3272caa157239dcd972c6a398a1b1c82506c61cea3c0c7eb0f021f8a447cd011a1e33ac0f88b2a908704fc0844531a036499c886918324c219ec2984129961e325c29c8c9e815f02bc0944135815e04d241ec0af108520860578abc8f4702bc3d14819815e22d214ec0af0539115e0578456902702bc4bf480b815e272a097c0af025d19660578658821f02bc087439d815e0e7216ac0af05a907b605781ec84d702bc13541d7815e075a052c0af0149200e0578a7a8faf02bc4d24067815e019a133c0af04cd121e0578486847302bc11c4281815e0a02060c0af0181105605784148f7702bc4a3416d815e05b23cbc0af14551e260578d6083ab02bc0ea44e7815e139a02fc0af00bd078e05781e28ebb02bc51f4747815e270213dc0af04f51d1605793028e4702bc6394099815e0262384c0af0e451b0605786c08e0302bc4e346ad815e4cfa34dc0af26911a6605793408cd702bc40c4219815e086232dc08d2845194605788d281db03b42ac9784896b12d404242ff815e0bfc4f34607815e08fc51945f7844e0cd437880d1116e25322bfd24720fe143c91e452f815e1d1a28acc0d00ea339a1dcc0af162a1f2c5a84315815e4becb78897e804b02bc220843d037e20b403293a3018e558402e89d5077214546668bef0a5e0f7456d92fb004a5df499c95b506290ee605784411aa255840df843d105a2c9cb6c834d2d0219541dc86988a5f06fc9d1846f00ba2d1c0128549022d14560578a0f0f962c520dfd4dd037d13fe2e89437193106fe9e081bf15e62ef406380b5162e01940ac845d206d06fe1f08065037e2e2c04393c11942031c05a813f206e2c5c0ac41bf89fe06fa1fac223043a528458741bf969a019411994a1286e31bc063815907ea06fa27fc5d104665284063943700ca326408a8159142513be1e98d5889cb11740ac810889bf08846064053893a014a25ac6b70eb506560ca8bee8907326c2e78bbc88f715243cb43a78356056422e8aed074d11760d583f5183e10645f743f5827e05046c043a78eb6116a1c1caef1bc90cf6057869a86770b8c7f94301815e1c241858b5c827304e42fb8dc8856f35bc6c38d7f0a5e2d320ccc19907e90ad6057867f0f1e1e243568c7313be2d5a0dcc573123d053e0958a9a82230a54a12410980ca441a083c08d13c104160d583c5027e223c1c140df8c0e1e6447189530dba1d1206ecc23184a2ef457983bd1851036e05a8c5c81b337746fd86db1bed0256302833c80d712a4012c0af004a256406e810501be0364088809501b60a94180806b0cc6194c083875d1b7e51a206dc0dd01be0414012895901b2044404a82990426274c06d83a7100e522206dc0dd01be0414012895901b2044404a829913a61db415b806501b6041c10483fb056a106c239804b155a032635b8a42812b02bc329865b0d721c040424025815e00940828315020e0cec03280df01ba0364104820f01d226fc0848057029e12e452c80c9012a00bc13c807b108e20dcb0a91ef059a497204ad189230213bc04a410980ca04220a7c0af020a0c5408381b9004a0374104820f137e2a4c03280db01be036407484df0192) (q (ReplayFast.packedGroup 6 0x248c41f883b11ea128c25286432cad011601b80010fee053c462403780e607940e7858f008a00dc318862d0c5e15cc0b885510a9e067600386470b7212920b8c04503ca073c03985730b1e00dc318862f124620fc41d88f51e46128a039c1e5039e00044bf8073033a18d417a8171008a3bdc2c58063059d0bd62f380a30cb1073e02281711dde162c039897f0b1e00042a184c905ea3a6c7da8f8b0a1e1c347d8419d839e01cc4bf80010c6218bc2a182f5033a383c386831b1c21073e0b881b5008901ce0b88045084201cc0dac58b0b063be2039c58f084211a40da807311f623bc4d38044836b10842348171008a163c3168fbd1de2073c0da8613128223d447644218a1a186c30c85fb02e2011428f80650842162c77044218b1e011427b8065006e000439788010ff6136471184211c3d147e286861912fe01142c78631039e147c7df850f0a86383a28fc50d0c361ba2286c58f008a143427b850f1f7e086c000450d92fe18c431685431c25073e0b880450b163bc20b8c97f0a8605c400081cf0b4e11a4318862f0a1a03b4708450d82e200040e785a708d218c43168e1288d301142c784f70a1a3ef20e7c17112fe18c4316854308d2384c0e786310c5a228c7094469808a163c00084f70a1e14347df821b1f79073e0ac84691aa505c60e78171000213ee1ea948502b112662c18f86839f05c49c6819d12fe00042d081cf063718c4316827b0a3e384c076c5f1100e03b213dc5c116ca170a0e7c97f0c6218bc2a18e1082e325fc2a180010b4e0e040f2897f039e4d1c0b881fb0b861c6cb138a470426126418d41e5897a25fa0e7c97f0b1e18c4316862f1c8618740f2419d808a163c287850d1fa1053600086310c5a18bc2d385a12b264d6c0a640ef8b421c7c50640ed900a03b2022c58f01de011427d81cf04f618c431684ad29421ba47d3819d1c96384c36d8e4e84f73bac318862d095a15242908c971c2606d47d186191c1e051413d45218c6202ec05c8b10839f01142c781cf03cb18c431785490a86329c70880b71721073e02286310c5a18bc0e785430c3a390a0e7c4fb008a03bc0f586310c5e150ca50822d0dd238440e781e4833b18740ce822d03c913ee261804489f3115c0fd881483eb3e2c7d8414d8a86390a022c0ef1256010c0a680450b1e23140da80010c6218b427c81f5195113e62c788c5036a0004316862f095a07d465b40458002168c02182ab002201144668f8b0f822f045ac8b3c829b010c000814d118a13e44668f8b0f82528459e44f995c60002279c4c7119905362fd968881df0004077814c893301342d38635107903be2c784bd01dd0cf6ae8800084f718c42a48b4f017235fa077c00101de097ea358f9881df0004077814da8d624aa077c001029a1a0413a80ef1f4e097c7cd86c52bc224043e487dd0fa2030c19e89ad0abe2b4c290827a84eb1f8426a8f3513b63a62077c14d0b2a0534000802b00b2135448288511eb603bc172807b1e2209cca36425f800223fc48586310c5a024c03984dd09f61aec4808fa2829b51ac00041258e32048c2ab40018002130c4bf4097896e3bba031c62f02fe148c26a4001929a000403188570d16018e0a68633000209d44a6809700621a24031825f0bc212647df84f302491266023972e84bf000404b814d00621a243198063008e09d47e884d903ff5cbc7de4125929a19e424c88f5128223bc47d82750c5a17843088fbf0f7214f47cb96631e9d018e0008097029a00c44a6806304ea253477c85e11df5025e3198001024a09d44a6862d1d823e9c7d187b503fe24f404b861483ff253413a8fa700023e8c12f8f9b024a3b0431984f90c6e16c40ed81fe89f3253441b897f04ea3e9c0008fa304be3e6c3da814d0c6218b426a8f990a3e16cc71d82711c8105363198001024a09d44a6814d1d823e9c7d18e990e12097c01f8f9a84bf13e412f4709829a00043db414d929a1624000814d0afa3a8a0a6c97f04ea05342648ea4829b253433c850b029a250447a84908c671c243f6863312fd1fb6092808d1cfd1c26000870912c507fe0ff8f108f6f215c4a647098f6e1c222f0c6790bc11ede4a6858912fe2534b5088ef11ea20dc4a084d50f6e12f47d947b78a160532384c2750dd701947b64633821618ca344c94d0cf2049413a8ed31d9e1786285894b029916562648e98800300044b142599d063bec77884d509ea000a000c57d000225fc2ca848f04b2253431485e11d3a018c7784629806200ec74145e1929a16243178edb2d2e23d449885d30f0a18a40318ef71dce57a439281d48b2b15f400082590b2a3a742f086299d0625342c4803b12fe18bc52f8edb11de23d475088371262179caf485d327421e1428f8e951d361f84745829903a916564bf894d00625a8403188ef1db620dc26a85950d123bc43148ef68d1317847834259929a162413a86330062018c26c8edb04b118ce0328e908b2b3eb42f08eee800304944a68ec100023ab4031857d1cfd018e2ca862f00c65a8226cc4ab120e5d12000c12509b23ac409280011d9a166c13a8ed305c65b7475e457d899225fa000c12512fe25342a5800089b304944a684d91d9a15f4795883f11ea5a14b508e7e89b304942cd892f0c661364763463392fe179c3b092cd0c661c2226cc94d024a09d47698ebd0f6e) (ReplayFast.packedGroup 6 0x325c378881f00ca0ab49b8973319422c3c64e98050a5a1e644ad84a10002546c63d438b8de21b740328225085e006ca548b0f0a662b3c2fd86191e3e3272156c81f0dba0e3c156898712b60e2cb768b0e871f10d463742ad8dba207c15693af0bf6552c64e861919321cf4637438b80ca6014b9d8c96867b126c57a4189a4a20624925431dad0a021218dc7130f7d0bd62b4952b27010a060958f0282bb159c7ea8281003205bcb7e83aa809b0134c0594a102b90bbe5f786df17e90b3e179840b121103de0329271059a47da078c0f701e105264c788f910e2540c8c2814906b62aac8bb42c9a4ca460c1718add1d02490214bc065153109d6391950a84b30a7c1f540f390561fa2021c2750fbe010c21e82591b95010e14b8043010a09d43a883ea80871f7c3ea8043291a03ca021c25904ea0b243ee94a128b21d443ef806508a60a7c02142c9a942110c3ee83c2852f09d43aa87df0fba023407982591b9655ec1e14291a27244ec288903a84eb1c84add872104aa1e4402e880c84db2f1c5dd83c71771097e5218bbd159a441212cc4c30faa1f7c31c42558d6e56ea11ac6fd04d907fe14b80110715004e1788013139107e63e487d1100507d6870911305c604220f2d22723120d948894001800208d20e7c001063906d600087bc834b000414841a380021fc20cec001129105d6000886682e30004444414d8002221a09ac00110c904960008868823700044a7410d80022242075c7d50f9619aa04dd31703b62a4a04cc7450549025e032952c80e701cc075917c80e700f401c910880cf0ec4177844f21c1018603092650cca49b2030c061249a141492740618a022472022d109221613d488940439486518201fc0650c6e2b2201dc1c70336095201bca0f072a1e4a004c06515b1000e2c081f903e500060048003000212f43f34009800615f400484bd11990026004803f0b1605fc0864003800600ec74d84c90ead000601b94ad000100ee0018009007e162c01d862f02fe04342ea8f15125a24c447d88f5092e19d47da950d00e63d2429e8fac807f00240018037000200fc7cc87570096131414b8e9b0b3a07d201fc03f097a24aa01fc009006e0004346804b096e12ec4668f8b2fd61f02004c003001200fc02180971dd500fe004803f006e0744000946b00c100fe0048037000200fc04e8d4b03b618dca358f111e8e0b247c7403f807e00dc000804500c25794031c4b70c7501864958307006d011601f80370002076c0ee80c300ce13ea01fc00304be0002004c003006e0004004871f007e011c2d0940300c2011404c80630b7e3e440ed945e808b00dc02380010b421c7ca018045083e04b4b0c802680c700dc00085a10e3e500c31b8003013a02642df8f1505923d22030c22d28bd0116096804728be01840e381d10e7e273c0ba8218807f010c2a48043001200dc000803f1d06068c77d809b0bf616640228062813700dc02181a31df6150c00481b51df2142c386404591b2241c255403f80063bbc25f8042801300240018eef097a010a004c009007e000c03284bd1eb900fe00080372b9e2b3a004c045007e34ac477892111f600043408037008e000c318862d0c5e107c09a87c10eae15442a781250d3a002408d864b0e221fdc04d936f09ba19bcaea98070f8904d602280030c5e34ac47788f511f6248449889410ba61e0c32286310c5a18bc2a8854f0012046c325871109ba00dc02380010c5a573c9ba946903561ecc30a81fe821b18bca038d2a808b000402295d10fcd0116001833d097a3c5201fc037000215cc2c195cf1f91000e02284a1006e000c01f87c7099602340d1403f80061bac01b80058dd215240794003800a0114086892b00061f1401b808d007d0436264800480c700dc77881351df10016022800500020534086856f02e23e8474c85a100c63baa0b8c56f029a001433a81710a16124447788370fa614fa0b8c56f000a00040b88629092e23bc41b84d51d42166475141718002169c2d08fc8829b0114002800112561f04466867500061c7c26a87c5106e23bc4b696990a16010c3b088c4821b04340228962821b0014001810d1d4205c42c1850b071d043600186750daa001401b84d5106e23bc4b6850b021a3eec7e49699013e3bdc2a48974821b067434f823d09aa20dc47780010d0200dc38f866f2d320534000871f047a00dc7de8ef9013e1b3402394032b860d540d285ef021a1d120cec03109aa20dc4778497120a214401b8001039e5a640f281350339079626a883711de5a6448288510002096479b89f908da3e020e7c4d5106e23bc002803700023f24b4c80af1ded067677c8f3b13f211b424c4171806e3a8475181351d39053609a95a304b101ce000868f2715000e318862f0cea13d4255800311f612944779706808b00dc0258001000a01142628aa30f810116000868d000a00dca3592ff0ade167477b80631d4100160028037000205342b785710aee01cc0b88125008a51ac0578fa2829b00140a68171033a24ac77580630b290676261814d02e2010c03184f282e3248c41d8005000251ac13a414d800a18b43178925024a154408d8171029a3bac2618042829b00042d4892b1eee22840a695d482e300dc5a08073806e0004b2a8eea800b18c4316862f0ae601cc2a8854f000a0672039c6310c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x24034934b047a1ad41398127040e083400a817703da04cc02784b9004e2dc422b86630566008a099d1790426081c916891f0b0615bc91b87a3000a2b2200ad17902660054916961d123e162491d4133840e130ca37863a802b45e491a81b9245900260348207042600241cf934b03f60a54106829b02661f3435b84bd188200540328792802b1e241a88729069a04cc134936f05aa0052134c353081a0e6c568400984d207ec004829526961adc56889ed058909a60fd82952696019450b400983f60a549a58009024e09a213acae52cf60cd4574400983f60a54034934b0426081c13a936f0736002213ac1fb052a4d2c134c06505d5097e34f823d082a1c120fdc05d03f508fe009930e83f74d2c04241d38392074c10c41a99872387c6fb81a907a60f3c73186b71a1d06a62a181fb082206a465994a10d8e0fc20fdc5431c7a15245ce80d1099a14cc0fd88e9122a14643f985de83f715245ce822708c22ddc23241a9882210c420b8e650d4a375a031c1fb047e018a079cc0d184a2bcc0f88c1c80c707ec25e863b0b324d6c9d883e50c7616649ad85a72762557c0fd806301da12b400280f31ac606a211fc4bd2f85018e2d1806283f708fc13d80c103f508feb7c80c10b325f84a3440dd8102604406e823f1b16361c6c283bd169908fe032813f086608fc7188e19171a063c12f423f80ca08fc0c78733103e2e2470a825f81a2285211fce2d170e384c05a86d283f71664b7c81fb28d103ce2cc935b01e6032606481ee81e717ec06083bf01021cbc07680f3047e04fc0db423f80ca35bc6c584b31b0906de226810881e701946068c29143e308a060d4a129ba031ca1b8207283608fc0db86230ea203cc2568b1729ba030413a94a12a360f94521808100ca09a403882b7027e097a134d51b07ca0194036825e81e708fc31182690b5a50dc103941b036e0014a6e841f0eaa1e8407980430b8e081458b882b294216f433586cb09a509d611f862304d250dc103941b036e00143a88b171b7e03b4256911f1ac60f941d793a109d509a6a1b8207283608fc0db8dbf0c4612dc2ce827a847f36fc31194a101da12b400283071a9608fc271848b04d108fe0329437040e5d6c3118b17294203b42568d4b09c608fc99082690b4251acae8875114860f943684269a86e081c6df8623000a507417d423fa23e36fa060d437040e506c58b8dbf036e1d4413480c1047d09a66b183e5014903066df8623105612b4002951b26b62cec060855c847f290c73b80a4836f537420f86231056001419e976281db1864076405b80b629cc0c1408b8a0a13b492e40058cfe2d8ca4482750dd24e34a5080c7047e18e426184c9074a019404286b71e360014040808b036e541c35141b786a657440db423f96c6522437494a1018e4e3413a823f0c461e34406808b00ca13242638146800b019440394890cfe51cc76c823f271a18e400284c31e36290c00a4253a75e0f9211fc4090dd1085e2638084842b079c5ca8697091214e456141e78ef20a4c618853715f9078e032901483af227408c88111af505b6107879481d708ac0f340a580ca441203bc25313061ff41c94029a79600a413982ad02be20c43c6821702d900a603b827300ba4f2c156815f00ca1e44548878d08de20c43c193b1005202442f9858901d60294182827300ba057c54885f30b1211bc25e81e3090e0e74292843d0a8a1ba40eb931683c709cc02e8a9104fa1c5414681791fe6458487096d50d361a649b78a1929420b4c40b918882f31c5401e866c814b203c4188783047e0c0416a86cb097a282438880a5141e01cc9f740a5907a1a6c10a96f9264a038c05240eb80ee09cc02e93cb055a057c3c6830b0a5e0ae40bc846f106203ac31e417983c608e2048c4c3276100a63c18065279601dc15682730f224ec40068011005202440af816d88de20c431e936901d75bb4b649316812309cc02e815f152211bc1808179098616d42f993bb0b12024203bc27310624f2c156846f060601dc03293b10c7a4da40b6827311a60c54075416d8c7a52846d487cf155205b43a340eb8f0642349138791098649c492887150c9d01de139805d010a09cca1793cb00ca20c4237807708760c0c1b4820f04d203aa1b4c273279611bc40943038ea60ff44544077a79611bc139942f00ca20c4181807701d71e44507407784e64f2c237883100ca01dc0e4881280ef0c0ca17823d089601dc0758a0f14ba4bea075c78b01d61d243a789c884d329746a58747251609a2156c2730fc90a3638a836929dd098e6588bdd07a633d2128c77503dd05c67b08170810302042418bbd0102098c1288081046613fa131cc8904c602045de83d3161e12b464b936d193d098e0408bbd29ba0946651838b0ba23262094c6f114c502066508bbd00ca327c0408c89104e0ab413983cf0826239445296ed161e01d40948543095a5fa464d85cd1932188c30c86e904a2319406793d500ba407c169826284a3023c128828c82532c3c64f882700ca325c09484d0855b328435b8c52810308cc040957518a502065de8233055a328ca1b8c990c7e31bc03283c9071e326c9d885332dda2c3c1fa80752e76325c9e9885d10b221d448781a70102146a1c7cbbd04660ab465194370b9a32621c5cc9f095a325c36e838f19120e2c5de438f895a) (ReplayFast.packedGroup 6 0x344559182807300bc926800d2306002c886858d246658ec005910d246600348c1858d005e49341be85e30e1e406a017c4c7001a460c33d800b221a0df4397901b02fe00bc91982032cb21e145e488970a62052c46883d9270100be005800d20361cbc5c78299005e1e0c55a402f801644340bf800d230619ec1be80390b1a2a7c93081372446047437195c8801b003402889ab0016443400693d724661e141ba8a54801b5a14926901b2d4223e4428800d23b611b4c0a9232801b406cb5088f51262002c886817f14b6488c2c6829527520034533923300471e142eb400b80161a4401792670046406c005924d2d4223e442889fb246611b412691da805f57440054023ad0a002e0499261001615cc2b8802f2499002e04992612306002c9318023246600f402092670e2619ec3c2823d0e86406c4b484c711ee34ac9264041a306002c9318023246600f404992610082488c027924d03f649542f184c12035013e00592630b4e1a04ab392ff15b901068c1800b24c6008c919803d28d657ec0a7924d121209a201ec37306b20dac933922324821a042d386c8804701040118b290016498c04984cb007a0a6402793a50b4e286a01ed24d230619f480d91db0196015cb1e80e90079013e14c86a70df64e94359852704be286a020c00b005f57b493140238016498c0499183004609cc14c891f249a013c2d284b92a762b7a011c00b24c600bc92081df0a56002c931802f2482077c04980231652460c926891f061a032c3d9869f089a11bc294803d833e0b22017d1830016498c01192670cf6024c93087131652406c0178743132a499433f878305f100be4b488f72d424934ab380968047169c3c887048017024c9309183005e493403d868100161e4401e8d2b123e008c139924105f2025a01ec07b0016460c017924d01264984695802324820d7c911812b145a52849ba82d6804723bc490821b244615542ec80232bb247c47659258804700f43748022807b1f74011c2cd24c9002e03d8681230600bc926803d2466002c80d82030bc60614695835906d629c447c92232482476c428824102561c8445095d500863acc1d0815507fe596c274878f04d5002e919807b0d02024c93091830082002c1ac836b24464904095872111423acc0118387150e13048ed827710da4952005c08d00820b249c6807b0d0200bc92685fb012649848c19259091a15e4524922304e609dc09587210d3e002c338407ba30600bc92685fb01264984933871300f648cc1b98785047a291480d8425091a0104046972e80f72ca40179267249a460c80d96a111ea254403d9223117a293412e926480f7460c933809324c200bc926901b2d4223d44a8857b248217ec2d5812b2c8e2b7409596470f86067a017c09324c2460c07782bf24ce131c389901b005e08f4919812d23b6032c02b827b14361c0c25c92550b6e293c34a81c12ed624143d8816705e221440908ac700fa01ec8f882cb039d09ee933856104bb1ecc374423d8cf60dcc3c28edd146d04b634f823d0d06013c14c86e90d824faca50897d0ede19bcb0d872c81df013c077892724cd03be8c192650cee024c930872f0f6a03bc4b482e30cba490450d812b26de2b72077c09324c2460c93287b5098e406c50092330e26240c49484b924aa0164b3285b7149e488c2a784a523b604ac53385d90bb6144c73d801714f24962049d1830126498c077926504ba48cc13d812d24ce16143c287b50e8225a44b588f7113628dc80d828d098e4932146c03d17c104b68c180ef24ca135c2d0812d2c8e509a13dc37306b20dac93392232482168438f8043141509760778093230627e4933859f24c649942c2924d1a5623d44a882e3117a0b349209223155647c2077c0ef0dd2167ca6e819e81df167c919809324c6460c926858304ba58ec48f926706d603bc9204093812609ec146829324ce460c9198373083e559c926803d11fa19fcb1d8a8d275a09dc38889b10d3e0b0a149d567033d0a3604695a3022509ee2cd918324ca0b8cb6e924084d3292412ec27300ba080a049d18304ba51ac049924c84bb1c7c2cd844881270e0492c92650d7a09bcae185d92d3e23bc47d84db0126568c843404d825a1c7c0264249a30604ec1248b5282ab055480d425791f221442364249a30604ec1bb83652446086e0218a2c8297488c1ad811d027609cc80d817d04ba460c0a5924d0cfa09fc79e4155ac4a49520a5c25d2306406c0168273029609a4b2c414ba446052c8ed823d203609741d6821b070e460c33b867b24ca499c15a86e902aa358a10dd18302fa00b41ad811d04e6095c933827b0492538c32392650682086c45f926310de161cb27427b84e609a644c884f1d2e4cd212ec14b052a476a0a5d22306b6047413983890296406c016817d00ae075cafe414ba44609cc1509183098e0e241ad811d0276493451188931132227408c886f0682192412e827f0302052a0fdd66528ee34aa0f6cb07010106e60ac967b014904ce8c48367244d01a68088bec802b2bdc61c898d26da30aa004c1fb053609cc9a581b9002a0294004813300ca45e4036803900d104ce0fd8273269606e400a800900ca04ca0dcc295063904ce8bc84a7123e48b2034d015097248bcb128849112a538c0029238802b4d2c00a865b01090056032829b052a)) (q (ReplayFast.packedGroup 6 0x341c46b8543095a033486940958a761bc406880950fde1b0a027c23308f5009600d8833004a522459940259a46006c119883308f2009469394a1087a317c67e8ce50a762be2012c01b01d2019441987b319fa043c29d8c5f132e4c94672401b80ca33f4058804f166633cc098802517b608946918d270db6037c00d80ef1a0e344409cc5432abd02c609880b0809f33cc098802517b6089469380df1a461524aaf8d11009e03ba098d4a118be33cc1768cf32942317c11080df1a46209c23588e929ba2ccc4ce8a0303e2182c6838d11020f150c6df40ef8db6182459c94a881bf33f4691853b0a6a2ccc0838d06819b153468c40b199e6013c69340259a4e317c0668d2319e60234012831f2dc6331a012cd231a4e33cc62f8431044202c467e860f0db60092066cd23019a33ca058ccf3016203365998f7319f902c6679843129f614cc4718953159e33f44f785351a3e341c30c84ad050d009659c9388803f007c1d69473003e138435b8a43003f007c0128131089a2fbc032801f185200940408131181a53ec473895b0862037cb768af3184a207c09680b1183a079c07740b180ca007c6148025010204c460694fb11d2237c441843101be5bb4c088af313ae144c25697e9184217ec09e81390c32308c145818f26ce051c05880cd051d051ea7d88e911be0a2c0c7936703ee02c40b5828e827317ec0128081003e30a40988c0d0862037cb76981100ca195c78f873d1846186460f413181be5bb4579973b03ce007c6148c25004a04c404040df804a020400f80df0ade0e9a06fc025010204e49d880df028e30742568065003e30a460694fb184e30843b288e512e221fc58f40df804a020400f8c29183e4ec4606843100ca53ec6128acf01be18646114147981a30949b68af282730094040801f1852309429985490a862bcc098cc1d0de203444fb4025984a04dc0988c0d004a307caaf958b0a92150cb828af326da3072012c1390296051c0988c0d184a019401296ed17e22bcc2998ab2804b052c0a38131181a04dc5e7801f18523094613802508ed052e2b78c250de230742a184ad17e221020a3c01f137904e6098813709c104c600f8c2910664e0c60f81312762150c60e801f026e04e45798c251852207c36e8065300a255c4a988332706307c2ff89b7184504e62a48562826f08b409b8c0d106604e40a5854917ca051c579414b803e2574aba93250329051e00f8c29184a04e42a18c1d0de214cc09b8c0d14c6255c4a9895511661b744199383183e207c4cb93c9180e0a9c31081b318460f8457685fe827304dc9d88c0c826f309400f8c290dba10bc09b8af3003630742a184ad17e2557c4204137803e1ba4116808d0a92045e08b811282631cf45f7410f83561b7405a954681e7031c846402588562fba00fd4dd004a3034a508081085a007c57980b514de03ca04bc08102b2025a012c025179e06fca394025a7960ab401283dd005100965f7824508820204156846f04e60174012843d02be09cc9c98af3168e043c98b401fa9425bb400f8c070f4e02044148c2515e604c400282710fc60d2c61185fb181a063c41381f2826302043a88bef02b211740988433021104c620887df15e6020405a93af2fd203ca096c4e50101007e41489d9000a04b400f86230bf21f8a00fc005025a09c461180812dda60445f78c1f0102019420c8d993026056422d8bfd06ba298400f8c0c825b5bb45798081031a20a461280650ea22fbc60f815908ba107408487df275e5fa431e8c0d183a081441396d70b7623a430089151846091c51d4121a19200a2077c6f101a2298c2c08c2929420202065c4c30015025e22e80a481271114a508442810b1f6462683c717f101f65e383c5192501ee36586cf0d59016e3a58606809f10ac04340418a92557a01ed3a3295a0a7201bc03706f500e61049078805f0194005400d84ae5a82005c02f0016131c80d400b807a002c886803924660034933802f0d1a01c4be5814b0e420104152869f0cde013c930859d0d1a1dec59e937f0f2e010c203404f80720104919800b0652460c886802d030200bc2bb811f0cce191c3df93348083002c886803d007248cc038814b001a499c017829523b601044238837009e49845279334809f167417a4041807a0a548ed800b221a00e4919802d114d00f601784c7010a00e6017800d24ce1e4401c8ab5005e131c80d800d24ce00e4005910d02fe28c48c1824923b60a0c93287d7047100e6005910d005e131c80d817f001a499c51891830f220924139829923b629b4141884724ca20dc9c684e7097249549bd805b0b6a498438f859d13d62ac42b48565034204c409c402f8016443401780390302017415192328073002c13f924d007a01049198329005e00e48c14041807a460c017800d24ce002c13f924d221a1e441518aa52446086c516924103f2025a01ed685005d00e6387891e805f002c886901b02fe09fc926800d24ce1a040178039007a09cc14a91db2b2e2424212891b028d00f600692672a7a00ba01cc049001a093c933402f8016443480d817f04fe49340069267230629c48ed802f24660ca42f1402f8d021e442a3400d80164434006918306fa19ec017924d007200f4027901b019605fc020404f8e1e00f2020ca5b2e02488c09b9260807b00bc926800b221a) (q (ReplayFast.packedGroup 6 0x14cc5f880da82af01940058543062e387a06dc06501b5050606a8cf9003e01d4b768b8282630e9c04040d581aa33e4710801f1c3e173c70d8131095a383a098c9a329122e0a090c6f10242383a06ace1f1c4233e4419882b1bba035400f88e712b6173c70d8e1f00ca12b470786f113324c8a090c543001503ae119812081b722d40ac8fe4817b01049938452808301040ab409b811a0014264809b00ba0a84063968903c202f4b5940d58262007a04dc05d0992001426382a105461adc9d880650dda2b22020c30f0311008611580eb013607a200dc0211a1e2f6406d8cd30ba2006c4178041082210dc2158c5d289233c2020c0db17b20084687817119be334c1d980410286174400d882f0e7a050467880d518ba068430e8cfb1a3a12bc671973b000a10ec68286c70212133c55f8405257651ac19541a182824ebc678414181b62f640108d0f02e2337c66983b30286174400d846103660f8c62e80a52b1217ec0ef814082e300846878bd9034600846878bd901b6334c0b881a119e206cc0d88c5c83670f1439e81432aba2394461838511d2220c306865705ca2d7a0d8c82f17b2036c66981a119e25574471895302e20084687873d2b124a4c56041a184664324010971517b105c606d80211a1e334c5ec8411086e10ac62e8cf107f2068a0a0c0db17b2008468780411662088c4bd88e312a64a3c30e8d1d14521cbc4b385cd1a2d036e5ec80211a1e3494a508c5d02820104598815900ca036c085c0c7206d00860d08041166233ec5ec822303824ebc678810b18ba5284ac58d25136a27f4010410b838201049d78cf108a22cc45ec822319f615bc08580b71b7e06cc06085431a3a345c682818f02ca03440d8817083831894311810b18b906c62148cd28217349467d8cd300822cc406a8cf1038a2f6206ac1ab00822cc406d810b003606c458b8d25103a33ec06386e9127e035450290db0c3234720d8c1b10866334a0d8cd0f0216006c0d88d2519a605145848cfa836333ec06a804103562cc406d806504662aa49d88d1d0a66063c43580d10a863412085c1ab00822cc406d80650466087c085943719a633ec687843301aa05140e1888110be010459893b12e7614cca938d04821706ac69284390216010459880db00ca08ccbf096c926d224fc846410b80822cc406d810a808301049b88cf08083289c0208c5d0362343c230805d2dda27843118619136a33ec6828d251a3a59bcacf89a0808306c40208d0e83632f64b7681a38ba2006a0d0c0d519f5056e281838c827352dcb07867081f701d407d404f83da60ac0274127946a312206ac0d5294203542fd8127027248640d08609166a08b469297e119ea006c1438263095a056a0d0d21901aa04e409385fb19d62cacac488c11a1e05ac68085432d1104e62fd93af0342180c09380d52b16008467780ed00362f342e78cec80430084ac5801b034606c409c8b2f01da5dd209cc2250db6562c00d853b02d60cd49c287f908c604e466741b18db62b9c17b8bc9044e14ec23187f92709068e68e80ed2e190086ac580208343049c06a8b352b16006c5348cf504c634940b581391a11056e0b58d08824f17ec06a85492d1103562fd8a2702b606842fd80d518c2180c0938c5a81ab056c0d0860f0c0a0354690415b834211f462b860f1a2503562fd80d5024f4ebc6288bb702b6214c09383c5189d049e5818c5d02d6150c62a40d5834217ec3078b35016e4ebc06a8bdd19ea17640938b350b9e006cbf48d0903e234920d0c1a11056181430585fb03662f5c686821d162e03046df94891a3a33bc68a85330a862cbc19a845102ca340c05b80d103e206c40d141b385be06cc5e98ae7162e36fc05b8bd9179a00142a1831117a210440f841b38f4a20ac9d78aa90c7200141028543062209c49a78411036603040cf85a1003600841f580a50b9e04fc66841b3965602dc44741a18bf606845db8c4f2fd25bb49d78c551606314462e83c502d5068641585fb00362edca4693af0c72150c62e8c51160631541e9816a82b717640ad85cf0035056e62c80ed18b5049e69080ed1a35042e03283ee81c70a6435a843e807b52843748047007a031431b81db017b0274549403d813630540ed80c3038e074402380bd007a1d7408587252ec2049c4dc88a1004e1d143c883e501c6056a04dcc1503b6030c0e38047013606843ae89b9036506f601483e283674dc41f141a186aa026e31b94a1013a08e404d411d823a0e240eb419f8c46001415440df879e037a0cac4370ddd063629987c282d714d42fb4155846e1202066c537019902c633180b0829f16740ff414b8086596a0a3c21d09bd04463428110827b08942774131904e104a026c5a10099043e121931681df019405a821f285103a69dd83d081cf08bc33540df844a07f2066c605037902c632a8348811f5554969808e812b02d45c486dd1719013e05a8b4c804b02e405d8b1a803733f400d8025198e348c04a8d270dba013c5998233106602e429d86e90162317c9c18bdb1a22088c3698d0701ce1bfc2a184ad0ca2556468c8b6d25dd02c604a801b004a331c374804f1666348c29d80b91a4e1b740d5821f018e1b4c86a85431a0d025600d82331552006c67e8025198e348c0278b330a76528406386df18be02ec58b8d1100ca08cc4198d1f012a) (ReplayFast.packedGroup 6 0xf44ea408d8062125a03ec01f027e020200ec79b014e138c96680a30432005c00e80e680f7214c55a40678f6a2932031c5372a4d00e631c80390c750156395837506ba440a008c00b09863c6a007c0550d0a0444c0a932f27b611d42398201001e00444038205040e0ea4031832316d20b7415d4063b02a24641a9805591ba20c49dc83dd00fa019c0489815011a036c2d793810162015403d966d00c50156c0a8054816320c4bdf8360811b0244033807d00ca50c203ed3af2762123c03189fb11b9019e01088dc80c700141604053913e09b41e6807c8043008404693ca8043023406187910d02014ca6b802100c6019c33183eb07ca038c103953e80cf014c50840638f22014c3ad402180a61e443ad879100a6018c2fe86810a8e150c2a494d704b2023401083ad07d60f9412a815901620374033827502122fa419a8b0a81bb28e4be040638f2239da029c08d14ca0a640298b2901861e4434080631882537419340638a92014a02ac0051525014e3c883eb00ca0a7c59480550042001403180c7093a014c2d3845280c7023401080051356031c1604055811a00843c8801f0102015425e806300064ec42e88de505da04b2031c055097a1e449d883eb00aa12f43c88063276203745168065011a030c0028681053e0a641f28327163e081c109817300ce2a4c1cd82c080c703743c8868100c6081cbad875881bb015425e8dbe80ab0084040808d0f220eb402a80dd0226537458b8a6f0dc9044ea8d83e7037e0f9206ec01f043a0014001884129ba0c4453785d12a36385c7178b8b1b7a063c30080d108aa058c09a887b016a4d7a02ac08d01861e4434080552bce13e442040558f221a045a180550ade28b4032808d00421e4434083c1275e1ae41df829914a501562d187910b4e037431a80630226015471b4113803e173c02a8e2a81bb2ca426540558f22023400f80210102015458f408d8f221a040a58021000a0eb4397808d018e03743ea87df02264ebc31c863d04a60ee4221817b0a66130c25e8205040e546c14c84d307560194158876308a61a5c08b8102822703743ef87d52fcd0376010844d2e761a043c887590e3a008422684710e3619ac032875b0782023406380050e5e4ec49d783b90a66130c2fd861905320b3c06e408d8a921a043c88021011a0ee43578b551882044c6d194dd02961d64225844d0e3626042378471273a202a08bc32f072e0d8c22f40218f2205840104027935e05fc14b4021a75e1a043c8802129421d6438f8c110eb6108c0a583e507d6038c10682070cd2009c2d6806f8986127a013c791004252843ad83eb08463044340814b07ca038c10387590e3e0834334816f02e6009c109971316521c7400283ad0b5200f403784bd2abd01beb5394a10996024cb4d8065055e1db4020801f15721a5c081936d0a861222010c7910d02030c01083eb053252841938121261900863c894a10eb61a043c880210d7252843ac871f05320a8c115813103d635ac04185ad097201bc08b41318d021e4401086b9053e001401e82c0804308ac3c886af0d3e17b41f380212a125464ac28267024300f46b541178186012c0cc406b844601aa085c2850ad503ce25c8ab681b711844c680d5046603cc06d810b1742088caba8d1300ca01d408b973b000626dc72089391cc1045e2998bf08217042c06a80db01e626640018461131a088c11980b90da655d4b9d89b71b1a340471d8435152e51044f7410b81b608cc50e90c900522caa06dc0f308c2263406a80db15ca088c085881f022e5cec65280030de20344196411781aa11844c680f301b6042c5728223027e02d4369973b1b19042e65a813f1b35036ea39815901e6035406d810b1741036e1f0815901e611844c680d501b6344c085c065000a444c36d800281b7019406d40f3800a000ca5080d500ca045436f80f281b701d437340d581aa32cc1188b9d016a01940ac8ae90215035661c80d51bee365c1e294a11cca08c45ce822301b620bc949800313fa397a06dc0d51bee08c45bb80da820b06f400d40db9cc630e41e982311872398c2e78e59095a0eec1188b9d1872398c2e78e59095a38f40688005104a118445b800b015606a400184c305e503561188b9d000602e403294a113321ba484680d5003601946cb93a306650356a50822b2aea1cec3ad927080d7033c11d4055886e210a001cd811c3e01545c180030a6614e470784ad1c3601ac040811508664ec46ee80d5012e388206ac06510a6007c2fd8104812f173c00f406b800614cc0328bf129422664374875b15da49c202ac0030a6603540468005003e055c71080db022e01ac02a8ddd07a6025c41083d52911045e0c6800281b7001404680030a6608a408b400381b6020470f80d502425bb408a80032f5e3772001d6ed170610b4413800303e217ecbf48e0e82430484415948901b603540a0812102625dcc6ee801f1c3e38845c1811503e2173c4258e0e826306fc04b41218262036e70f80d500ca036c6ee8137294208947118999085e0484a5440db82e2388406a94a11c46266437481891ba20b444ae80da8313388c21d8d810eb62bb421a92c282e308acaba80d48283050471081578d6e03520a0c01f079a3602075c53927a5036e6c084b11b7103560a080d519f2017400f80eb2dda37745c183cf02ae)))) (q (q (ReplayFast.packedGroup 6 0x376a047c19900ca023c6ed808981d6378a03bc45500ca033c05d81010a66557c040818f029a05d445c88c900ed01ae6d7801f02c62c8467381990156022469d806b0177217442c88c9116601da044c0ab016e379c0cc801f044604f403480ed1bc2339c03280bb10ba216c430897110fa257c04480628177066403280f901fa0344299808f1bb502c60b180b0816f030403440b18332088c09d81871bce018c43c897710ee256c439887d01da37840328089832a0204ac5955f1bc6379429980dc80d3000c00f813d164217446f2877307c6563c04d80ba80bf059c06b403590c2257ca3f402f800a00bc0de802f2fc2081442997e90ade0564b3d8069000a00d4261877c806b02c42b785c9174e1fac01a868d011203a4ab640358522160c458914c805f03242b781592cf620bc35b8065005e00d431581b103fe017c3c686ad07c61bfc0ae80c3221d017e0dc82512b1d00d6417802f0a86190410386ab0d621adc2b781592cf6186c10180b1006a06e40f781730eea0224ac740358d621adc3c686ad07c607e437f86f902720eaa017c6b700ca17ec2b781592cf601a40318035005e186c02f81b90042116c16d873d031a1aa464a80fb1835017e0bd8937079206845dd8c0f182e02dc0e1402f80c601a435b8065006a03242b781592cf620bc0d8802f0372563c3ba8288805f00143c680c700be13f4261802f03ce173411340c98ade0564b3d8069000a20bc3b984ad0d6e032402f81b112ce0f8c063951b097213f2064c61b05b606da01ac1cf19d2088400d8c5101a21bc410f8145006a03344f28cee80d3007c3d5856f000a02040348063028a036ca8d80c903721adc1f140db895a08a46f18ddb03320204250851b1222245c43e886301dd01a6300860d1bc2379c0d8827080c701a428980051af2036c0c5881f00c5036e0cf80db1ae5062e0eb818b18da087c0348d790de203440e240639afa06c41388062833f075c0c58c6d00d2144c6bc86f10a720344031819f13ee35f20c5c1c71ae6562c0348513010e018c0e581c71ae62fb49c1880503164ca20e5c1c71ae601a4289861f00c5071e034851300c61874ac480db8f5a2fb2034cd7100d2150c25697e917e235d45f680db0c3217346b941c5865a35ba034c0871ae212b4034418b8ab2404206dcd6f03ae31b405b818b00c635e429d8d77020e150c2568d7302b259ec06d8d751aa215342b391448317018c6b78d791afa0714696818b1d96150c99e41c583ae02e410540639ade075c6bc853b1aee35c43788835121e25540318a631af9018e0eb8d771af235bc6b88835122e218ca508c6d00ca018a0e1c0d10d41067e3d281c3033e021a0e1cbed01da4042098c82f036204c20dec1b1105207fc3f141b1804219820cdc0210fc9018e10f806280d70c64035403b839200ea05dc02103c501de18c8076812b02ec04a419180ca07d20b9c3ad126504f628a8198824305f43334067a0f6019c8454025804a020405a81bc811b420483e908f21063f7433c818500b202340188d2881d31c743d781c48027004c11f864d0eea0d5a06ec3cb0e0e1ff443f40d38352034c4b080dd276214cc2a181890386068c37880650dbe1c2a06ec1a3038206a40d880dd01a60634208822f027a239448b89790b9e06442e881bf01da05cc25681c311925ca443a88e111d2058c11288250ece1154378811b02421e7c3c3819b068603a40c3827300e20c220cdc73703b503a60c880ed02e61e7c25681c30de2066c0f581e90686061c02b80e90d2a145c29a81888337133c0c440e98f3a222c4468903108a4dec12d96010bba1472069c1a9082223ac069818d027a0702069c8cf036206a40e0972901d2066c0ed8885275e17ec069818881d310ec0ed8339038d03760d483b503b501be03280050096031c0f0803d004216442d9800300c2010404f80dd039606ac03781d50a8602f2037c005004216442d9800300c212f4020827301d22b5c2a18a948097031c025868300dd08e6261800b0a0a2152118c2312d6500961188024812b08c404a421584622b520b8c2310429013e118804e802b08c400a416d82e205b20f3c23103cd0456118811482f708c40bd423782e21c9a117c2310ab508ae0b883a2845308c4313422784622e4a110c231144108761188cd4843708c4132421984622352109c2312e5d08361188a9c841308c4b5b420382e21ea2100c1710ee107fe0b885f883fb08c4c0841fb84622bfa0fcc17113a107de11896c883e705c438040c584620312063c231018d07c61188af683db08c457e41eb846227120f4c2311385076e1188b5a83af08c45a541cf84622c920e3c23116e507160b8866e838708c45cb41c184622c020dfc231174106f61188b8a836708c45a641b184622d9a0d4c2311769068e1188bb2834308c4578419b84622c720ccc23116e906461188ba8831b08c45bf418984622e320b9c231175d05c6118841e82df061400f4161acda1b2c23f41578ba2007a0a0c6df000504fe4b78c4d0322399a054c0a9057a3b2a098c6230f0104161ee83e1020904b60cd865e8227044c063412182c61da408687170721045e023963e8227152434293db0f85039e0bf801e81c719f41db88ca81bb01244d540db80ca421a031c0b700c5030e2bb857508b502c622383f30211029ec0a82c08123) (q (ReplayFast.packedGroup 6 0x9cc0098285231251b401c927080470064928803100e2004c011856f092623e444d86372312016491c8285146e042c5289271248e489c340880d02950166009809100b100f601e80470c6e236c8918a9280b30064928800b00264234078805924726054010918924e20b2c4f482e123ea47749238281026606ca02cc0f1211a00649288031004615bc24988f9113601648c48285146e0b2c0858a5124e247d492392270d02016c0a540598032494401880230ade124c47c88510026061403f803904e651b493840398026003412691dc8047006492880030b1249c4010816f24710066009868328de130c00584b901e6214c01c81708027004cc0a9189003200841a3927124a2026c80f91130092008c846802714be23e4438837d00f202d44794023802660548c4809b203e444c00c9251004249c4455827923ba0df43a6817f1196296c0d592272ac2299a00cd33723120056889809b203e05fc00c926d0986444c009802124e20df40708683075a026c80f802d14fa47742c682990a8e1e0c17492690d7e165c07280148033444c009802124e20df4070809b203e17ec2c984c308b229f4139807b23b9004e04d9113203e48e40be8019002612e492b4013a226026c80f923902fa00b402c801323120dc4b11828513e6191c32180e1030649443df884724d220dc9ab85b5029d004e04d9113203e48e40be80130033012400f4013ac72026c80f80590942444c91c817d0306211c41b801326ae4dec34991dd052a04444cf8bd48027026c80f80592226060c4268931108e48e40be85b50b6e49a400992710b1a008a009c6852472026c80f91130e3e16744f585690032489c1ad811d23ba0a5434f94b702220bfc0094049a4a201248c480612226038cab580e30356031a030c06124e201a40358aad015e0102035c047042501a603092710092114c4f182c080c3494402491892d42162447788f9106e248444d8a3724720244846890905e6114c170924703be01849348713097a495c4c980590b6e0a64252854f03aa154a030c59b0229012631b911324a2162c0bf8069121209bc03080490432027ca4a81f70bd652840e69247081a557c541406980d6444c03b806880d7444c0bf92510b1607c4034911324a219e493884bd24ae01ac8468453090a16649344077aa9201ae9288679295a49c2034c17f24a200c42c5849711f2214447a8931302a48e445391dd02221e0c2eb404da4a200c402692710cf2125447c885111de20dc02c8193094205fc74b8589222648e44fd91890d0e04cc1bc812b248e4dbc98b8aab0502264a026c0590062008491c81851d2e064c42388510c8619f441b88f926ae462447685b7222601349344017802e1d1411b405f8322060420d402f87f60d3c57d8a0704962574049402b889a04b42224001803e00040178103000200ac6ef402f810206640178ddb01a200046ef816500be339c03a822300ca01747468069202a01dc42e885900d621d409a8fdd034e01bc0d7877680ef066402f8ce700ea01940178ddb04460222035c22310ba216443a8135035a069a034c05f09c100be0008ddf0a86378c2e78de52fd22fc404085cd005e000a02fc6b71bca000404b8dde805f066408386191bce0ef46f0402bab1617340014001803e0004001802f011d0006000935b0a9600ac040819901da03046f081971bce063c984893b110a6032017c00126b6152c0158081003e00bc00180ed0182018c6f08de7032a5314984402f805e00ae00081770332019400f8223005620bcac5951b17e2171494984a10a66355436b83df027a355c6ed81bb1bc500ae00f8de500ee379400f81991bc600ac67389a3015500ae00081772eb61894116802b04c22dbc45687bb040205b4037808280570004a8d84a12abe14cc6f194a11bce379440e8199003e088c69d84ad1bb622eca6d400180d2017c69d8001294204dc6f384ad1bb608a46f186f500560e0c035895514c501de2e8800280571adc03440019bc600042568228800300040608003005e055c6f240018102000401580811bc2063c0cb819900be34ec06780b6805703b40178002800337940568daf0ece07646f3805f1a761bcc034827308aa1e64000811b10be00ac055405f9b5e02c44178de51056379c40d806900ee378c17885b5095a376c114805f015b378407681570005017e378876704e611540cc87990002067408d8913119200ac28d80812ed655cc09b402b8332034422a8a85151201940a3818f01d603fc09281a5005602b40b4805e816f36bc03183bf036a007a058c4ad045201940588081033201dc0a38ddb01a202d407f40b180d204dc9c186b70705023e2e88de480ef21844af8de300ee52846f384ad1bb608a4094407780ee000c178801f1bc62164487885d119201a41398daf0b6a06642568ddb0a365dacab9802f1bc901de42c806b0102007c0768de1031e051c42c8daf08aa06640b1813501a202aa035c0ed1bc2378c6d784552b1652846f28de703b21d9c3cc810d0de202aa034cdaf0332339c03480ed1bc2007c09e8b210446058c05b80b100d601dc69d808f10ba216c464887d0176379c6f081990102065c0c7980c8177562c9c1865f1bca2024107982f2ae1023e00f8ce7164206646d7816300d203b409e82231bc201dc69d8065011e14cc9e980ab895a) (ReplayFast.packedGroup 6 0xa2015c067209900a603280090bea26a43da803103110096555917705ca41ea008c025266e131c03280170012000c00f8027004229d44d485f511a616140088998804b019400b801f01361a0c036950728d62b440328009000626a426382170d6e0a5c0c28785024d007661e86dd01a9000e0128065000a002400194a1003a00a49d78131010e173c0608d9f0dbe360a00ec02500ca00140048003294220ac9d787810362021c01485d1003900a60018065000a0bbc0044025800652840278025000a528406387df05825744ae380650012000c81b8b8505dd0096a5080c700ca001400480030c46013c0ac801d211e163481b401d8282035200ac0171211000e00280152942000c0248ae900ca002436f807c80070054a50806500064cdca56801d0fbe1f74229807c803b00140108003295a06c400a94a100ca0c94c19836d03f62b8402940038006528400280c70581000e03280150276528402187dd03ca000c1728365018e41ea001d4a1018e005403287df02765284001971101010056a508065005600546a581592f9e01242d38005036216a4ae8845315a2007c1e6801d1c6500560158065014a005401290e106b20dac881804302110096002801500ca52b481b9337221206c401580a529420024287801f079a009200ac02b014a01943c9801506de01540148005005e2512015d4a100ca00140158009004200d46a8811321c2283c0c882cd073243d4a2c83fb105a058201ac005302a26ba015d4a1004201240ac4029a9420eb40328113154e236c021875f220500761d68065000a002436f94731485000e00b800508a5000600e802900ca528400180170001000e00e802900ca528401580019c6e000400f81891c6a08941e980031c321aa42f440038a8612b4aaf8e2b0b96000a015c01d294200ac2a184ad2abe04fa015d4a10dd2019401586250082114c05e809f0ca600d40a980c4806b5284312801d169100aea5086e9006e007401494a10056312c60d81c1006a30ca015c065001200a4a5080390ba200aa01cc029079a0f4c0314037803a00a4a5081a91cf2383472a8035810a05aa00ec02900ca08b4a50958b105e00145f8863d252614cc2a1801d006e00fc0658039003e062403a8034807f14cc01f801701cd00fe01f8001003e38d470c822502fa17a201fc17f008900de417929317e208b431e8543003a0014ac5802900ca528401b804b002e00fa025c001031238d44c48e18807f00fc022cc3d188e30cc2c59482807f00240c0802b0b16050c6ca924b099e369a01bc82f25262fc4116863d0a860074299800500520194a508037002e00e617981dd008900de000801f031238d406f80358d6e33fa014c065294251cc0028009005229a4032800500124f2ca50875b1332234c3ed87392f5a0052018c01708a500b600f8017806200d436a809b2bda130c341800b0a12012c7ee903709e200b40bf86bf2112047c2bb8037209a19dc0908a6b0042423c00b83e905d20a0c1398783284a418a01bd5ed206e026c7ee802d00a212e44d582ab210641f48478375063500d626182390016142410a8505211500ae00180d51c8203640b581be802f0df400a4011809200140328009006a0f5c21380110fb6562c063844d058241fc99b80950afe0202008c049000a0194004803507ae109c1e38011245600dc46d803e802301240028065006a004400b98150099005e01580a68023001404880a7009200140328009006a0f5c21383c708ce2394461813b012201641bf833700721e0c2b7844d012606ac312822d2abe4e0c0e4815307ca150c4038805081e4d1c00b90990456028440c833102ee004499b856d2a0d004629987310e6a019400486730bea27c48aa84bd0022185c35e917f02aa24f202cc0650012090c172810f0582527450c403980ca005491d813b01224c4c1c2403580920014032800928e600a43ed93cb00de20cc9c180350dc21cd40408095211d00d6419938300920014032800928e64f2c0378035127e091402b86df0072068a02bc189010260549c94035a762150c2998833270601240028065001251cc01487db27960f6c06980391c6a020470c8823012a07f4068803501fd00e69d8806528e64f2c03788330466130c00282f308a6186405c890901464b34097803880530f741f08029127d01360378091062500de01b8792809352844158623000a4ebc3c04039b02a286201bc037302a0dbc254802f0062005436a946106ea231a01bc015302a0152018c00500110056018800523160c4c507801524a6116ca18809b204205fc53889a901ee00dc2a0403182be5a14810801524a6116c139829f052a48ec16c91df02fa015c0188aaf000a08440044031ad0a40848ef80570d0a00c49c58008806340849298675017e064a00ad3372316001400a80310096423a018c2e52315008e3b581088013002404d901e80270f0caea4009801201240098683098651bc005926d0a0e022c10a908c803300f416093170786024c1a795cb07b60f7453f4009803249440098023097a495c02680312472024400c9251004612f492b804d006248e4c0a918904f24774004869f2d3e23d44a8802124e216243a68273002642341709247262e0914140922702f25b443c187b30ffe03d401c81d305fa5e5a01cc44b089a100c23789fe8063))) (q (ReplayFast.packedGroup 5 0x1dda00ac00f00ca0024005924905c6462a008c00f001606440328009165a0b8ca33400f8022002c0328005001e2a9c009c0090006234a008c0650006026c00288db0042066c34086b700da00b40fb83f6801f01bc002400d80160b0410e8a92801712a4002c06500061ba40048013001660540af86b70fb6001400b8011003e0c9400783d307ad0016005815f052a5a14342981500ca004c00580052a0e116c7f29109014a003487740138016001400180652ba254f481b86e900120b9c08495c7002200cc7f291090a1e19d424a88f910a20194c0a8295014a229c877400b8006002a002c003000a002e374800a800b004c09d800300ca60540029685001201b400d80b9003d004e03280050016605483e81810012000c009908f0f0a1984093401380ca0014005981520fa000ca9e801306b641ec35b8baa8027000c03280050012002cc0a907d03021792005c2c100220194004800313664c5c0058ad1002a413400c8013135e06040a480b50037070436e81ec8027019400a904d002226cc0048019131e23d44a8800b15a219d498b8003002626a43c2877f22ee51cca4e401380ca005482680111366002400c898f11de248400593170026278c8bb85f500363cb48c295d90152460200dc9b300ca0024826850f15a205bc14b4019802226cc2c485830b1626a400c85f4802b002c00889b300ca002417280150b12160c2c589a9211600664f189ae802b019400482e50fca09cc56893171366000c00c89af003623c400a803105e6026c2d395eb0119006e032800905ca2924528837320f6004c4d4401994960604ab1400b8042006c0148065001200444d986751352162459482972d4223bc47a892112a200640139177150226bc01296dd04e60a642cd800a804b00444d989a90b12006c032800916520a5cb5088f512a200640138003004a24fa013c06505ca293483d4025803201940129176803300445948003262e0064a4e8aab004e02ca012c01113660194004904d0a1e26a400d8b29052e000c0148a81135e077c02b401b9652019400889b313ba00243708029004226a42c4897311f2226c477892102321b7406a9317052e006c4d785af1502009200dc00300ca002400889b3052e162406a89dd0cea4c5c0ef859b0032113452e8d4b089611c4237810525160fb4200802b003609cc00582e52c0641ea005d04d0dee455425e815b0015006e5b5801b07ce09f41c3833f068a048c8c2402b85324d2c1639363046900a60108011136617d42c180650012000c01485b3133100a60088065001217d44d487b513662774018858312e623d44a08951000600640158617016a) (q (ReplayFast.packedGroup 3 0x2c0078a93013a019400480030042066c20d8273096a15bc006819100be086c62586df0db200448bd8abb1fe645f4670800704210046007806500120b8c5f3923c8003003c032800b000200341898012801b0014005800f15260274006803d007605440e8822b0fca07cc04c4001800a002c0078a93013a0194008800d022e0c8400040118022005400780650012000c005819106260064a0c807311e2007406a86dd037e005c8bd917d230a22bc4b94019801e002c549820d00090046005800f1526001400c820d0021006600280471e0100460328009000600444cc4017801e019400482e3247a2924139807500ba) (ReplayFast.packedGroup 1 0xc37480050016003c549809d0462003c005800515260824023819100ca002400086e1003e008c0bf833a8003003c0058005152602741188001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36444 : (runProg 6 (evenMask 217) (s36444,get4 s36444 0) p36444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h76 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3244 63),Z6763,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),Z4146,Z7432,(R u15 Z739 15)⟩,⟨Z1481,(R Z4986 u76 76),Z1481,Z1481⟩,⟨Z2355,Z5741,Z2355,Z2355⟩⟩,⟨⟨(R Z167 u36 36),Z3455,(R Z6949 u88 88),(R Z167 u36 36)⟩,⟨Z981,Z4488,Z7591,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5129 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5958,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z378,Z3647,Z7081,Z378⟩,⟨Z1171,(R Z4750 u76 76),Z1171,Z1171⟩,⟨Z1936,Z5285,Z1936,Z1936⟩,⟨(R Z2855 u120 120),Z6170,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z3874,(R Z7207 u88 88),(R u44 Z581 44)⟩,⟨Z1310,(R Z4868 u102 102),Z1310,Z1310⟩,⟨Z2146,(R (R Z5552 u90 90) u102 102),Z2146,Z2146⟩,⟨Z3068,Z6463,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3268 63),(R Z6805 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4212,(R Z7493 u88 88),(R u15 Z761 15)⟩,⟨(R u22 Z1508 22),(R (R Z5023 u76 76) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2384,(R Z5800 u102 102),Z2384,Z2384⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z6974,(R u65 Z232 65)⟩,⟨(R u116 Z1012 116),(R Z4592 u102 102),Z7663,(R u116 Z1012 116)⟩,⟨Z1765,(R Z5163 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6007,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3697,Z7107,(R u1 Z424 1)⟩,⟨Z1192,(R Z4770 u90 90),Z1192,Z1192⟩,⟨Z2006,Z5306,Z2006,Z2006⟩,⟨(R u113 Z2947 113),Z6211,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3982,Z7238,(R u79 Z657 79)⟩,⟨Z1382,Z4888,Z1382,Z1382⟩,⟨Z2172,(R Z5575 u90 90),Z2172,Z2172⟩,⟨(R u127 Z3151 127),Z6547,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,Z6895,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4346,(R Z7515 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1542,(R (R Z5044 u76 76) u120 120),Z1542,Z1542⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5822,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩⟩,⟨⟨(R Z294 u86 86),Z3564,Z7000,(R Z294 u86 86)⟩,⟨(R u22 Z1077 22),Z4648,Z7728,(R u22 Z1077 22)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5211,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2727 113),Z6063,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z472,Z3746,Z7148,Z472⟩,⟨Z1259,Z4807,Z1259,Z1259⟩,⟨(R Z2053 u36 36),(R Z5461 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2988,(R Z6294 u88 88),Z2988,Z2988⟩⟩,⟨⟨Z695,Z4044,Z7270,Z695⟩,⟨Z1404,(R Z4914 u76 76),Z1404,Z1404⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5635 u120 120),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3200,Z6627,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,Z6916,(R u65 Z117 65)⟩,⟨Z948,(R Z4396 u90 90),(R Z7546 u88 88),Z948⟩,⟨Z1606,Z5072,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z5846,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3614,(R Z7039 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1093 22),(R Z4728 u120 120),Z7774,(R u22 Z1093 22)⟩,⟨(R Z1918 u102 102),Z5245,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2773 22),(R Z6115 u88 88),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z512,Z3832,(R Z7188 u88 88),Z512⟩,⟨Z1294,Z4831,Z1294,Z1294⟩,⟨Z2121,(R (R Z5518 u90 90) u120 120),Z2121,Z2121⟩,⟨(R Z3017 u90 90),(R Z6374 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z717,(R Z4094 u76 76),Z7336,Z717⟩,⟨Z1438,(R Z4953 u76 76),Z1438,Z1438⟩,⟨Z2317,(R Z5720 u102 102),Z2317,Z2317⟩,⟨Z3223,Z6729,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3250 127),Z6772,(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4160,Z7437,(R u79 Z744 79)⟩,⟨Z1495,(R Z4995 u76 76),Z1495,Z1495⟩,⟨Z2365,(R Z5750 u120 120),Z2365,Z2365⟩⟩,⟨⟨(R u100 Z180 100),Z3462,(R Z6953 u88 88),(R u100 Z180 100)⟩,⟨Z991,(R Z4519 u102 102),Z7622,Z991⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5139 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z5966,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z390,Z3663,(R Z7085 u88 88),Z390⟩,⟨(R Z1179 u88 88),Z4755,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1940,Z5291,Z1940,Z1940⟩,⟨(R Z2882 u52 52),Z6182,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z618,Z3878,(R Z7213 u88 88),Z618⟩,⟨Z1343,(R (R Z4873 u102 102) u120 120),Z1343,Z1343⟩,⟨(R u44 Z2150 44),(R (R Z5557 u90 90) u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u116 Z3099 116),Z6487,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3291 127),Z6827,Z35⟩,⟨(R u79 Z786 79),Z4248,(R Z7500 u88 88),(R u79 Z786 79)⟩,⟨Z1512,(R (R Z5028 u76 76) u102 102),Z1512,Z1512⟩,⟨Z2393,(R Z5805 u102 102),Z2393,Z2393⟩⟩,⟨⟨(R u65 Z239 65),Z3528,Z6980,(R u65 Z239 65)⟩,⟨(R u22 Z1025 22),(R Z4600 u102 102),Z7688,(R u22 Z1025 22)⟩,⟨(R Z1789 u36 36),Z5167,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6027,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3704,Z7119,(R u65 Z437 65)⟩,⟨(R u22 Z1196 22),Z4776,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R Z2024 u111 111),(R Z5418 u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2956 113),Z6230,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z669,(R Z3996 u90 90),Z7242,Z669⟩,⟨Z1392,Z4893,Z1392,Z1392⟩,⟨Z2182,(R (R Z5584 u90 90) u120 120),Z2182,Z2182⟩,⟨(R u127 Z3162 127),Z6566,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z6901,(R u65 Z67 65)⟩,⟨Z888,(R Z4358 u120 120),(R Z7521 u88 88),Z888⟩,⟨(R Z1550 u86 86),(R (R Z5054 u76 76) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2515 49),Z5827,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3575,Z7009,(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1081 22),Z4668,Z7741,(R u22 Z1081 22)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5222 u90 90),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u113 Z2738 113),Z6075,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z482,Z3765,Z7161,Z482⟩,⟨Z1274,(R Z4813 u90 90),Z1274,Z1274⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5481,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z2992,Z6315,Z2992,Z2992⟩⟩,⟨⟨Z703,(R Z4052 u76 76),Z7288,Z703⟩,⟨Z1408,(R (R Z4923 u76 76) u90 90),Z1408,Z1408⟩,⟨(R Z2241 u111 111),Z5656,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3208,Z6659,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3410,(R Z6932 u88 88),(R u65 Z128 65)⟩,⟨Z964,(R Z4414 u90 90),(R Z7555 u88 88),Z964⟩,⟨Z1629,(R Z5099 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R Z5854 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z353,Z3618,Z7047,Z353⟩,⟨(R u22 Z1097 22),(R Z4736 u76 76),Z7807,(R u22 Z1097 22)⟩,⟨Z1923,Z5260,Z1923,Z1923⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6130,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z529 15),Z3848,Z7193,(R u15 Z529 15)⟩,⟨Z1298,Z4838,Z1298,Z1298⟩,⟨Z2133,(R (R Z5529 u90 90) u120 120),Z2133,Z2133⟩,⟨(R u63 Z3031 63),(R Z6387 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z721,(R Z4100 u76 76),(R Z7400 u88 88),Z721⟩,⟨(R Z1445 u76 76),(R (R Z4963 u76 76) u120 120),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2327,Z5725,Z2327,Z2327⟩,⟨Z3227,Z6736,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3256 127),Z6791,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4180 u120 120),Z7460,(R u79 Z749 79)⟩,⟨Z1500,(R Z5005 u76 76),Z1500,Z1500⟩,⟨(R Z2369 u48 48),(R Z5790 u102 102),(R Z2369 u48 48),(R Z2369 u48 48)⟩⟩,⟨⟨Z194,Z3467,Z6959,Z194⟩,⟨Z998,Z4528,Z7641,Z998⟩,⟨(R Z1733 u36 36),(R Z5145 u120 120),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2577 113),(R Z5975 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z401,Z3682,(R Z7091 u88 88),Z401⟩,⟨(R u22 Z1184 22),Z4760,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z1944,Z5296,Z1944,Z1944⟩,⟨Z2912,Z6195,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z630 15),Z3882,Z7218,(R u15 Z630 15)⟩,⟨Z1364,Z4877,Z1364,Z1364⟩,⟨Z2154,(R (R Z5563 u90 90) u120 120),Z2154,Z2154⟩,⟨(R u116 Z3112 116),Z6499,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3297 127),Z6846,(R u1 Z39 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4320,(R Z7504 u88 88),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1516,(R (R Z5033 u76 76) u120 120),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z258,Z3534,Z6986,Z258⟩,⟨Z1064,(R Z4620 u102 102),Z7696,Z1064⟩,⟨(R u100 Z1799 100),Z5172,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6035,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,Z7126,(R u65 Z447 65)⟩,⟨Z1200,(R Z4781 u120 120),Z1200,Z1200⟩,⟨(R Z2029 u111 111),(R (R Z5428 u90 90) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2969,Z6246,Z2969,Z2969⟩⟩,⟨⟨Z681,(R Z4016 u102 102),Z7249,Z681⟩,⟨Z1396,(R Z4901 u120 120),Z1396,Z1396⟩,⟨Z2187,Z5600,Z2187,Z2187⟩,⟨(R u127 Z3166 127),Z6579,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z6906,(R u65 Z71 65)⟩,⟨Z917,Z4366,(R Z7529 u88 88),Z917⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5062,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z5835 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3585,Z7015,(R u15 Z309 15)⟩,⟨(R u22 Z1085 22),(R Z4684 u120 120),Z7747,(R u22 Z1085 22)⟩,⟨Z1879,(R Z5229 u90 90),Z1879,Z1879⟩,⟨(R u113 Z2745 113),Z6093,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z492,Z3792,Z7172,Z492⟩,⟨(R Z1285 u90 90),(R Z4819 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2105,Z5489,Z2105,Z2105⟩,⟨Z3003,Z6347,Z3003,Z3003⟩⟩,⟨⟨Z708,(R Z4072 u76 76),(R Z7307 u88 88),Z708⟩,⟨Z1412,(R Z4929 u76 76),Z1412,Z1412⟩,⟨(R u44 Z2258 44),(R Z5673 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3214,Z6695,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3420,Z6937,Z141⟩,⟨Z969,(R Z4436 u102 102),(R Z7566 u88 88),Z969⟩,⟨Z1645,(R Z5108 u90 90),Z1645,Z1645⟩,⟨Z2541,(R Z5861 u120 120),Z2541,Z2541⟩⟩,⟨⟨Z366,Z3633,Z7055,Z366⟩,⟨Z1129,(R Z4740 u76 76),Z7828,Z1129⟩,⟨Z1928,(R Z5265 u120 120),Z1928,Z1928⟩,⟨(R u63 Z2814 63),Z6139,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3860,Z7198,(R u79 Z551 79)⟩,⟨Z1302,Z4847,Z1302,Z1302⟩,⟨(R u44 Z2137 44),(R Z5534 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),(R Z6399 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4116 u76 76),(R Z7404 u88 88),(R u15 Z727 15)⟩,⟨Z1454,(R (R Z4972 u76 76) u90 90),Z1454,Z1454⟩,⟨(R Z2342 u111 111),Z5730,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3233 63),Z6749,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R Z3263 u111 111) 127),(R Z6796 u88 88),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4200 u90 90),Z7488,(R (R u79 Z757 79) u111 111)⟩,⟨Z1504,(R Z5010 u76 76),Z1504,Z1504⟩,⟨(R u112 Z2375 112),(R Z5795 u102 102),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,Z6969,(R u65 Z221 65)⟩,⟨(R u116 Z1005 116),(R Z4544 u120 120),Z7646,(R u116 Z1005 116)⟩,⟨Z1737,(R Z5158 u102 102),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5991,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z405 u88 88),Z3689,Z7096,(R Z405 u88 88)⟩,⟨Z1188,(R Z4765 u120 120),Z1188,Z1188⟩,⟨Z2001,Z5301,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6203,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3886,Z7229,(R u79 Z646 79)⟩,⟨Z1371,Z4883,Z1371,Z1371⟩,⟨Z2168,(R Z5570 u90 90),Z2168,Z2168⟩,⟨(R u63 Z3127 63),Z6535,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z6889,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4334 u102 102),(R Z7510 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u22 Z1520 22),(R (R Z5039 u76 76) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z5817,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩⟩,⟨⟨(R u22 Z263 22),Z3540,Z6994,(R u22 Z263 22)⟩,⟨(R Z1071 u86 86),Z4628,Z7710,(R Z1071 u86 86)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5180 u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R u116 Z2695 116) u120 120),Z6050,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨Z455,Z3739,Z7133,Z455⟩,⟨Z1236,Z4800,Z1236,Z1236⟩,⟨Z2040,(R Z5451 u120 120),Z2040,Z2040⟩,⟨Z2981,Z6267,Z2981,Z2981⟩⟩,⟨⟨Z691,Z4028,Z7263,Z691⟩,⟨Z1400,(R (R Z4907 u76 76) u90 90),Z1400,Z1400⟩,⟨(R u44 Z2192 44),(R Z5618 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3196,Z6603,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,Z6910,(R u1 Z92 1)⟩,⟨Z938,(R Z4378 u90 90),(R Z7539 u88 88),Z938⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5067,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),(R Z5840 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3593,Z7026,(R u79 Z328 79)⟩,⟨(R u22 Z1089 22),Z4704,Z7758,(R u22 Z1089 22)⟩,⟨Z1894,Z5236,Z1894,Z1894⟩,⟨(R u22 Z2766 22),Z6102,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3828,Z7177,(R (R Z508 u76 76) u90 90)⟩,⟨Z1290,(R Z4824 u90 90),Z1290,Z1290⟩,⟨Z2110,(R Z5507 u120 120),Z2110,Z2110⟩,⟨(R Z3013 u90 90),(R Z6362 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z712,(R (R Z4086 u76 76) u102 102),(R Z7311 u88 88),Z712⟩,⟨Z1418,(R (R Z4934 u76 76) u120 120),Z1418,Z1418⟩,⟨Z2295,(R Z5705 u120 120),Z2295,Z2295⟩,⟨Z3219,Z6713,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,Z6945,(R Z163 u36 36)⟩,⟨Z973,Z4464,Z7572,Z973⟩,⟨(R Z1656 u88 88),(R Z5114 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),(R Z5872 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z374,Z3641,Z7070,Z374⟩,⟨Z1153,(R Z4745 u76 76),Z1153,Z1153⟩,⟨Z1932,(R Z5278 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z6155,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z562 u76 76),Z3864,(R Z7203 u88 88),(R Z562 u76 76)⟩,⟨Z1306,Z4853,Z1306,Z1306⟩,⟨Z2141,(R (R Z5539 u90 90) u120 120),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z6423,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4134 u90 90),Z7412,(R u15 Z732 15)⟩,⟨Z1471,(R (R Z4978 u76 76) u90 90),Z1471,Z1471⟩,⟨(R Z2347 u111 111),Z5736,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),Z6753,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3247 63),(R Z6765 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4148,Z7434,(R u15 Z741 15)⟩,⟨Z1482,(R (R Z4988 u76 76) u120 120),Z1482,Z1482⟩,⟨Z2356,(R Z5744 u120 120),Z2356,Z2356⟩⟩,⟨⟨Z173,Z3456,(R Z6950 u88 88),Z173⟩,⟨Z982,Z4492,Z7597,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5135 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5959,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z379,Z3649,(R Z7082 u88 88),Z379⟩,⟨Z1174,Z4751,Z1174,Z1174⟩,⟨Z1937,Z5287,Z1937,Z1937⟩,⟨Z2875,Z6174,Z2875,Z2875⟩⟩,⟨⟨(R u44 Z583 44),Z3875,(R Z7208 u88 88),(R u44 Z583 44)⟩,⟨Z1311,(R Z4869 u102 102),Z1311,Z1311⟩,⟨(R u44 Z2147 44),(R (R Z5553 u90 90) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z6466,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),Z6817,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4224,(R Z7494 u88 88),(R u15 Z763 15)⟩,⟨(R u22 Z1509 22),(R (R Z5024 u76 76) u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u112 Z2386 112),(R Z5801 u102 102),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3508,Z6975,(R u65 Z233 65)⟩,⟨(R u116 Z1016 116),(R Z4594 u102 102),Z7665,(R u116 Z1016 116)⟩,⟨(R Z1786 u36 36),(R Z5164 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3699,Z7116,(R u1 Z426 1)⟩,⟨(R u22 Z1193 22),Z4772,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2007,(R Z5310 u120 120),Z2007,Z2007⟩,⟨(R u113 Z2952 113),Z6218,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3984,Z7239,(R u79 Z658 79)⟩,⟨Z1388,Z4889,Z1388,Z1388⟩,⟨Z2179,(R (R Z5578 u90 90) u120 120),Z2179,Z2179⟩,⟨(R u127 Z3152 127),Z6555,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z6897,(R u65 Z64 65)⟩,⟨Z864,Z4348,(R Z7516 u88 88),Z864⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5046 u76 76),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),Z5823,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3566,Z7001,(R Z295 u102 102)⟩,⟨(R u22 Z1078 22),Z4652,Z7732,(R u22 Z1078 22)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5213 u102 102),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u113 Z2731 113),Z6067,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z475,Z3747,Z7150,Z475⟩,⟨Z1260,(R Z4810 u120 120),Z1260,Z1260⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5462,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z2989,Z6302,Z2989,Z2989⟩⟩,⟨⟨Z696,Z4045,Z7276,Z696⟩,⟨Z1405,(R Z4915 u76 76),Z1405,Z1405⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5650 u120 120),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3201,Z6631,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,(R Z6918 u88 88),(R u65 Z118 65)⟩,⟨Z950,(R Z4400 u90 90),(R Z7548 u88 88),Z950⟩,⟨Z1617,(R Z5088 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2534 113),(R Z5850 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3615,Z7041,(R u79 Z343 79)⟩,⟨(R u22 Z1094 22),Z4732,Z7792,(R u22 Z1094 22)⟩,⟨(R Z1919 u102 102),(R Z5255 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6118,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z518 15),Z3842,Z7190,(R u15 Z518 15)⟩,⟨Z1295,(R Z4835 u120 120),Z1295,Z1295⟩,⟨Z2122,(R Z5519 u90 90),Z2122,Z2122⟩,⟨Z3018,(R Z6375 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z718,(R Z4095 u76 76),Z7351,Z718⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4955 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2318,(R (R Z5722 u102 102) u120 120),Z2318,Z2318⟩,⟨Z3224,Z6731,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3252 127),(R Z6779 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4164,Z7442,(R u79 Z745 79)⟩,⟨Z1496,(R (R Z4999 u76 76) u120 120),Z1496,Z1496⟩,⟨Z2366,(R Z5751 u120 120),Z2366,Z2366⟩⟩,⟨⟨(R u100 Z183 100),Z3463,(R Z6955 u88 88),(R u100 Z183 100)⟩,⟨(R Z992 u52 52),(R Z4520 u102 102),Z7628,(R Z992 u52 52)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5141,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),Z5967,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z392,Z3665,(R Z7087 u88 88),Z392⟩,⟨(R Z1180 u88 88),Z4756,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z1941,Z5292,Z1941,Z1941⟩,⟨Z2883,Z6186,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z619 15),Z3879,(R Z7214 u88 88),(R u15 Z619 15)⟩,⟨Z1345,(R Z4874 u102 102),Z1345,Z1345⟩,⟨(R u44 Z2151 44),(R (R Z5558 u90 90) u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3101,Z6491,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u112 Z3293 112) 127),Z6828,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4252,(R Z7501 u88 88),(R u79 Z787 79)⟩,⟨Z1513,(R Z5029 u76 76),Z1513,Z1513⟩,⟨(R Z2399 u102 102),(R Z5806 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z247,Z3530,Z6982,Z247⟩,⟨(R u22 Z1031 22),(R Z4604 u102 102),Z7689,(R u22 Z1031 22)⟩,⟨Z1791,(R Z5169 u120 120),Z1791,Z1791⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6030,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3706,Z7120,(R u65 Z440 65)⟩,⟨(R u22 Z1197 22),Z4777,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2025 u111 111),(R Z5419 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2958 113),Z6231,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z671,Z4000,Z7244,Z671⟩,⟨Z1393,(R Z4895 u120 120),Z1393,Z1393⟩,⟨(R Z2183 u108 108),(R (R Z5585 u90 90) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3163 127),Z6567,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z6902,(R u65 Z68 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4360 u120 120),(R Z7523 u88 88),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5055 u76 76) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),(R Z5829 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3577,Z7010,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),Z4672,Z7742,(R u22 Z1082 22)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5224 u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2739 113),Z6078,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z483,Z3773,Z7162,Z483⟩,⟨Z1280,(R Z4815 u90 90),Z1280,Z1280⟩,⟨Z2083,Z5483,Z2083,Z2083⟩,⟨Z2994,Z6319,Z2994,Z2994⟩⟩,⟨⟨Z705,(R Z4056 u76 76),Z7292,Z705⟩,⟨Z1409,(R Z4924 u76 76),Z1409,Z1409⟩,⟨(R u44 Z2245 44),(R Z5660 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3210,Z6667,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,Z6933,(R u65 Z129 65)⟩,⟨Z965,(R Z4416 u90 90),(R Z7556 u88 88),Z965⟩,⟨Z1630,(R Z5103 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2538 113),Z5855,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z356,Z3619,Z7051,Z356⟩,⟨(R u22 Z1098 22),(R (R Z4737 u76 76) u90 90),Z7813,(R u22 Z1098 22)⟩,⟨Z1925,Z5261,Z1925,Z1925⟩,⟨(R (R Z2804 u86 86) u102 102),Z6131,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z530 15),Z3849,Z7194,(R u15 Z530 15)⟩,⟨Z1299,(R Z4840 u102 102),Z1299,Z1299⟩,⟨Z2134,(R Z5530 u90 90),Z2134,Z2134⟩,⟨(R u63 Z3036 63),(R Z6394 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z722,(R Z4104 u76 76),(R Z7401 u88 88),Z722⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z4966 u76 76) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2329,Z5726,Z2329,Z2329⟩,⟨Z3228,Z6746,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3257 127),(R Z6793 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4184,Z7472,(R u79 Z751 79)⟩,⟨Z1501,(R Z5006 u76 76),Z1501,Z1501⟩,⟨(R Z2370 u48 48),(R Z5791 u102 102),(R Z2370 u48 48),(R Z2370 u48 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3488,Z6960,(R u1 Z201 1)⟩,⟨Z999,Z4532,Z7642,Z999⟩,⟨(R Z1734 u36 36),Z5146,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2594,Z5978,Z2594,Z2594⟩⟩,⟨⟨(R Z402 u88 88),Z3684,(R Z7093 u88 88),(R Z402 u88 88)⟩,⟨(R u22 Z1185 22),Z4761,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z1977,Z5297,Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6198,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z631 15),Z3883,Z7221,(R u15 Z631 15)⟩,⟨Z1366,Z4878,Z1366,Z1366⟩,⟨Z2155,(R Z5564 u90 90),Z2155,Z2155⟩,⟨(R u116 Z3115 116),Z6503,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u112 Z3300 112) 127),Z6861,(R u1 Z40 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4322,(R Z7505 u88 88),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u22 Z1517 22),(R Z5035 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u112 Z2494 112),(R (R Z5814 u102 102) u120 120),(R u112 Z2494 112),(R u112 Z2494 112)⟩⟩,⟨⟨(R u22 Z259 22),Z3536,Z6990,(R u22 Z259 22)⟩,⟨Z1065,Z4622,Z7697,Z1065⟩,⟨Z1808,(R Z5175 u120 120),Z1808,Z1808⟩,⟨(R u116 Z2688 116),Z6042,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,Z7127,(R u65 Z449 65)⟩,⟨Z1201,Z4782,Z1201,Z1201⟩,⟨Z2030,(R Z5429 u90 90),Z2030,Z2030⟩,⟨Z2977,Z6254,Z2977,Z2977⟩⟩,⟨⟨Z688,Z4020,Z7253,Z688⟩,⟨Z1397,(R Z4902 u120 120),Z1397,Z1397⟩,⟨(R Z2188 u108 108),Z5603,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3177,Z6587,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z87,Z3363,Z6907,Z87⟩,⟨Z922,Z4368,(R Z7530 u88 88),Z922⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5064 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5836 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3586,Z7016,(R u15 Z315 15)⟩,⟨(R u22 Z1086 22),Z4688,Z7752,(R u22 Z1086 22)⟩,⟨Z1880,(R (R Z5232 u90 90) u120 120),Z1880,Z1880⟩,⟨Z2750,Z6095,Z2750,Z2750⟩⟩,⟨⟨Z503,Z3823,Z7173,Z503⟩,⟨(R Z1286 u90 90),(R Z4820 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2107,(R Z5491 u120 120),Z2107,Z2107⟩,⟨Z3005,(R Z6350 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z709,(R Z4076 u76 76),(R Z7308 u88 88),Z709⟩,⟨Z1413,(R Z4930 u76 76),Z1413,Z1413⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5678 u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3215,Z6699,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z147,Z3433,Z6939,Z147⟩,⟨Z970,Z4444,Z7567,Z970⟩,⟨(R Z1653 u88 88),(R Z5109 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2546 49),Z5862,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z369,Z3635,Z7057,Z369⟩,⟨Z1130,(R (R Z4742 u76 76) u102 102),Z7839,Z1130⟩,⟨Z1929,Z5266,Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6143,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3861,Z7200,(R u79 Z555 79)⟩,⟨Z1303,Z4848,Z1303,Z1303⟩,⟨(R u44 Z2138 44),(R Z5535 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),Z6406,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4120 u76 76),(R Z7407 u88 88),(R u15 Z728 15)⟩,⟨Z1468,(R (R Z4973 u76 76) u90 90),Z1468,Z1468⟩,⟨(R Z2343 u111 111),Z5731,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3234 63),(R Z6750 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3264,(R Z6799 u88 88),(R u65 Z27 65)⟩,⟨Z758,Z4204,(R Z7489 u88 88),Z758⟩,⟨(R u22 Z1505 22),(R Z5011 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u112 Z2377 112),(R Z5796 u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,Z6971,(R u65 Z225 65)⟩,⟨(R u116 Z1006 116),Z4548,Z7648,(R u116 Z1006 116)⟩,⟨(R u100 Z1752 100),(R Z5159 u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5995,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z406,Z3690,Z7098,Z406⟩,⟨Z1189,Z4766,Z1189,Z1189⟩,⟨Z2002,Z5302,Z2002,Z2002⟩,⟨(R u113 Z2940 113),Z6206,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3915,Z7231,(R u79 Z647 79)⟩,⟨Z1375,Z4884,Z1375,Z1375⟩,⟨Z2169,(R Z5571 u90 90),Z2169,Z2169⟩,⟨(R u63 Z3128 63),Z6539,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z6891,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4336 u102 102),(R Z7511 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1529,(R Z5040 u76 76),Z1529,Z1529⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5818,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩⟩,⟨⟨(R u22 Z267 22),Z3543,Z6995,(R u22 Z267 22)⟩,⟨(R Z1072 u86 86),(R Z4640 u120 120),Z7711,(R Z1072 u86 86)⟩,⟨(R u100 Z1848 100),(R Z5184 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,Z6054,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3741,Z7135,Z459⟩,⟨Z1238,Z4801,Z1238,Z1238⟩,⟨Z2046,(R Z5455 u102 102),Z2046,Z2046⟩,⟨Z2983,Z6279,Z2983,Z2983⟩⟩,⟨⟨Z692,Z4032,Z7264,Z692⟩,⟨Z1401,(R Z4910 u76 76),Z1401,Z1401⟩,⟨(R u44 Z2193 44),(R (R Z5622 u102 102) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3197,Z6607,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z6911,(R u1 Z104 1)⟩,⟨Z940,(R Z4380 u90 90),(R Z7542 u88 88),Z940⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z5841,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3594,Z7032,(R u79 Z331 79)⟩,⟨(R u22 Z1090 22),Z4708,Z7764,(R u22 Z1090 22)⟩,⟨Z1896,(R Z5238 u102 102),Z1896,Z1896⟩,⟨Z2767,Z6103,Z2767,Z2767⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3829,Z7178,(R (R Z509 u76 76) u90 90)⟩,⟨Z1291,(R Z4825 u90 90),Z1291,Z1291⟩,⟨Z2112,(R Z5509 u90 90),Z2112,Z2112⟩,⟨(R Z3014 u90 90),(R Z6363 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z714,(R (R Z4088 u76 76) u102 102),(R Z7313 u88 88),Z714⟩,⟨Z1425,(R Z4935 u76 76),Z1425,Z1425⟩,⟨Z2300,(R Z5717 u102 102),Z2300,Z2300⟩,⟨Z3220,Z6714,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3451,(R Z6946 u88 88),(R Z164 u36 36)⟩,⟨Z975,Z4468,Z7576,Z975⟩,⟨(R Z1657 u88 88),(R Z5118 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2550 49),Z5887,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z375,Z3642,Z7073,Z375⟩,⟨Z1154,(R Z4746 u76 76),Z1154,Z1154⟩,⟨Z1933,(R (R Z5282 u102 102) u120 120),Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6163,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u44 Z574 44),Z3866,(R Z7204 u88 88),(R u44 Z574 44)⟩,⟨Z1307,(R Z4856 u120 120),Z1307,Z1307⟩,⟨Z2142,(R Z5540 u90 90),Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6443,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4136 u90 90),Z7423,(R u15 Z734 15)⟩,⟨Z1478,(R Z4980 u76 76),Z1478,Z1478⟩,⟨Z2348,Z5737,Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z6754,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3248 127),Z6767,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4156 u102 102),Z7435,(R u79 Z742 79)⟩,⟨Z1492,(R Z4989 u76 76),Z1492,Z1492⟩,⟨Z2357,Z5745,Z2357,Z2357⟩⟩,⟨⟨(R u100 Z174 100),Z3458,(R Z6951 u88 88),(R u100 Z174 100)⟩,⟨Z984,(R Z4517 u102 102),Z7604,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5962,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z380,Z3651,(R Z7083 u88 88),Z380⟩,⟨(R Z1176 u88 88),Z4753,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z1938,(R Z5289 u120 120),Z1938,Z1938⟩,⟨(R Z2880 u52 52),(R Z6178 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u44 Z585 44),Z3876,(R Z7209 u88 88),(R u44 Z585 44)⟩,⟨Z1314,(R Z4870 u102 102),Z1314,Z1314⟩,⟨(R u44 Z2148 44),(R (R Z5554 u90 90) u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6467,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3271 63),Z6818,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4232,(R Z7495 u88 88),(R u15 Z764 15)⟩,⟨Z1510,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1510,Z1510⟩,⟨(R u112 Z2387 112),(R Z5802 u102 102),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3510,Z6976,(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),(R Z4596 u102 102),Z7671,(R Z1017 u88 88)⟩,⟨(R Z1787 u36 36),Z5165,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),Z6023,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z429,Z3701,Z7117,Z429⟩,⟨(R u22 Z1194 22),Z4773,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2013,(R Z5311 u120 120),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z6226,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3990,Z7240,(R u79 Z659 79)⟩,⟨Z1389,(R Z4891 u120 120),Z1389,Z1389⟩,⟨Z2180,(R Z5579 u90 90),Z2180,Z2180⟩,⟨(R u127 Z3153 127),Z6562,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z6899,(R u65 Z65 65)⟩,⟨(R u22 Z875 22),Z4350,(R Z7518 u88 88),(R u22 Z875 22)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5048 u76 76) u120 120),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2510 49),(R Z5825 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3572,Z7007,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1079 22),Z4656,Z7733,(R u22 Z1079 22)⟩,⟨(R u100 Z1857 100),(R Z5219 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2732 113),Z6069,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z478,Z3756,Z7152,Z478⟩,⟨Z1261,Z4811,Z1261,Z1261⟩,⟨(R u100 Z2063 100),(R Z5474 u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2990,Z6310,Z2990,Z2990⟩⟩,⟨⟨Z697,Z4047,Z7281,Z697⟩,⟨Z1406,(R (R Z4918 u76 76) u120 120),Z1406,Z1406⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5651 u120 120),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3202,Z6639,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3405,Z6923,(R u65 Z126 65)⟩,⟨Z951,(R Z4404 u90 90),(R Z7550 u88 88),Z951⟩,⟨Z1627,(R Z5093 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2535 113),(R Z5851 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3616,Z7042,(R u79 Z344 79)⟩,⟨(R u22 Z1095 22),(R Z4733 u76 76),Z7801,(R u22 Z1095 22)⟩,⟨(R Z1920 u102 102),Z5256,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6122,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z3843,Z7191,(R u15 Z519 15)⟩,⟨Z1296,Z4836,Z1296,Z1296⟩,⟨Z2130,(R Z5521 u90 90),Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R Z6378 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z719,(R Z4096 u76 76),Z7368,Z719⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4957 u76 76) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2319,(R Z5723 u102 102),Z2319,Z2319⟩,⟨Z3225,(R Z6734 u88 88),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3253 127),Z6781,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4168,Z7443,(R u79 Z747 79)⟩,⟨Z1497,(R (R Z5003 u76 76) u102 102),Z1497,Z1497⟩,⟨Z2367,Z5752,Z2367,Z2367⟩⟩,⟨⟨(R u100 Z186 100),Z3464,(R Z6957 u88 88),(R u100 Z186 100)⟩,⟨(R Z995 u52 52),Z4522,Z7632,(R Z995 u52 52)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5973 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z394,Z3666,(R Z7088 u88 88),Z394⟩,⟨Z1181,Z4757,Z1181,Z1181⟩,⟨Z1942,Z5293,Z1942,Z1942⟩,⟨(R Z2884 u52 52),Z6190,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u15 Z621 15),Z3880,Z7215,(R u15 Z621 15)⟩,⟨Z1362,(R Z4875 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2152 44),(R Z5559 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u116 Z3106 116),Z6494,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3294 127),Z6837,(R u1 Z37 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4314 u90 90),(R Z7502 u88 88),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u22 Z1514 22),(R Z5030 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5808 u102 102) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z249,Z3531,Z6983,Z249⟩,⟨(R u22 Z1032 22),(R (R Z4612 u102 102) u120 120),Z7691,(R u22 Z1032 22)⟩,⟨(R u100 Z1796 100),Z5170,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2682 116),Z6031,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3725,Z7122,(R u65 Z441 65)⟩,⟨(R u22 Z1198 22),Z4778,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2027 u111 111),(R Z5420 u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2961,(R Z6238 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z676,Z4006,Z7246,Z676⟩,⟨Z1394,Z4896,Z1394,Z1394⟩,⟨(R Z2184 u108 108),(R Z5586 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3164 127),Z6571,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R Z6903 u88 88),(R u65 Z69 65)⟩,⟨(R Z914 u90 90),Z4362,(R Z7524 u88 88),(R Z914 u90 90)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5056 u76 76),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2522 49),Z5830,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3578,Z7012,(R u15 Z305 15)⟩,⟨(R u22 Z1083 22),Z4676,Z7744,(R u22 Z1083 22)⟩,⟨Z1871,(R (R Z5226 u90 90) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6079,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z484,Z3774,Z7168,Z484⟩,⟨(R Z1282 u90 90),(R (R Z4817 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2084,Z5486,Z2084,Z2084⟩,⟨Z2997,Z6323,Z2997,Z2997⟩⟩,⟨⟨Z706,(R Z4062 u76 76),(R Z7293 u88 88),Z706⟩,⟨Z1410,(R Z4926 u76 76),Z1410,Z1410⟩,⟨(R u44 Z2246 44),Z5661,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3212,Z6670,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,Z6934,(R u65 Z130 65)⟩,⟨Z966,(R Z4420 u90 90),(R Z7562 u88 88),Z966⟩,⟨Z1631,(R Z5104 u90 90),Z1631,Z1631⟩,⟨(R u113 Z2539 113),Z5856,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z359,Z3620,Z7052,Z359⟩,⟨(R u22 Z1101 22),(R Z4738 u76 76),Z7817,(R u22 Z1101 22)⟩,⟨Z1926,Z5262,Z1926,Z1926⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6134,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3854,Z7195,(R u15 Z531 15)⟩,⟨Z1300,Z4842,Z1300,Z1300⟩,⟨Z2135,(R Z5531 u90 90),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6395 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z723,(R (R Z4110 u76 76) u120 120),(R Z7402 u88 88),Z723⟩,⟨Z1447,(R (R Z4968 u76 76) u90 90),Z1447,Z1447⟩,⟨Z2330,Z5727,Z2330,Z2330⟩,⟨Z3229,Z6747,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3259 127),(R Z6794 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4188,Z7477,(R u79 Z752 79)⟩,⟨(R u22 Z1502 22),(R Z5007 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2371 u48 48),(R (R Z5793 u102 102) u120 120),(R Z2371 u48 48),(R Z2371 u48 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3489,Z6962,(R u1 Z213 1)⟩,⟨(R u116 Z1000 116),Z4536,Z7644,(R u116 Z1000 116)⟩,⟨(R Z1735 u36 36),Z5147,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),Z5983,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3686,(R Z7094 u88 88),(R Z403 u88 88)⟩,⟨(R u22 Z1186 22),Z4762,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z1978,Z5298,Z1978,Z1978⟩,⟨(R u49 Z2921 49),Z6199,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3884,Z7225,(R u15 Z634 15)⟩,⟨Z1369,Z4881,Z1369,Z1369⟩,⟨Z2156,(R Z5565 u90 90),Z2156,Z2156⟩,⟨(R Z3120 u108 108),Z6507,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z6884,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4326,(R Z7506 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u22 Z1518 22),(R Z5036 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u112 Z2495 112),(R (R Z5815 u102 102) u120 120),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u22 Z261 22),Z3538,Z6991,(R u22 Z261 22)⟩,⟨Z1069,Z4624,Z7703,Z1069⟩,⟨Z1817,Z5177,Z1817,Z1817⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6046 u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3735,Z7129,(R u65 Z450 65)⟩,⟨Z1202,Z4783,Z1202,Z1202⟩,⟨Z2033,(R Z5430 u90 90),Z2033,Z2033⟩,⟨Z2978,Z6255,Z2978,Z2978⟩⟩,⟨⟨Z689,Z4022,Z7255,Z689⟩,⟨Z1398,Z4903,Z1398,Z1398⟩,⟨Z2189,(R Z5605 u120 120),Z2189,Z2189⟩,⟨Z3194,Z6595,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3365,Z6908,Z88⟩,⟨Z925,(R Z4372 u90 90),(R Z7532 u88 88),Z925⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5065,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z5837,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3589,Z7020,(R u15 Z318 15)⟩,⟨(R u22 Z1087 22),Z4692,Z7755,(R u22 Z1087 22)⟩,⟨Z1892,(R Z5233 u90 90),Z1892,Z1892⟩,⟨Z2753,Z6098,Z2753,Z2753⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3826,(R Z7174 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1287,(R Z4821 u90 90),Z1287,Z1287⟩,⟨Z2108,(R Z5496 u120 120),Z2108,Z2108⟩,⟨Z3008,(R Z6354 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z710,(R Z4080 u76 76),(R Z7309 u88 88),Z710⟩,⟨Z1414,(R Z4931 u76 76),Z1414,Z1414⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5688,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3216,Z6710,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z158,Z3434,Z6940,Z158⟩,⟨Z971,Z4448,Z7569,Z971⟩,⟨(R Z1654 u88 88),(R (R Z5112 u90 90) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2547 49),(R Z5866 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z370,Z3637,(R Z7068 u88 88),Z370⟩,⟨Z1150,(R Z4743 u76 76),Z7842,Z1150⟩,⟨Z1930,Z5267,Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z6146,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3862,Z7201,(R u79 Z556 79)⟩,⟨Z1304,(R Z4850 u102 102),Z1304,Z1304⟩,⟨(R u44 Z2139 44),(R Z5536 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4124,(R Z7409 u88 88),(R u15 Z730 15)⟩,⟨Z1469,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1469,Z1469⟩,⟨(R Z2344 u111 111),Z5732,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3235 63),Z6751,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3265 63),(R Z6802 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4208,(R Z7490 u88 88),(R u15 Z759 15)⟩,⟨Z1506,(R (R Z5021 u76 76) u102 102),Z1506,Z1506⟩,⟨(R u112 Z2378 112),(R Z5797 u102 102),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,Z6972,(R u65 Z226 65)⟩,⟨Z1010,Z4550,Z7650,Z1010⟩,⟨(R u100 Z1753 100),(R Z5160 u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5999,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3691,Z7101,(R u1 Z414 1)⟩,⟨Z1190,Z4767,Z1190,Z1190⟩,⟨Z2003,(R Z5304 u120 120),Z2003,Z2003⟩,⟨(R u113 Z2943 113),Z6207,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z3976 u76 76),Z7232,(R u79 Z648 79)⟩,⟨Z1376,(R Z4886 u120 120),Z1376,Z1376⟩,⟨Z2170,(R Z5572 u90 90),Z2170,Z2170⟩,⟨(R u63 Z3138 63),Z6543,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z6892,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4340,(R Z7512 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1530,(R Z5041 u76 76),Z1530,Z1530⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5820 u120 120),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩⟩,⟨⟨Z275,Z3553,Z6997,Z275⟩,⟨(R Z1074 u86 86),Z4644,Z7716,(R Z1074 u86 86)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5190 u120 120),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u49 Z2706 49),Z6059,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z465,Z3742,Z7136,Z465⟩,⟨Z1239,Z4802,Z1239,Z1239⟩,⟨(R (R Z2051 u36 36) u48 48),Z5457,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2984,Z6290,Z2984,Z2984⟩⟩,⟨⟨Z693,(R Z4038 u120 120),Z7266,Z693⟩,⟨Z1402,(R (R Z4912 u76 76) u102 102),Z1402,Z1402⟩,⟨Z2229,(R Z5623 u102 102),Z2229,Z2229⟩,⟨Z3198,Z6615,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,Z6913,(R u65 Z115 65)⟩,⟨Z941,(R (R Z4388 u90 90) u102 102),(R Z7544 u88 88),Z941⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5070 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z5842,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3595,Z7036,(R u79 Z334 79)⟩,⟨(R u22 Z1091 22),(R Z4724 u120 120),Z7765,(R u22 Z1091 22)⟩,⟨Z1897,Z5239,Z1897,Z1897⟩,⟨(R u22 Z2768 22),Z6106,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z510 u90 90),Z3830,Z7181,(R Z510 u90 90)⟩,⟨Z1292,Z4827,Z1292,Z1292⟩,⟨Z2113,(R Z5510 u90 90),Z2113,Z2113⟩,⟨(R Z3015 u90 90),(R Z6367 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z715,(R Z4090 u76 76),(R Z7318 u88 88),Z715⟩,⟨Z1427,(R Z4936 u76 76),Z1427,Z1427⟩,⟨Z2315,(R Z5718 u102 102),Z2315,Z2315⟩,⟨Z3221,(R Z6717 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3452,(R Z6947 u88 88),(R Z165 u36 36)⟩,⟨Z976,Z4470,Z7586,Z976⟩,⟨Z1659,(R Z5124 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z5951,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z376,Z3644,Z7076,Z376⟩,⟨Z1167,(R (R Z4748 u76 76) u120 120),Z1167,Z1167⟩,⟨Z1934,(R Z5283 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2850 127),Z6166,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z579,Z3868,(R Z7205 u88 88),Z579⟩,⟨Z1308,Z4857,Z1308,Z1308⟩,⟨Z2144,(R Z5541 u90 90),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6447,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4140,Z7425,(R u15 Z735 15)⟩,⟨Z1479,(R (R Z4982 u76 76) u102 102),Z1479,Z1479⟩,⟨Z2353,Z5738,Z2353,Z2353⟩,⟨(R u63 Z3241 63),Z6757,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3249 127),Z6769,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4158,Z7436,(R u79 Z743 79)⟩,⟨Z1494,(R (R Z4993 u76 76) u102 102),Z1494,Z1494⟩,⟨Z2358,Z5746,Z2358,Z2358⟩⟩,⟨⟨Z179,Z3460,(R Z6952 u88 88),Z179⟩,⟨Z987,(R Z4518 u102 102),Z7606,Z987⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5137,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),Z5963,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z383,Z3661,(R Z7084 u88 88),Z383⟩,⟨(R Z1177 u88 88),(R Z4754 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1939,Z5290,Z1939,Z1939⟩,⟨(R Z2881 u52 52),(R Z6179 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z586,Z3877,(R Z7211 u88 88),Z586⟩,⟨Z1341,(R Z4871 u102 102),Z1341,Z1341⟩,⟨(R u44 Z2149 44),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3093 u52 52),Z6479,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3273 63),Z6822,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R Z4244 u120 120),(R Z7499 u88 88),(R u15 Z766 15)⟩,⟨(R u22 Z1511 22),(R (R Z5027 u76 76) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u112 Z2390 112),(R (R Z5804 u102 102) u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3527,Z6978,(R u65 Z238 65)⟩,⟨Z1023,(R Z4598 u102 102),Z7683,Z1023⟩,⟨(R Z1788 u36 36),Z5166,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6026,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3703,Z7118,(R u65 Z434 65)⟩,⟨(R u22 Z1195 22),(R Z4775 u102 102),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2015,Z5312,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6227,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3992,Z7241,(R u79 Z660 79)⟩,⟨Z1390,Z4892,Z1390,Z1390⟩,⟨Z2181,(R Z5580 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3154 127),Z6563,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z6900,(R u65 Z66 65)⟩,⟨Z879,Z4352,(R Z7520 u88 88),Z879⟩,⟨(R Z1549 u90 90),(R Z5050 u76 76),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2511 49),Z5826,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3574,Z7008,(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1080 22),(R Z4664 u120 120),Z7740,(R u22 Z1080 22)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5220,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2733 113),Z6071,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z481,Z3763,Z7159,Z481⟩,⟨Z1273,Z4812,Z1273,Z1273⟩,⟨(R u112 Z2065 112),(R (R Z5478 u102 102) u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,Z6311,Z2991,Z2991⟩⟩,⟨⟨Z702,Z4048,Z7282,Z702⟩,⟨Z1407,(R Z4919 u76 76),Z1407,Z1407⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5654 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3203,Z6647,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3408,Z6930,(R u65 Z127 65)⟩,⟨Z963,(R (R Z4412 u90 90) u120 120),(R Z7551 u88 88),Z963⟩,⟨Z1628,Z5094,Z1628,Z1628⟩,⟨(R u113 Z2536 113),Z5852,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3617,Z7044,(R u79 Z346 79)⟩,⟨(R u22 Z1096 22),(R Z4734 u76 76),Z7806,(R u22 Z1096 22)⟩,⟨(R Z1922 u102 102),(R Z5259 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6123,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z524 15),Z3847,Z7192,(R u15 Z524 15)⟩,⟨Z1297,Z4837,Z1297,Z1297⟩,⟨Z2131,(R Z5525 u90 90),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R Z6386 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z720,(R Z4098 u76 76),(R Z7399 u88 88),Z720⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4959 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2326,(R Z5724 u102 102),Z2326,Z2326⟩,⟨Z3226,Z6735,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3254 127),Z6782,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4172,Z7459,(R u79 Z748 79)⟩,⟨Z1499,(R Z5004 u76 76),Z1499,Z1499⟩,⟨Z2368,(R Z5789 u102 102),Z2368,Z2368⟩⟩,⟨⟨(R Z188 u76 76),Z3465,(R Z6958 u88 88),(R Z188 u76 76)⟩,⟨(R Z996 u52 52),Z4524,Z7639,(R Z996 u52 52)⟩,⟨Z1712,Z5143,Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z5974 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3680,(R Z7089 u88 88),(R Z400 u88 88)⟩,⟨(R u22 Z1183 22),(R Z4759 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z1943,(R Z5295 u120 120),Z1943,Z1943⟩,⟨(R Z2885 u52 52),Z6194,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u15 Z622 15),Z3881,Z7216,(R u15 Z622 15)⟩,⟨Z1363,Z4876,Z1363,Z1363⟩,⟨Z2153,(R Z5561 u90 90),Z2153,Z2153⟩,⟨(R u116 Z3108 116),Z6495,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u112 Z3296 112) 127),Z6838,(R u1 Z38 1)⟩,⟨(R u79 Z792 79),Z4318,(R Z7503 u88 88),(R u79 Z792 79)⟩,⟨(R u22 Z1515 22),(R Z5031 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5809 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3533,Z6984,(R u22 Z250 22)⟩,⟨Z1063,(R Z4616 u102 102),Z7695,Z1063⟩,⟨(R u100 Z1797 100),Z5171,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6034,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3726,Z7124,(R u65 Z446 65)⟩,⟨Z1199,Z4779,Z1199,Z1199⟩,⟨(R Z2028 u111 111),(R Z5424 u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2965,Z6242,Z2965,Z2965⟩⟩,⟨⟨Z677,Z4008,Z7247,Z677⟩,⟨Z1395,Z4897,Z1395,Z1395⟩,⟨(R Z2186 u108 108),(R Z5599 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3165 127),Z6575,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,Z6905,(R u65 Z70 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4364,(R Z7527 u88 88),(R (R Z915 u86 86) u90 90)⟩,⟨Z1553,(R Z5059 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z5831,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3579,Z7014,(R u15 Z308 15)⟩,⟨(R u22 Z1084 22),(R Z4682 u120 120),Z7746,(R u22 Z1084 22)⟩,⟨Z1873,(R Z5227 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6087,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z485,Z3791,Z7169,Z485⟩,⟨(R Z1283 u90 90),(R Z4818 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2104,Z5487,Z2104,Z2104⟩,⟨Z3002,Z6343,Z3002,Z3002⟩⟩,⟨⟨Z707,(R (R Z4068 u76 76) u90 90),Z7296,Z707⟩,⟨Z1411,(R (R Z4928 u76 76) u102 102),Z1411,Z1411⟩,⟨(R u44 Z2252 44),Z5662,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3213,Z6671,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z139,Z3418,Z6935,Z139⟩,⟨Z967,Z4428,(R Z7563 u88 88),Z967⟩,⟨Z1644,(R (R Z5106 u90 90) u102 102),Z1644,Z1644⟩,⟨(R u113 Z2540 113),(R Z5860 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z365,Z3632,(R Z7054 u88 88),Z365⟩,⟨(R u22 Z1102 22),(R Z4739 u76 76),Z7821,(R u22 Z1102 22)⟩,⟨Z1927,Z5263,Z1927,Z1927⟩,⟨Z2806,Z6135,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z550 79),Z3858,Z7196,(R u79 Z550 79)⟩,⟨Z1301,(R Z4846 u120 120),Z1301,Z1301⟩,⟨Z2136,(R (R Z5533 u90 90) u102 102),Z2136,Z2136⟩,⟨(R u127 Z3045 127),(R Z6398 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4112 u76 76) u120 120),(R Z7403 u88 88),(R u15 Z726 15)⟩,⟨Z1452,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1452,Z1452⟩,⟨Z2339,(R Z5729 u120 120),Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z6748,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3261 127),(R Z6795 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4194,Z7478,(R u79 Z754 79)⟩,⟨Z1503,(R (R Z5009 u76 76) u120 120),Z1503,Z1503⟩,⟨(R Z2374 u48 48),(R Z5794 u102 102),(R Z2374 u48 48),(R Z2374 u48 48)⟩⟩,⟨⟨Z218,Z3493,Z6965,Z218⟩,⟨Z1004,(R Z4542 u120 120),Z7645,Z1004⟩,⟨(R Z1736 u36 36),(R Z5157 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2619 u52 52),Z5990,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z404 u88 88),Z3688,Z7095,(R Z404 u88 88)⟩,⟨Z1187,Z4763,Z1187,Z1187⟩,⟨Z1998,(R Z5300 u120 120),Z1998,Z1998⟩,⟨(R u49 Z2930 49),Z6202,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3885,Z7227,(R u79 Z645 79)⟩,⟨Z1370,Z4882,Z1370,Z1370⟩,⟨Z2167,(R (R Z5569 u90 90) u120 120),Z2167,Z2167⟩,⟨Z3124,Z6527,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,(R Z6887 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4328,(R Z7508 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1519,(R Z5037 u76 76),Z1519,Z1519⟩,⟨(R u112 Z2496 112),(R Z5816 u102 102),(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨Z262,Z3539,Z6993,Z262⟩,⟨(R Z1070 u86 86),Z4626,Z7706,(R Z1070 u86 86)⟩,⟨(R u100 Z1845 100),Z5178,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6047 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3738,Z7131,(R u65 Z452 65)⟩,⟨Z1235,(R Z4799 u90 90),Z1235,Z1235⟩,⟨Z2034,(R Z5440 u120 120),Z2034,Z2034⟩,⟨Z2980,Z6263,Z2980,Z2980⟩⟩,⟨⟨Z690,Z4024,Z7256,Z690⟩,⟨Z1399,(R Z4904 u76 76),Z1399,Z1399⟩,⟨(R u44 Z2191 44),Z5606,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3195,Z6599,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3368,Z6909,(R u1 Z91 1)⟩,⟨Z926,(R Z4374 u90 90),(R Z7537 u88 88),Z926⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5066,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z5838,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3591,Z7025,(R u15 Z320 15)⟩,⟨(R u22 Z1088 22),(R Z4700 u120 120),Z7757,(R u22 Z1088 22)⟩,⟨Z1893,(R Z5234 u90 90),Z1893,Z1893⟩,⟨(R u22 Z2757 22),Z6099,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z507 u76 76),Z3827,Z7176,(R Z507 u76 76)⟩,⟨Z1289,(R (R Z4823 u90 90) u120 120),Z1289,Z1289⟩,⟨Z2109,(R Z5506 u120 120),Z2109,Z2109⟩,⟨Z3012,(R Z6358 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z711,(R (R Z4085 u76 76) u102 102),(R Z7310 u88 88),Z711⟩,⟨Z1415,(R Z4932 u76 76),Z1415,Z1415⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z5690 u120 120),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3218,Z6711,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z162,Z3436,Z6944,Z162⟩,⟨Z972,(R Z4460 u120 120),Z7570,Z972⟩,⟨Z1655,(R Z5113 u90 90),Z1655,Z1655⟩,⟨(R u49 Z2548 49),(R Z5867 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z372,Z3639,Z7069,Z372⟩,⟨Z1151,(R Z4744 u76 76),Z1151,Z1151⟩,⟨Z1931,(R Z5277 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2846 127),Z6147,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R Z7202 u88 88),(R u79 Z557 79)⟩,⟨Z1305,Z4852,Z1305,Z1305⟩,⟨(R u44 Z2140 44),(R Z5537 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4130,(R Z7410 u88 88),(R u15 Z731 15)⟩,⟨Z1470,(R (R Z4977 u76 76) u90 90),Z1470,Z1470⟩,⟨(R Z2345 u111 111),(R Z5735 u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3237 63),Z6752,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u63 Z3266 63),(R Z6804 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4210,(R Z7491 u88 88),(R u15 Z760 15)⟩,⟨Z1507,(R (R Z5022 u76 76) u102 102),Z1507,Z1507⟩,⟨Z2381,(R (R Z5799 u102 102) u120 120),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z6973,(R u65 Z227 65)⟩,⟨(R u116 Z1011 116),Z4552,Z7660,(R u116 Z1011 116)⟩,⟨(R Z1763 u102 102),(R (R Z5162 u102 102) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6003,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3696,Z7105,(R u1 Z415 1)⟩,⟨Z1191,Z4769,Z1191,Z1191⟩,⟨Z2004,Z5305,Z2004,Z2004⟩,⟨(R u113 Z2946 113),Z6210,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3980,Z7236,(R u79 Z656 79)⟩,⟨Z1381,Z4887,Z1381,Z1381⟩,⟨Z2171,(R (R Z5574 u90 90) u120 120),Z2171,Z2171⟩,⟨(R u63 Z3140 63),Z6546,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3324,Z6893,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4344,(R Z7513 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1536,(R Z5042 u76 76),Z1536,Z1536⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5821,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩⟩,⟨⟨Z284,Z3560,Z6999,Z284⟩,⟨Z1075,Z4646,Z7721,Z1075⟩,⟨(R u100 Z1851 100),(R Z5191 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2719 49),Z6062,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z471,Z3745,Z7146,Z471⟩,⟨Z1257,Z4806,Z1257,Z1257⟩,⟨(R (R Z2052 u36 36) u48 48),Z5458,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2986,Z6291,Z2986,Z2986⟩⟩,⟨⟨Z694,(R Z4040 u120 120),Z7268,Z694⟩,⟨Z1403,(R Z4913 u76 76),Z1403,Z1403⟩,⟨Z2230,Z5627,Z2230,Z2230⟩,⟨Z3199,Z6623,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,Z6915,(R u65 Z116 65)⟩,⟨Z943,(R Z4392 u90 90),(R Z7545 u88 88),Z943⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5071,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R Z5844 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3613,Z7038,(R u79 Z335 79)⟩,⟨(R u22 Z1092 22),(R Z4726 u120 120),Z7768,(R u22 Z1092 22)⟩,⟨Z1911,(R Z5244 u120 120),Z1911,Z1911⟩,⟨(R u22 Z2769 22),(R Z6114 u88 88),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3831,Z7186,(R (R Z511 u76 76) u90 90)⟩,⟨Z1293,(R Z4829 u102 102),Z1293,Z1293⟩,⟨Z2115,(R Z5514 u90 90),Z2115,Z2115⟩,⟨(R Z3016 u90 90),(R Z6370 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z716,(R Z4092 u76 76),(R Z7319 u88 88),Z716⟩,⟨Z1429,(R (R Z4952 u76 76) u90 90),Z1429,Z1429⟩,⟨Z2316,(R Z5719 u102 102),Z2316,Z2316⟩,⟨Z3222,Z6719,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3454,(R Z6948 u88 88),(R Z166 u36 36)⟩,⟨Z978,Z4472,Z7588,Z978⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5127,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5955,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z377,Z3645,Z7080,Z377⟩,⟨Z1168,(R Z4749 u76 76),Z1168,Z1168⟩,⟨Z1935,(R Z5284 u102 102),Z1935,Z1935⟩,⟨(R u127 Z2852 127),Z6167,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u44 Z580 44),Z3873,(R Z7206 u88 88),(R u44 Z580 44)⟩,⟨Z1309,Z4858,Z1309,Z1309⟩,⟨Z2145,(R (R Z5551 u90 90) u102 102),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6455,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4142,Z7428,(R u15 Z737 15)⟩,⟨Z1480,(R Z4984 u76 76),Z1480,Z1480⟩,⟨Z2354,(R Z5740 u120 120),Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z6762,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36444 ok36444)
