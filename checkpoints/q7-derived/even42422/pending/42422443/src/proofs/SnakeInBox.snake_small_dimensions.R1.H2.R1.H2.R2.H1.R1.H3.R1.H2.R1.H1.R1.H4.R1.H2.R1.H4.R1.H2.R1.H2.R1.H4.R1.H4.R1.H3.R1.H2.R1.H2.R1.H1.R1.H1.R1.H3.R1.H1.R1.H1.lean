import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s11807 : Store4 := (node (node (node (node (node (lf 90119) (lf 516143) (lf 3457359) (lf 105014500835348)) (node (lf 14698373275) (lf 66526963769431) (lf 864770297587662864) (lf 97864319909896)) (node (lf 31339370061833) (lf 16040714415) (lf 8265006121918684200988) (lf 7785185300)) (node (lf 1499191) (lf 1126035162746568894) (lf 1080987063388209196) (lf 846777892263657528))) (node (node (lf 2885787659) (lf 581699) (lf 3162467) (lf 115455096930372)) (node (lf 12617777309) (lf 68725987057755) (lf 131951059927056) (lf 6979485708)) (node (lf 59927477755949) (lf 13724936103172250681428) (lf 360488) (lf 846767996390572070)) (node (lf 35737953542169) (lf 3211529) (lf 16643981364) (lf 103361878523964))) (node (node (lf 82208726765350394861289480) (lf 1695943) (lf 3424633) (lf 3221323784)) (node (lf 1564815) (lf 106390194929471084095537184) (lf 105557411659800) (lf 7248150540)) (node (lf 26941189333009) (lf 113643749955258445145505848) (lf 14630469672) (lf 97861098684464)) (node (lf 94905178124558541550600218) (lf 3473689) (lf 138551351017536) (lf 94905178124558541550600218))) (node (node (lf 10182981059645553156114) (lf 64327135158341) (lf 864770297587499024) (lf 91265639432200)) (node (lf 12953329809) (lf 13282196226605860044840) (lf 16643981336) (lf 91266444738580)) (node (lf 32439284441139) (lf 114852675792889672658288700) (lf 138546787024940) (lf 6174572592)) (node (lf 68723839311901) (lf 3309875) (lf 131956025983066) (lf 68723839311901)))) (node (node (node (lf 1006706695) (lf 1564847) (lf 3473751) (lf 860285396503117862)) (node (lf 18143888187405) (lf 53332287332377) (lf 1116971880478507024) (lf 103360267517960)) (node (lf 1400875) (lf 70926084186217) (lf 116558702215196) (lf 765703199339659302)) (node (lf 9076653869361651925142) (lf 8658067521) (lf 7600923345159537033262) (lf 972878680756518968))) (node (node (lf 1206988891270258698) (lf 178126521409602) (lf 3178861) (lf 7785406532)) (node (lf 221207) (lf 68725718556701) (lf 9150666003643397701648) (lf 846767993437601804)) (node (lf 26941189349415) (lf 8121147447) (lf 138546786959400) (lf 91266713714726)) (node (lf 66524279119897) (lf 3293453) (lf 1135039055815114804) (lf 66524279119897))) (node (node (lf 10035244966473436856328) (lf 1974479) (lf 3375485) (lf 3221389320)) (node (lf 2214830097) (lf 123709958062240) (lf 131948911951896) (lf 101159633616908)) (node (lf 62125695688721) (lf 136905708208312) (lf 16912449576) (lf 97864319909936)) (node (lf 9224227823600260169882) (lf 3522845) (lf 131955220676686) (lf 9224227823600260169882))) (node (node (lf 14429905047) (lf 64327672045589) (lf 7084252365015470014480) (lf 93461709930504)) (node (lf 352291) (lf 8255283307) (lf 1135030259721961496) (lf 103358119936020)) (node (lf 12483739827) (lf 16980590780) (lf 12885426220) (lf 118754235842608)) (node (lf 68723570745373) (lf 3408193) (lf 136354475212896) (lf 68723570745373)))) (node (node (node (lf 22541129293831) (lf 96718788228421268288241696) (lf 3277149) (lf 105014769516586)) (node (lf 51131384569869) (lf 123709622509781) (lf 8855220860888101011472) (lf 6979878920)) (node (lf 1425579) (lf 13577380161132323209264) (lf 136349911810076) (lf 846767993437683750)) (node (lf 35737953558581) (lf 8657969217) (lf 12214255668) (lf 101162318364728))) (node (node (lf 5301739535) (lf 12027736546106338197510) (lf 3441009) (lf 115455097012306)) (node (lf 86441664369572614215221262) (lf 778327) (lf 2953117720) (lf 828755793682972684)) (node (lf 855780147877691534) (lf 2039929) (lf 105557411659816) (lf 93465468076074)) (node (lf 66524279021593) (lf 3440913) (lf 131953878499386) (lf 66524279021593))) (node (node (lf 3422773267) (lf 1974417) (lf 3539325) (lf 7247921160)) (node (lf 4362346521) (lf 13060808272824844697634) (lf 1008911876090232856) (lf 103361072824332)) (node (lf 35737416605713) (lf 16980599003) (lf 95661001654316) (lf 972878680487821360)) (node (lf 68723839311931) (lf 3162407) (lf 136353669906516) (lf 68723839311931))) (node (node (lf 48929945329673) (lf 1761367) (lf 79168327188496) (lf 103358119936008)) (node (lf 12215238823) (lf 68727060930605) (lf 10469343260) (lf 7248150548)) (node (lf 64325255864371) (lf 1007727) (lf 1116998268757737516) (lf 7248609328)) (node (lf 139101174472861) (lf 3547567) (lf 138555109113976) (lf 139101174472861)))) (node (node (node (lf 1188972292932182022) (lf 106115624304824) (lf 3473761) (lf 12818645040)) (node (lf 85837127663780156267462668) (lf 104576584825608357357961242) (lf 8265006115321614434320) (lf 7785480200)) (node (lf 59926672416811) (lf 68727597867123) (lf 3490021416) (lf 91267250126886)) (node (lf 35737953558553) (lf 3219847) (lf 14227767348) (lf 103361073086524))) (node (node (lf 1187857) (lf 1794255) (lf 3178869) (lf 6980100188)) (node (lf 1564833) (lf 1827031) (lf 105557411594264) (lf 103358119936012)) (node (lf 35737416622125) (lf 66528306077753) (lf 1080963973643681832) (lf 846770195682263082)) (node (lf 16644513974) (lf 3293461) (lf 119859653066816) (lf 16644513974))) (node (node (lf 46732801155093) (lf 120410953392339) (lf 131948912074792) (lf 801731996492808200)) (node (lf 6510092321) (lf 66528037642343) (lf 14362001432) (lf 7248609292)) (node (lf 62126769446953) (lf 2072701) (lf 1135002771930857516) (lf 101162854842416)) (node (lf 35738221977629) (lf 3309867) (lf 131955757547606) (lf 35738221977629))) (node (node (lf 84628054252200188107194376) (lf 119311441748119) (lf 1116971880478474256) (lf 7248150536)) (node (lf 26940786663433) (lf 1639378441600868396) (lf 10469408796) (lf 101162317971476)) (node (lf 33538930286613) (lf 2056431) (lf 16107044908) (lf 97863783481394)) (node (lf 138551351550108) (lf 3260741) (lf 9298122896727891165262) (lf 138551351550108))))) (node (node (node (node (lf 155655) (lf 1581247) (lf 3227987) (lf 4228251668)) (node (lf 119859250954395) (lf 53332287348761) (lf 9664036880) (lf 972878680487821320)) (node (lf 57728186064937) (lf 131957436039342) (lf 8855301932278463594524) (lf 7248609300)) (node (lf 93696104730989123407855638) (lf 8658067577) (lf 1117024657037197356) (lf 846777892800528440))) (node (node (lf 24740957921293) (lf 680003) (lf 3309923) (lf 6376095812)) (node (lf 270363) (lf 53332555816989) (lf 136349106503696) (lf 7247921164)) (node (lf 59926672416781) (lf 13724918087124272185396) (lf 123151745122344) (lf 846767996659007526)) (node (lf 66524816023605) (lf 3293449) (lf 16912449588) (lf 7785480260))) (node (node (lf 10035244958226898321416) (lf 1958095) (lf 3449251) (lf 6979420168)) (node (lf 8191210140627507527822) (lf 12987084341976450695200) (lf 426008) (lf 7785021452)) (node (lf 62125695688745) (lf 16712122584) (lf 15033172008) (lf 97862709297200)) (node (lf 103916399648939) (lf 3391773) (lf 9298239982621621616704) (lf 103916399648939))) (node (node (lf 10182981059645553180693) (lf 64327403610181) (lf 9663873040) (lf 91266444738568)) (node (lf 15100813457) (lf 1621357445551800360) (lf 16912449560) (lf 93461709930516)) (node (lf 92487031301390908245950482) (lf 114852675792889672121417788) (lf 864793387331960876) (lf 6979878960)) (node (lf 33538661785629) (lf 3424567) (lf 136354072559706) (lf 33538661785629)))) (node (node (node (lf 1543577607) (lf 1581121) (lf 3277145) (lf 860288695038050342)) (node (lf 33537050976269) (lf 66526426865689) (lf 1134986279256424464) (lf 103361072824328)) (node (lf 90068884478223274941366282) (lf 62129722695729) (lf 117658213859356) (lf 765703203097755686)) (node (lf 9076653869361651826838) (lf 8658034801) (lf 8855301942174068244526) (lf 972878681561825336))) (node (node (lf 1206988891270283277) (lf 178126521409602) (lf 3244397) (lf 108858027245638)) (node (lf 221199) (lf 12839492374438441861204) (lf 864776894657298456) (lf 91266444738572)) (node (lf 91277957943850287122169870) (lf 16712130775) (lf 864786790262095912) (lf 91267250585638)) (node (lf 35737953443865) (lf 3326221) (lf 105565330604086) (lf 35737953443865))) (node (node (lf 10738606222) (lf 1695889) (lf 3391869) (lf 101158828015624)) (node (lf 4362346525) (lf 876647) (lf 138546787024920) (lf 101162049536012)) (node (lf 35737416605737) (lf 16711876792) (lf 1080987063388209192) (lf 846777889042399280)) (node (lf 1548349) (lf 3359007) (lf 138552290541646) (lf 1548349))) (node (node (lf 13745439023113) (lf 64327135043605) (lf 85771570872336) (lf 93465468026888)) (node (lf 417827) (lf 7315742763) (lf 85764860084252) (lf 4563795988)) (node (lf 1491123) (lf 16980590780) (lf 927847081589604396) (lf 118754504278064)) (node (lf 106115557187741) (lf 3473729) (lf 138553498501216) (lf 106115557187741)))) (node (node (node (lf 22541666164743) (lf 96718788228421268288176160) (lf 3318163) (lf 105015708942384)) (node (lf 85835946946058649289785356) (lf 136903762043093) (lf 9664102416) (lf 7248314376)) (node (lf 1523883) (lf 1974510) (lf 138548935098396) (lf 91264028901414)) (node (lf 31339772813337) (lf 8657838145) (lf 12885426228) (lf 101162855235640))) (node (node (lf 11745239183) (lf 12027736550504384708614) (lf 3482023) (lf 115455969452114)) (node (lf 1319067) (lf 778319) (lf 3489988632) (lf 846770192460890124)) (node (lf 1071961176664260750) (lf 66528440393833) (lf 426024) (lf 93466273382442)) (node (lf 136902151184567) (lf 3457297) (lf 113262583201856) (lf 136902151184567))) (node (node (lf 15944596496403) (lf 131956429406352) (lf 3383707) (lf 7784792072)) (node (lf 6509830169) (lf 7449944167) (lf 1116998268757737496) (lf 103361341259788)) (node (lf 62126769446957) (lf 16980598971) (lf 837765192095219756) (lf 101161244229680)) (node (lf 33539064438813) (lf 3326247) (lf 138552693194836) (lf 33539064438813))) (node (node (lf 84628054252200188107210772) (lf 103367511432038939215151126) (lf 864770297587630096) (lf 4563795976)) (node (lf 1425575) (lf 1639378441600868458) (lf 1008892084880769052) (lf 7785021460)) (node (lf 33538661834773) (lf 974959) (lf 1135012667535654956) (lf 7785480240)) (node (lf 105565801365660) (lf 3178821) (lf 8265096221399022469198) (lf 105565801365660)))) (node (node (node (lf 1188972293469052934) (lf 106115624304800) (lf 3490145) (lf 6980100144)) (node (lf 85837127663781805736230924) (lf 16846119123) (lf 8855301925681393827856) (lf 7785512968)) (node (lf 59927477723179) (lf 66528306159669) (lf 100059182366760) (lf 801732000116785190)) (node (lf 31339772715033) (lf 3285391) (lf 14630469684) (lf 103361341521980))) (node (node (lf 9346855575561) (lf 1786062) (lf 3277173) (lf 7248535644)) (node (lf 1269911) (lf 1827023) (lf 360472) (lf 118753161773068)) (node (lf 26941189365777) (lf 66528305946681) (lf 12885426216) (lf 93465736970282)) (node (lf 16644571321) (lf 3326229) (lf 123158187999296) (lf 16644571321))) (node (node (lf 46732801187861) (lf 14631469267) (lf 702640708586242064) (lf 828753594659684360)) (node (lf 10805813393) (lf 62129454243881) (lf 14630469656) (lf 7785480204)) (node (lf 62125695639569) (lf 68727329366109) (lf 105557411659820) (lf 103360267518000)) (node (lf 68723839311925) (lf 3440943) (lf 136353804124246) (lf 68723839311925))) (node (node (lf 3959660571) (lf 9076798002144061571222) (lf 783705503087034384) (lf 7785021448)) (node (lf 57727649128487) (lf 7584211023) (lf 1080949679992504348) (lf 103358656905236)) (node (lf 64325524332597) (lf 2056383) (lf 16643981356) (lf 97864320352306)) (node (lf 532543) (lf 3293509) (lf 9150566962934502342742) (lf 532543))))) (node (node (node (node (lf 155659) (lf 1564859) (lf 3277139) (lf 6375899156)) (node (lf 1286173) (lf 66526426882073) (lf 1008885487811002384) (lf 101162049536008)) (node (lf 57727649128457) (lf 1974385) (lf 9298023790048298139676) (lf 7785480212)) (node (lf 101717107957927) (lf 8658067569) (lf 1135039055815114796) (lf 972878680487919672))) (node (node (lf 1206980094371930122) (lf 178126521409602) (lf 3211625) (lf 12818677828)) (node (lf 270359) (lf 68725718605853) (lf 138548129792016) (lf 91262686642188)) (node (lf 59927477723149) (lf 13724936101522781667380) (lf 131948911886376) (lf 91266444984358)) (node (lf 31339638497305) (lf 3326217) (lf 1080987063388209204) (lf 7785480284))) (node (node (lf 10035244966473436872716) (lf 1695887) (lf 3187075) (lf 7247855624)) (node (lf 1318945) (lf 12987084341976450662432) (lf 113254932578328) (lf 97863514603532)) (node (lf 35737416622097) (lf 16712122552) (lf 16107044904) (lf 97863514603568)) (node (lf 138001394393259) (lf 3473693) (lf 119860592590926) (lf 138001394393259))) (node (node (lf 3691192343) (lf 64327672045637) (lf 1080943082922508304) (lf 91266713174024)) (node (lf 15101075617) (lf 1621361843598311464) (lf 1117012562409111576) (lf 97859890708500)) (node (lf 92487031319405306755432466) (lf 2072826) (lf 12482723884) (lf 7248314416)) (node (lf 68723570810925) (lf 3359035) (lf 138553095848026) (lf 68723570810925)))) (node (node (node (lf 2617319431) (lf 35738222010417) (lf 3391835) (lf 105014501081126)) (node (lf 51129237020685) (lf 66526963769369) (lf 7084333429808762830864) (lf 103361341259784)) (node (lf 90068884532266470469812234) (lf 70926084153393) (lf 123155772080156) (lf 801731996492890150)) (node (lf 9076653868811560468630) (lf 8658034785) (lf 131953073193006) (lf 972878681830260792))) (node (node (lf 1140973579) (lf 12027736550504854511682) (lf 3309933) (lf 108858899685446)) (node (lf 188431) (lf 794719) (lf 10469212184) (lf 91266713174028)) (node (lf 131403384971431) (lf 16712130743) (lf 11677319208) (lf 828755793683021866)) (node (lf 66524816023593) (lf 3375377) (lf 138550679928886) (lf 66524816023593))) (node (node (lf 1543675923) (lf 1974497) (lf 3416479) (lf 103358119706632)) (node (lf 6509830173) (lf 942183) (lf 12214255640) (lf 101162317971468)) (node (lf 26941055115281) (lf 2056315) (lf 1117024657037197352) (lf 101159633616944)) (node (lf 35738222026797) (lf 3473695) (lf 123159530176596) (lf 35738222026797))) (node (node (lf 48929945346069) (lf 1745106) (lf 79167790317584) (lf 97859890708488)) (node (lf 88859811084653856798556166) (lf 62129722712109) (lf 10469310492) (lf 6174408724)) (node (lf 1523891) (lf 2072764) (lf 1008911876090232876) (lf 118755041148976)) (node (lf 139101174472891) (lf 3506497) (lf 136355548954736) (lf 139101174472891)))) (node (node (node (lf 22541666230281) (lf 96718788228421268019740704) (lf 3408225) (lf 12818350128)) (node (lf 85837127663781805736280084) (lf 136904298930389) (lf 8855256889685120040976) (lf 6980075528)) (node (lf 33538393350187) (lf 7852679251) (lf 9298239962830412316700) (lf 91266444820518)) (node (lf 66524279136309) (lf 3162371) (lf 1080969471201902644) (lf 103361072889916))) (node (node (lf 13892722831) (lf 1687751) (lf 3506545) (lf 118753631895640)) (node (lf 1319063) (lf 1843423) (lf 327704) (lf 93465736462348)) (node (lf 1071961176664227982) (lf 70926621122665) (lf 131948911951912) (lf 828755797172748330)) (node (lf 12886417590) (lf 3490065) (lf 116561118134336) (lf 12886417590))) (node (node (lf 29139004497941) (lf 1728595) (lf 3539327) (lf 765703198936973320)) (node (lf 4362346513) (lf 7047274567) (lf 13825064984) (lf 103361878130700)) (node (lf 62125695672337) (lf 16846119099) (lf 864786790262095916) (lf 101162049536048)) (node (lf 68723570860061) (lf 3162411) (lf 119861129461846) (lf 68723570860061))) (node (node (lf 84628054252196339615170568) (lf 119311441748167) (lf 9664004112) (lf 118753161773064)) (node (lf 1491111) (lf 1639371844329750572) (lf 1080949679992438812) (lf 101159633616916)) (node (lf 64325524299827) (lf 115457138689183988937637950) (lf 14227767340) (lf 7785513008)) (node (lf 138551351550138) (lf 3195205) (lf 9298113889528636407886) (lf 138551351550138)))) (node (node (node (lf 1006739467) (lf 106115624272032) (lf 3514795) (lf 7248273456)) (node (lf 10738704538) (lf 14698569883) (lf 119856431841296) (lf 3221389324)) (node (lf 59926403964941) (lf 68727597867061) (lf 102258474057768) (lf 828753597881057318)) (node (lf 66524279136281) (lf 3350935) (lf 15033172020) (lf 103361341620284))) (node (node (lf 18143082815497) (lf 1695823) (lf 3309941) (lf 7248609375)) (node (lf 1269903) (lf 1843297) (lf 123151745122328) (lf 6174408716)) (node (lf 62125695688749) (lf 66527500640313) (lf 1080969471201902632) (lf 828760191729549360)) (node (lf 1531963) (lf 3408153) (lf 131954281152576) (lf 1531963))) (node (node (lf 10182981046451145187346) (lf 14631485651) (lf 79167521751056) (lf 846767993437601800)) (node (lf 12953329821) (lf 66528037642281) (lf 15033171992) (lf 7785512972)) (node (lf 62126769446929) (lf 68727329366077) (lf 426028) (lf 103361072824368)) (node (lf 35738221912093) (lf 3522863) (lf 138552827412566) (lf 35738221912093))) (node (node (lf 6107144219) (lf 9076798002144061472918) (lf 79168327221264) (lf 97863514603528)) (node (lf 31338833174537) (lf 7584210991) (lf 102265050841116) (lf 103361072824340)) (node (lf 64325255864341) (lf 2023663) (lf 16912449580) (lf 97864320385074)) (node (lf 516155) (lf 3342661) (lf 12818186248) (lf 516155))))) (node (node (node (node (lf 9518817198302440800262) (lf 1564855) (lf 3424599) (lf 6376095764)) (node (lf 15944730714125) (lf 66526963769429) (lf 1080943082922672144) (lf 101162317971464)) (node (lf 57728185999369) (lf 62129856946281) (lf 113260167282716) (lf 7785512980)) (node (lf 135802102669479) (lf 8658067553) (lf 1135043453861691436) (lf 7969885253729721565240))) (node (node (lf 1206988890464952330) (lf 21743837250) (lf 3309929) (lf 7248535620)) (node (lf 270351) (lf 68725987057693) (lf 8855446040869469945872) (lf 828753594659684364)) (node (lf 1433647) (lf 8121147479) (lf 136347495268392) (lf 91266445180966)) (node (lf 66524279119913) (lf 3244301) (lf 1135030259721961524) (lf 7785513064))) (node (node (lf 10035244966473436872712) (lf 1843407) (lf 3219847) (lf 91262015406088)) (node (lf 2214830105) (lf 15101272225) (lf 123151745187864) (lf 846777889042399244)) (node (lf 62126769446959) (lf 136905708208312) (lf 16643981352) (lf 97863783039024)) (node (lf 9224227824150620029098) (lf 3490077) (lf 123159127523406) (lf 9224227824150620029098))) (node (node (lf 5838675991) (lf 51132995510293) (lf 702640709660016656) (lf 91267250044936)) (node (lf 319523) (lf 7449976939) (lf 1080987063388209176) (lf 101158828245012)) (node (lf 12483739827) (lf 16980590780) (lf 1080966172666970156) (lf 7785185328)) (node (lf 68723570810909) (lf 3350935) (lf 131956428636256) (lf 68723570810909)))) (node (node (node (lf 4764803079) (lf 96716463925156082222497824) (lf 3244381) (lf 105014501474342)) (node (lf 51131384569877) (lf 12691900407449987498068) (lf 95667175669776) (lf 103361878130696)) (node (lf 12483674283) (lf 13577380161132323242032) (lf 131951865233436) (lf 828753594659766310)) (node (lf 1515577) (lf 8657969249) (lf 864791188308672564) (lf 972878682367131704))) (node (node (lf 3154255887) (lf 12027664488512300269574) (lf 3285391) (lf 108859436556358)) (node (lf 516119) (lf 778331) (lf 1008892084880637976) (lf 93461709930508)) (node (lf 131403384971407) (lf 16577650871) (lf 1080959575597105192) (lf 972870983906361386)) (node (lf 66524816023577) (lf 3408145) (lf 105565599039546) (lf 66524816023577))) (node (node (lf 3422724115) (lf 1843345) (lf 3506557) (lf 6979485704)) (node (lf 2214797329) (lf 942187) (lf 12885426200) (lf 103358656905228)) (node (lf 62125695672361) (lf 8389615675) (lf 1135039055815114792) (lf 891813885987192880)) (node (lf 35738222026781) (lf 3490079) (lf 131955623329876) (lf 35738222026781))) (node (node (lf 31337759285257) (lf 1769685) (lf 783705503087001616) (lf 101158828245000)) (node (lf 88859811120682653817520134) (lf 68726792478765) (lf 864776894657429532) (lf 6979715092)) (node (lf 31339638579221) (lf 1007735) (lf 1080969471201902636) (lf 7785381936)) (node (lf 139100906021021) (lf 3522881) (lf 138554572243056) (lf 139100906021021)))) (node (node (node (lf 1188963496839159814) (lf 106115557171361) (lf 3440993) (lf 6979838000)) (node (lf 85837127663781805736280076) (lf 136354476007638) (lf 105562780467216) (lf 7248609288)) (node (lf 26941055131661) (lf 7852679219) (lf 95660598984744) (lf 91266713255974)) (node (lf 35737953558569) (lf 3187075) (lf 13825065012) (lf 103361341325372))) (node (node (lf 13892968591) (lf 1753287) (lf 3539313) (lf 118754504335448)) (node (lf 1319055) (lf 1827035) (lf 131948911853592) (lf 101158828245004)) (node (lf 26941189365801) (lf 66528306077785) (lf 12214255656) (lf 846770195413827626)) (node (lf 136352328261814) (lf 3522833) (lf 117660629778496) (lf 136352328261814))) (node (node (lf 46731190542357) (lf 102158438020456222141603906) (lf 131948911853603) (lf 91262686642184)) (node (lf 6509830161) (lf 7047274535) (lf 14227767320) (lf 7248314380)) (node (lf 35737416572945) (lf 138555311210682) (lf 11677319212) (lf 101162317971504)) (node (lf 35738221977645) (lf 3244331) (lf 123159664394326) (lf 35738221977645))) (node (node (lf 84628054252200188107210760) (lf 135804250415315) (lf 1080943082922639376) (lf 6979715080)) (node (lf 12215238823) (lf 1639378441399517228) (lf 1134992876326191132) (lf 101162049536020)) (node (lf 64324987412501) (lf 2056439) (lf 15033172012) (lf 97864320057394)) (node (lf 138551150198940) (lf 3227973) (lf 8265105228598277226574) (lf 138551150198940)))) (node (node (node (lf 1812045835) (lf 565315) (lf 3539297) (lf 105015977476156)) (node (lf 12617752730) (lf 1126021967331868826) (lf 123154966773776) (lf 103358119706636)) (node (lf 33538393350157) (lf 66528305913909) (lf 105557411594280) (lf 828753598149492774)) (node (lf 35737953542185) (lf 3178761) (lf 16107044916) (lf 103361878491196))) (node (node (lf 26939175837705) (lf 1504262754990153742) (lf 3252619) (lf 91262015340552)) (node (lf 1237135) (lf 12986944728738600517664) (lf 136347495268376) (lf 6979715084)) (node (lf 35737416622121) (lf 113643749955258445950812216) (lf 1116998268757737512) (lf 846774590507466800)) (node (lf 33539064487979) (lf 3424537) (lf 136352327729216) (lf 33539064487979))) (node (node (lf 10182981059645284720658) (lf 64327672045651) (lf 79167790186512) (lf 91264028819464)) (node (lf 15100813469) (lf 1621361844068098150) (lf 16107044888) (lf 91262686642196)) (node (lf 1466419) (lf 68726792364093) (lf 131948911951916) (lf 103361878130736)) (node (lf 68723839311917) (lf 3162419) (lf 123159932829786) (lf 68723839311917))) (node (node (lf 14698127515) (lf 1777753) (lf 837748699420786704) (lf 97863783038984)) (node (lf 57727112241161) (lf 16175194287) (lf 105563585773596) (lf 103361341259796)) (node (lf 64325524299797) (lf 1958079) (lf 1008919572671741996) (lf 846777891995222072)) (node (lf 516151) (lf 3162439) (lf 7785406472) (lf 516151))))))
set_option maxRecDepth 524288 in
private def p11807 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x52407642f785d60bda1cec39d07f90c8e191842d05ed0ea6112842b05e90c8e1fd82b882cf0f641d481b681ef03dc0b341458a2e051428f42d588021022114c26b0451009e010802684670bac16840f7840e082407b422185aa08820fac36503e906de010802883370cc40db419985aa003c1194197832e16420b3c7c10c1218340cc82070406183c300816704d6066c2c7831702c60f840ff83b90872017c19181af0fa5066e3e081770c1106661038203036a06620b3c205040e013c0b3860883331f64101860b032f06640cb819b0981066625981990a611f6610382030f82182430781710fa706d430547c1840a081c0b443b585fa1f4a1b1c2850f810d3e1a7836286ab0df4189408181020d5414f4201876a08023c3c0d70f0d1f5e0f481d50acd1f06033832704e50f260ea83c88bb706743eb45d789ba1f042eb4287850e138224dc0d3093501de069807689b31f642ed828d09b11f66140828309c11f5e032844c8ba30a242e84287850e135a226c38d01a60a3424d42e585ca089a1e5c0d908990eb611687ad00890e561e5804480db035c1568047075a0ecc1ca841900da0b1213dc25904f51f5600680ee8fa70524187427d80d209f220ec38708391f4605680468f6305542bd43c980f60d3c1e48096826709643d84037806e04ca3d9c0270f530eac1fe42e585ca112e19083f4881b036422543c7881a1052109c213012e0f1c1f64787806201120e0c07b03aa07021e5c3b307950efe16283bf00f10dae1a9836a8d070fb420d82c4845b0a9c1c3822c83830d3c0e043e98712084c1b1842107d110ee21d830e89370b141df807688a31eb416243c986c60f24228442f885e011220ec41d0459115606584538722084a1dac3b507d911361c9821288970e4c1098445888e08b2221c78b045910fe1f3843688770c041624433845a0c0620d843482670c0409943b7808e0edc188442f87660f12211c39907f110761b184210829104e3d68046843b080c10e43cd87f60f321dbc3b7086d0fc6018804687df190433c811d0cd10b0e35f8771023a1cc210ac21f0f0d045608f811483f707ec341418b8296126a05cc0b9031508060fd821482570804095410b81d2042a116c2ad05850886110822c8467088411940ef81ce03ba076c0e701d90596075816484af07ec3d4421183f60842107c1fb041d08be110822e8447088c12b423f856608fa1f3c3f107dd0f761f883dc876f0fc41db40b1883a02c21e3c41d078d0ed620e83b487570f9c1d543a587ce0e921d4c413075110062198400880f110c2034421889a112a206c44d08190e562298394882310bc21d440f885e1042205c42f08150f3e21f840e874f10fc1d342d1888a0b42003c445000d0dd622a837485a3108416843cd88460b42058c3cf01610f2e1e680b0872b0f2c0584007872a001a0e0c1fd03810a66157829884e70ac413942c1855a0b0215fc2ad057d0f4e15b83d2843b039410e42c987260b2215cc21f0f65037e06f82b4831b081c0c641c9840a07220e3c205038d09f615c827c84f70ae413d4189840e0622224c205089108661018218853f0adc14f478f81ba1e3a3d8c2b90f611f3e03983bf882e024e22183be8083032401180410156024a3dac7b504490f8e22183e28f9b0bfc18947cb802a19ba3e4c323087b08941fd843c8453013c11447c781ba086a3adc6ed0eb6022c35e449b829a053c24d43c987e20f22359c0d90d651f163e2846d02a611da3e2c15102ba1492162c2ad05891f0e20b8441888611023d5c37706c908a610f805f0f6a08a235ac4e1002a128a359c2ad07260b04223821282c703ac0b1442785d603a408d84288747109c20983a286c30e0c18e8360826b082409a46af8d5e045435981190da504563d581150d691abe35786b902361b0239cc11f0e71089610f8224821b03a4010810c8457047411547c1850a0a0c2f447bf8dce19bc03887508d57041407c86aa8ec7199433c80fb0d2d08f638980ff0ec508ae175821f01d20084086823d04550fee20983fa8773104c1dc47bd843e02343d983ff0f6b0ff41ddc3e7077500be17e8201029200bc095478f83e2086a3c6c2ad071e0b0a1efc0e10435089e10f822683ff11141ef418383fe060a1d0c3a107e90b260fd82c88f1710541e1c44d07851e2610181b304391e16101821c8d070ab406c82c90586111e1f6841b883a106a164c0d904290ad615a82c8814300cc070804a813f027c05980a088530b4421482f687ff05dc135804f00c10e8622383a0846308c43c5439786a60e02118c231043e1e12118c7850d06089c1f9839707fe1e24118823a8f131e3c3da826f0f121e3c3c6835b0ba61eee1a883648f6f10941f94429885211142104787844e0bdc215c3f707ab10fc215423d8f6e0f52118c23d04821e1c16a800f04611ee60e1816c8f6f11141f947b584ca1e223d9c26b04551ec6197806904f5062e05b80b5026a0df40c543d386a20a7a099c20902650e761ce83d2884b0e5c1ff4405888a0f521cdc35d05ed0e661cd840486430e6421242cd85ca0b341904131841204c21e8c44507a10f5e21f83d68f5f0b5c17247ad88320ece21983b28437080c10d444983d6037410d43e587ca114c224421383f6084a020c02300811ce609181170e711eae092812102361aba3d4c0d90421) (ReplayFast.packedGroup 6 0x193c18e81770a7e19f4186c1ed02d90aee05f81010286117c0808143017e0de415d831d06ca14fa15dc7a30db61c1402c805507c200aa0a1c15b007e1b6c0a1831d02da07b4294416b8202085c05f82e1036605ac15d867d0d3205dc32742e18f62122215dc0f502d6050c01f846d01f2153c37081770e35050e36d86a102ee1b1208ac37d043606d405e80bf016a036c0f981c9031a1ee41708146820314640ac814302b6156c2a880a108f900d608a809f006a0aec3d387910e061a5c0be81010a310bbe23e815d0ab50aee0c787a703960df438186d90d2e00fc15d80bd017e031407080db01c606ec0f9834304fe072439480f90a3e052429141c986f21f7c1fd81c8857711b423e80f902ee1ca41fd8778817f0aec05f804a806b00d42bc414987261a0c12b4035806a0df41a2814905de0c0e070878485df0bbc16e852085df15c40ac852684230b5c172420d8d0e00fc36641a38ae20574244414986fa0d140a44035806a027a090c0db0241051e2ab81470ad104861b281f8820715cc0ae848a806b072c0818217024203cc08f8034824304840e5810301420526290815b05ba1222090c1cb020606cc07a811f0a4100d61818517029211b401a804a823f04143b14103831e0c341be821b0206051c0ac85170066012c06280e3042206ec29183ed0686106c13f82c48207147c2ad81050d3619443b1817707f619fa04fc09f0206048404f8103023e08641bc837d06ce0d140d1856f0b0a160c22c820d06ba1e4a0d1c3a106fa0d140d1821906ba1e4c10682ee834708643bf84fb0ae6161c0d1856085770dfc05e804b057600cc18143df82a2053429e43a18a5214fc0ac83df0ae5086e3e9848102b211b208fc37906ce047a00cc019038f0e84113411f823e048609181210da1047e0e38515023e10b40ac84ea823f1e7c10d811f0b09086e0ac84fb0a51071e10d80e108ae10b423f81c70a9e0d7429f85848a9f1cac07c869888af1e7c3ca821b01c2153c39b87df0e421b4434580f908ad153e37e82b907fa0eac368868b007e009a29fc52902b6122a28ac57309f60d7c1ae87a489f71e7c08fc35b0f31040e04f879d0206086408f8791041a0df41a282ef8ae2147c0d884b885c300cc0984103813e1e74081811f823e1b62081c09f0f3a0de41b387a70e0605fc2af842d02b2040c0dfc72901f21a5a081c42d0fbe071c39d83fb08fe158c0df8778813f0bbc04f82e106fa0d14185821909f6040c29e854d035e12da27dc12102461b1a275c55f03b61612170c30b043215bc1bc837d06ce0d142c2858305c20c2c22cc55f063a068c3c142ef88b2027c1bc8367043213ac17781530b2613d60f285c089d70df41a282190f421e0419c81030a9a054c29f4459813e0df41a2837906ce086422c84bf8aba15a40ed857c88b31e843c083390ae216840d084be817b02cc05e804a873f0034298839f0031115e01f846c885b14a428c81db03ce147c3e384ea86330c5c0b2c04f02c90bbe17781e503be07a427d87c70b290bbe2d481e303ae14543e385c285c710b411342e186f20d9c27a42d185ae0b8a08ac30b0af1027e04f82d10242047c08a86d70dba1a8c3ef82b90d5a0fcc07d83d10d1214c432242d185a203ec082868d02461abc3ef86a885a30de41b386890cba0c2c09184590a9e115c29786af0daa1b3c34f82ef025a0ae435483f307ea0b5c19082e106320b4232ec6d30f2e1e8437f873905721f7c1f9872307a21972344c127027604f4181824b08ed1976298868c813f027c32e837906ce148407d81050cca0c2c2c2835d0ccd197604f85210acf03ec082865c813f027c1bc83670d120414349830b0ace071e1fd81c68d27191434d86930ca209ac15c808b02fe0ff41dd83ab00c2001401446898a4a14a434484eb0f8e147c0a387c50a2e00cc06d804a8d13079c28c409f86f20d9c04f830b0a4a16140828688813f027c082868c82c7013c0b1409f8dfe1b4c04f879b011a13aa3ebc1590ad11a3e0ab856e8d131a3c1ad868889eb16142b3855f03b6079c2b7844909e9159e2c285670fae07443e3856e85c7089c00683f307fa0fd41e883a506420b8a0e3c379038e1f7e096811088ff086c3e387d702b60384233847f03aa122a3ebc4f50fae16123eec29505690efe06983be8c1b0a8c3064397840a0e5a2e8c28d0ba1042e08e810a880303fc200422d819a08b212bc39304ad1f6e14a80de82170084175810a84fb0cbc13e41838652060a3ecc0bb016a02723eac5d30512138a3e9c15d0ad1116e16b80ec85770aec01a80c28807032c06a80d108b50f3e1e7840283f70e4c0fd47c185e20e1418747a981ca0ad2307c37906c9183603e86088c17033404a4609819a025a20fc41f07ce0b220b1c31702c5180602a859c873f0f441cf423381d208ca2fdc1bd045516461fe83ab004d163e3d480288a630b5c00680ff01d9139628882a30bd110e621c85fa896700c406b845188a2011a225c015004910e614184e4836f04740db83e18f52089202fc05f07f90ade15b82bb04750c06180831087730c5c027822507e60ff41fc81ff07760f82171c2e307720062216c44b05c510260de8112803f007c003410d85d60474086440185ae1f521fdc18502d5017e1dd805e87c310440b283ff03aa0c92109c0cb04250f66038801a8773)) (q (ReplayFast.packedGroup 6 0xc0a023c031008d08060d5820080eb015400a807482070a34081423784ea08da18ec4c905e2132a18ac37d0685023e047875a861f033406580c90931052e1c9814a860700c4228413f80aa04fa0a5c41f02950aee06982ba860306940d885a085c3035c20942138712011a0a8c1510046084a0ccc19907e5071e0e3801a85ab0e2c01882fb02b60b741db429b80ce0a0c24d429985f6060a10cc1b3043106260d9832d031202d43c441578906055c2b4425b87020a6c12d42858b3a0a34261413b83aa04ea13ec2a7019a10720f3c29b04d901ce0f3807284e70df41a4423f85ae0b8a094c07d0251048e06b8122846b0c9c142806705f600c411f82d504e5018e3da8062806b00d418942098a42120c00a84ba80d30cbc034416782ce0432102c7750d86047439941f5848208d2094c0cd05461e341e38298814f04a4085404984ca0892021c043014e01220e8c23504f904661c78301026d045e04580288147082410180a304a2045a048c2090122081408740918c4a185430880910232074430f837b040a080c0fa41d1841208142a982030aaa0dec0e581d106ce1562048c0f702521842047c0910d3a023c35c40e981d2008400342d18f66089a164c50d0c021372157c2af055a177a162c2650c750b06195834285570abc15682c084470abc15883150445097e15782b1062a097c15583cf04450aae15782ad06b6097c15542bf855e0ac41308315057e0892160c35b05550afe211822284430acc1588220833310940cc40b981b202e214fc57d0aba0c742bd429d838a044a06ac4ed002a12b204bc0c903d2008c04b404781aa011a100c0d5002a055c023c201008d04de1c78136851706bc1644287897e06760ce859303be168a0cec1d709e9012e02587610ede09ac3764091811a0244374414d819e053205fc19d017d099e2f385e10546143a12bc591044d086e0c5833b067a1dca041c29d0105012e02586f304ca1baa025c26904ce1d9a019c033009508361c78433061d074e29d8547035e12d20e7c66f0eaa03fc38741c188a610fc0e040e1819a03820e6c5470a860a3425a41c984d61f220a0c1c909fe15a40e985ae81a303440a041c9839207740e78564839313c40e684fc8283051c0a04101820212ea09fc07d0546182a062c0c5027e13720e0c391061d062e3a8876906721db20c1c38f087505ae06c8393058a111c1e541558aee0a3425d40d1828e034406584ae80e706a41468072827704ec0e0414f849a127a0a6c0d1018e11a20a5c0d9058904fe062813f051617320a3c0d9019a034c255414589b2175a0a0c4d1018e140205bc0b705c104fe2e885e882770f941a74103863a0e34081413980ca0ca40b5413781ae0b12039c38700aa0a9c03940bb81760f4a04ac25506c501ce06382c1082e105404983c3012a01ca081c1030581049e0f384ee8207105c20a844108420cfc1b7836081c3038415f40358206094401a407980ae01e2091c38d0589045e08b8123024e052c09b848c824f120409f847a8247045c236846f027211ca08bc117029a055c0a08554822f05140a8813b0a55040e01a82ff0206045c0a68137091d045e0818035022e11d2034c0690319045e17f813b0a59040e2908483006a0bfc0a0855681c706cc1a240e18f16182205bc103029e02da059c0b3053d02fe032818281730e4c2228256814b0e3c16240a3817e051c2bc409b81c615e204cc0cd0546110c30640798132028c04d407580f2029403a40958152025205bc0e10a41027e0c5821b0a4a1a3c2434035813e00d40988303016e049c3c2821d06fa0d141bc81170fbe02e40aa812308ee129c2548465092a0a1c2ed4123829a083425b854b0a9a14e409185db0d4e1b2c16886c882ab05540e4812306161b2a1bcc37906fe053425b854d035214d21bfc477095206c4232437982aa053c23c845d035211c208bc3790d9a045c39a43798246046435842ef850e1a1407d865a850f041407c871c83931e44343811f073e1c7a0d1c533027b12d402a84ec816f02dc0aa813d029e11ba0c5c1a30316054c0aa8472817f02fc0a9813d029e14aa0a4c1490a8a04dc2c64149827a053c2964131826215140a585bc8263053c0a9853a8243137c2f6828d0bcd03860aa84748033003400c409f824200d404f824f05c102de05b8477026e124205bc13b029a14ba04fc121013e02dc01a40c58ba20a1a05fc5bd0272163205bc18f03960df417080bf017a031405a80b701c2036c0dd81b503e60d0c0e4827f031a070c0988149029604dc2c541498a96052429e42e1894205342a241a387be062c23b416b81260f8c220818300e605dc19f4121813e00d40a7815502a6048410b80bf08e904861bc8473024202fa0acc38d01a60a3416241438aba15a40d084ba822b03640a441038a42056c24141018af606bc2b440e38fae148201ac579006a027c1be8115068a038c3c2830301ba0b84080837f028611b422f8467034e015437b40e3822a00d404f81cb020605ac0a381010066012c06280db02b206a434286f700aa01c4277814901c505ae1be83450af5056625881590971040e1be834506f2068c177816b02061e4a0b5c1a902d5045601a8115013d040e18e83650205038e06d80e309e50aee3e782c482d712e40ae845e822b040408a821702d602fc15d837f8d32) (ReplayFast.packedGroup 6 0x3fc03083970e2e004c00a82290e1a1ee40b685fb0e11004e38b8025002608a400b870d00021ee417b82d08027087c00980c101d21c343dc8708804b0014001802500a6005a030c22507fa0eac0bf808b00c2018c002844a83370d54135814c81fb041c07e8714833319ec33b867306aa09ac1f28679044a06641fb82cf062e0f54336816d037a08ac33487b9072e04941cd41998cee0d541f286570ce609ac10f82d7044a0fcc1fc83f703fe08cc20883d50cd2044c0de83190cda1ee41cb817f0331053633d83ef0e3103de386866d01fe1d12065c6fb0c9a1bfc37480df0df9028e065814d07c1024605180910c26081c10181908123028c07b82d305ae024410382030bfa03fc0cd82e485a7028c30c4231801a0f6419b83a3046103060bb8317057207241f9833103fe03040dc42cb84d60ee2118c0ff0f5d055e135815682770b2c16f400980f60d3c1e4813b089e03a400480b0834b0b4c1738428833304941ae833a8303055c167832281ab035423541638ee60c5c3a24157887a0c92085c64f0cfa0c6434c4087816e055c290404d8cde1d343a787550332089a005c021043e0bac0448087042a08c411382d1070a0fcc01d840502160bf418884350162013400580e8818306040b140a9818202a2059c291016501d60d2807485ef047438440cb818e03240658460858f124c01184f8822f045c045800500b908ee32987070de61c1406f870083ab1c5c38486a5036e1c4a06cc2fb01b1017e0be805e821b1dec3bb877d0d021d2406fc30b016e0dfc1658230805300841eb83a707aa043401481d505ed0276195854e80ff091c06f82c7013a01fc11d412f848e08ea057c7570d6e0e043a640a9853a04bc1b7406d815a02a4057806c873b005433a4077834a01da15ac5a50342139a05ac7ad008502ce12c80b5056a0ddc059431982ee0c620dfc209076e19da08ac1150b01047e08f81be84e7159c1ce4115822a15ba05ec0bd04e503be16b80ee883f1eec11d41c58f8607121aac6ef06aa192220ec5bd02d6179a209c5eb02d617020f9c36503e60db2205c50d02d613fa201c69701f619920dfc1bf0ee1026e05b809a8503102c14084028817139421c44038a160a8c2ea43ff8eca1dd43a382b70de10fbe07f8772868b0d1408280fb0cc10fb638c86df02ee1c321f4c6ed0e8605dc3b743e58c8203fc35243e1880612aa1efc2ad05620acc2fb439d8d1603e439043058b1e089a0d4c0b70609040e0d4810286fb008c35b417b8972052c25e412f825e04420bcc37d02f61bcc0bc875e82f705ec0be86e886fb1d2c3ac817f0dcd0de61f180be86ab03fc36f43458d2a03e4393432b81f6041433342f5873a100216ac549094a138c2e582d50bdd08c611882f4860b035c1954197860a0d541a24191832e06441be4195832a0de21e9c0b707a50c16180830487a71bc4371811d0d390c160e78521039e0c1405b874d0e1e08fc3aa425b816e1482093c12704b50ea6240814b09090d4e17583a8846310ac11341f386a607ca10ec51f02d6148a0c5c28d0bc5027e1e98231043a093c04f818b04120bbc33743d3849a08c21e3c4df05e2138a1a5c2f10bd50b5600a80cf05a90a3e1fc8337051d062e1a580b7078e062c27043c7816e0d2c18087be84630f4c118834b04de0312180c301078d060e17e818287a70d2c1ef830186020f4c26143df86960f1e1e3854687a70c040d384e0879f1ba43af81770e7d0f2e1968342878f14cc0d484b4876f14842bd82dd0af10eb6377877302ee1d121c8c6e70eb205dc39e4381836e1cb219fc391008d0c5626b859900aa1422177c2ef067e0c542c9435786e20fa210dc0b70af1074e3ac86e704d61d320c5c21b03161d5419b8758835b06b40e942c3816e0b0a093c381024d077605b87c0808302dc020415183ba05420b3c11d02cd0c560d584c285df0cfc2994191832e06440d084cc839f0bbc0e742ff862a0c4a12dc4f90b2607842d1412784b6049c2b940f185fe03c212dc1db03b213da0aac1550af5079e2b4816b0aed06c61b7825b03ce0d5a0d6c301035a067c0d384d2835b16840d881ad09810e8629d816b0a850e7e299853b032214da1cbc75d0ce203fc388438183ae078c0f2850486cf02dc1f74205816e08121a0c0b70e5a1d5c08e86b680e701cc24f405f84d6017a04cc4db071a0262197c32f028907161c58340821f0714087410381a6040a139c0db013906d63d58342832706d413941498b46138c0c985ac80e7124c23584a508c601cc251413186ce16ea05bc03502921f3409880a1016d0dfe08282e286fb16ac0c984ce86f70cb41a243698a1e07742de4285850a1682046c753011a1ada147c40b051d0a2e0ac84470515058e0bb8162856f09ac3da83fe83db0d4c0f6836881c70cb4071425b856e096a1bcc2b7072d0dbe15b838081870adc06140b983c202e21b3c5b70506133a114c17704510d8e00a802a86c3136c26e82a109c50cfe19f81a5033e133a19fc4b5034214ea19ec5eb0672138a030c7b500c10cee19282cf07350ce614185dc80bf017c15c4153834213a206cc0d902a50cae01183ac86530cac1a3432781ae0112181c3c3012d054e0a981c084f70a842a040bb84b202ec13d419586fa0d1205ac291056a02d413d4139832a04e210dc18f043509d60678015071e))) (q (q (ReplayFast.packedGroup 6 0x1e42e7806b0bc202cc2ec824f00ce12840128049006a01141d88407006601ec2d840798a1e15e40f480c7006a093c12384a10b9200c4012842f00f1017e037805e80d701ac12784a080d715e4152807d010a00d40648097004a0f141d98045009300c412385c8806702cc2ec87dd0102137c04a85ec8027004c01b8013014207ca009c0350142093c009806b011202d42dd824b0092036c05082510b7a028417884cf0142093c069803304fe04c40e88190806702840198100816b0224068824f0142004c0d08251016a0452068c089049e094412580d109960c7426384c9098a077c06c40d18112075c009818f01a2027e13f809e81a3093c0b584dc8113004c050814280d7004c05081430142049c12780d1002601ac044824b021e044c0a985a6821f093c12882b4811301ac0508089049e004c0508127049605ac13f833d03a20522035c0a1049e16ec05082510b7a043c050806a821f0284128810f0a05044e1788112809302842e0401381420a1c050824f017a004c05081f90ce2012403880ca822b092c0ce859d0b26167c06c8596820b05cc1654089849e0344128824b020a0bc40444113849e070417d85c68113044c04484f103be036428341138afa049c06c85ca81130a9c0f08088821f13fc2b4806b80d61702085c34b0aed04160ef840d054e143a024c24f01a20944093840b0826107408281e700d6077417d8048820b10d421b841b07ce029422a85ba8027138c25684cf00261372080c1830532162207fc1af01d217ac13f814a81fb0e440be81710dc901de00a807681f703743c480b10a8903e63e380dd0f1203e40f5816903e200d404285210a6608142a483e906b60ffa07cc1eb022503de01a86490cda05dc33d40798552008c03c4083854e020a020c01503c601d402a804081d303dc25280a10bd61704074828a81ef00d42f5828d073a1522074c0b70af90336128812081731f4422640ab82fe1b9200bc017079d00fe2e084a50bd600fc2f74029823600a2048c2bd050102261ab81c0810706a411680ab06061052029c08300a501ae0f480cd054e0bc4048837104f9002618b821f02ee1ef4027815705720adc05c822907e602241c1806b03fe002418c40a1814203cc088800b0a4214cc1e980bd0279038e071854304f61522071c01506c1037e17a822480af015c18a409b828e0c3c2804011802203a2043c6e70dea1be437b80df0c9500d612d803502b6021c05b800b01e602842414035806a086a043c08704a2026a061c00b01c603d205cc31702ee072202bc0b900ae12b2060c1b3016303d40054041877a0f041e183b3008101ee0fe807b0161015e02b805b098502e602b805909f102d62ae85a305e2167a007c0b50245002600780088163003c1ca40a9801e02c2053c00f06e902763078312806f0db40f7816d022602743ec87ab031a03cc01b841e813b183c04e836d0f1e01fc1b280f5014e002c05b81cb010a0b0c1e9820506ce012c0ea82310741029e1bb810f015204d204ec09d017a1e3c043409d86da07bc0e580bd0f1e01fc2ae809d014e044c05c856d0902147c00580f301ea1f3401b83cb0ade15ac25c827f04e902e608983310172147406083ad01ea146c1f6816105ae0b943a040c1879609fc10e40b9833e002c1c880f301ea061c1a187cd006e09fc1d4814b02f604542bf8015067d029e1b681ef02d902763c7836d03de157408081bb02da0e42024c24b0b8d003e0078049013a030415f822507f2103c1558631001e012404e80c1044a0fe420782ab017218d40538638817308dc31580b90c710306007804901820274024800f05660ac4311835b018604bc3dd82390bf209642fa40c3855e08e415982ad07be09642f940c18c42097c311409d8182003c04e86228183003c13282690c090126313800f009218dc060863c8093030c3168049046e18ca024c00f04c2088c1cc83f9009218ea061c63d001e0b1405c40c184c6029e15882ad014d02e611287b70441029e1478224813b09941358606801f07d431785ff05660ac4007822f084a0fcc1138628812302dc178820c80c702440d8406181220dba029c091018500fe0ae816a804b00942bc4027848e107a012c0230a1d005e0b981750475004e15380b88017002c05b8017004a009c00980fb007e047c185822507e60d4c0ff86550226191c04e87b9037a0c6432c403f8016004c00b8025016e09cc08f830b044a0fdc1ea82f906be0d12009c027004a005c0058013080609cc04e80b700a6193a009c00b004e198c0128013002e047c11283f3080a07fc053866b0f721024085402780160274005810501f2005c0098025007e1b8405b802704e61ca4029c17f06ba0602013c22507e60ff40ff83ab004e1c2c08981bd03860c6438d4025802e002c029810501f200943704053802e002c02980250c9d014e00b800b01f6191c012c26b0139005e0058017020a03e4392401780161a4407d865e8027004c3218013001603ec31f40138d56002e00986bf00261dc40058397033208f40cd8125044a0ff41dd83ab06aa045c04583628017004c30b861b033208f40cd8771044a0fcc0ff8355002e1cc4161800a802f0d5400987b9022603dc0b183ad037a0592005c00b036d004e1aa819901fe1a940a6819901fa073c11e819b044a0ff41d583a507e6) (ReplayFast.packedGroup 6 0x52c13f826f0fa9005e15e801704fe011a00bc045001e17c406b8035002e012416e8548802f17c42a481a70b45002601b80350012012c2e94009806e1f6c12380090be1003e00780248027003c2e74011801e004a006c00f00d500260078068800f00040bf81cb02f21bbc00483fb0dbe0b5c07380030d3a0494005860306ba1bac003821f044e085411f831b066a0ccc0d2842707e60ff417480a707a20eac1ee8075011e14c4017802a800f0b94375400584de00d4007800500020174003836d04da091411c8241001a00441388279002e03f4026830d0359005e01b81bb03da085c0294011800a0a5a006c29304b9001e007800300ba090c007805d047209b412a80250216000412e829304ee0a7c031806105e20d3401c85e50b8204a42248512800b003c001800100960014148829504da009412a8027053e091c17883c70b9617742f882350089001600785cf0aea0bc401385d280030044003817900121d7c1fd815f0e32000c3b9823b0ece0b5c3618227024a022c171821107e60fdc182830707a200a40008005003a116c077812b00960f6c1bc8042800f001c399823b00060bac3b386c3040a00340108215037a0c141ac808503ed00363b386c30456016c0b3400784761ee4086816f009e1d6408480110ece1dcc11d821f000619ec00d871901ce0034113823f042200640e383f3060e0c24067807100b20f4400380df0a6200b409c83db025500463b3823b0016005c004810d02de013c3ac867b0022006e08880f5025a061c14e806080231b0c11383f3043e0814399801104ad005e005877307f61d64083867a80130f3c00b80ab0219000e3b8801b000619e4004874707f61c5c005801f0d8100263b286f10cf21dd430e80090d81006e36080030cf2006c1fd87470eca1bc430e877500130414004401b8eca19e438b800b0031000e33c87570006041c3b840038de219e43ab806f0eca00c41fe83a50036000c02f877480631d9437882b90ee9007e16b803b007a0034073861d0eca087c1728227047e071c1c583f307a210040768065076a10c421a83e3015202fc028801e801f00c403c800f037100c603980790366027412680b101f200c203cc7cd01e6065a039c313006a0934039800f0a76150c1cf814b04fe064a039c00b001e03c2024c119014a0dcc0e240238aba09fc1b680370396012427c859d00460d941a8859a8047008c03940758cf605fc324407380fa0a8c070403f85c204da018c0310a9100562718549002a0112009c013007d01b600982c680d7004c0df406980260b52033c0130411017600982528093004c249404580261292021c7b500b900ce10f83cd044d003e126800e8063004c23a84ed0a86020c290400f801e063c1bd8300801f003c0188035002600cc29d84970b76133c00a80370b820e1c14d85b7049216cc259827f03a100ce019800f0086112402287cd02da03cc03440478be203a42714045806a1f340a282970ed61aec08e81110e5d010e02285768067003c06e8788801f003c0198013008e120c02184f0808f06cc1a082190f720622021c033001e06cc01a801300860df410440438066003c0d98041806a19ba007c0350026003c2a1849f09ba00541648648801f003c288801308d6035c01a80d5095a056420c83b30171003e0098045001e118c2518159082a0f0c039849303c604fc3dd849c801f011401a8023001e09fc0a280c5039a04cc14281e30082010c1d783c30c1a062c26d40418026005404c86b4801f01140118035001e0104270812308320ecc3c3824909a9010601a80150a8e05641c6841907660c9c05681a30575003e0118035001e151c27080410b41011601a80130906055425d857b04120e34226806d077d00ce00980310136125c29d8035099e005402283f10065011601884cf09fe16ec00984970a760ec41d783b301260f0c20c822d02b217042df832d0b26019c03a813f04fe04c414485b9017616d2018c0350026082c0228047031e00c4051824d0a86127c26e850d002a01241d983eb041e07642ce406783960dac0a04031808e063c0228035002609342a1849f09ba005412485c70062084c01b85ea809300d41f882490b8d011e0228013029e011401a824d0a8613740d587ca808b00d4023814b04fe0bfc01a8047029607ec0228049006e183c13f806106a2024412481d0809300d4023814b057a0cba023c045041600d40c781ad006e0cb41a4819504fe05040b5404580260e4c02282bd041600d402481ad03f6052c150827f028a031412481330b8a127407180468093082c1778035029609fc1e54045894a152412485cb006208042714039806a17c407f84e2806709242d94025808a128401980490072099c01a80250d79011605080448093012401b85ee809315e42cf80450072179c26f80330bc20a840f2810301f617b2022c049006e00e42f385bd0726011425080330bc2143c03e826702a215e2024c0390bce16f401985e1006a17bc1508049081901162de80390bce00cc01a84df017a099c2bc83690d6609fc06682830582176201cc07f00661784287806b004e17ba019c0330f7617ba019c04500ce00cc2de83890072091c2e4803109be08042a24033807200cc26f406780fe00e2024c1db0b3d00e611c80450072094a022c013094100ce28780c701ca)) (q (ReplayFast.packedGroup 3 0x14142800704fe06d2008c7a903e5001e0138007000a008a003c007016e1aea003c005006e01b2002c037000a015c1ac8005016e000c000800707a6032c3dc83ad0dd61b9411380eb062e0fe41fa83f708220c841ea801100260bcc18f813a802302dc375800305da00cc16c82db00960b32004c4e3002a168c00885eb006a002428980550c91004600a84e3001e011406b8035002209fc052803f082e02b404985a300ee1522008c4e3001e0e3c0228035002200fc056849b031e005c1a3832d0291004600b84e3067200440c783288023005c008854901820102008c019013e15f415e819d002100662e08035031e) (ReplayFast.packedGroup 2 0x6a001400080c30019000600080070012003c00580f6800300d400380030286021c0468000801f000c033400182f200040e987b9015d002e0c2800b0019000607e8000801b000c2904009800602c4290400780061572002c00d000702dc001800500120bc40074005806e001c13f8011000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11807 : (runProg 5 (evenMask 217) (s11807,get4 s11807 0) p11807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h84 h86 h88 h90 h100 h102 h110 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u102 (R u66 Z1757 66) 102) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u101 := (R (R (R u102 (R (R Z1975 u70 70) u98 98) 102) u110 110) u118 118)
  have u104 := (R (R (R u102 (R (R Z1976 u70 70) u98 98) 102) u110 110) u118 118)
  have u40 := (R u104 Z2030 104)
  have u37 := (R u101 Z1871 101)
  have good : Claims4 f s11807 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 (R u15 Z1573 15) 63),Z3684,(R Z6106 u74 74)⟩,⟨(R u79 Z660 79),Z2248,(R Z4788 u86 86),(R (R Z6817 u68 68) u122 122)⟩,⟨Z987,(R u127 Z2852 127),Z5144,(R (R (R Z7136 u74 74) u98 98) u122 122)⟩,⟨Z1341,(R (R u127 Z3263 127) u128 128),(R Z5412 u86 86),(R Z7641 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),(R u49 (R u1 Z1675 1) 49),Z3765,(R Z6547 u98 98)⟩,⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z2351,(R (R Z4865 u36 36) u100 100),(R (R (R Z6898 u70 70) u74 74) u116 116)⟩,⟨Z1091,(R Z2986 u50 50),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R Z7350 u116 116)⟩,⟨Z1406,Z3352,(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R Z7732 u118 118) u122 122)⟩⟩,⟨⟨Z374,(R u104 (R u101 Z2004 101) 104),Z3860,(R (R (R Z6717 u68 68) u70 70) u88 88)⟩,⟨(R u79 Z754 79),Z2477,(R (R Z4968 u76 76) u90 90),(R (R (R Z6957 u70 70) u88 88) u118 118)⟩,⟨Z1188,Z3096,(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R Z7491 u88 88) u98 98)⟩,⟨Z1471,Z3436,(R (R Z5716 u36 36) u100 100),Z1471⟩⟩,⟨⟨(R Z484 u2 2),Z2144,(R Z4740 u76 76),(R (R Z6775 u68 68) u110 110)⟩,⟨(R u79 Z792 79),(R Z2669 u50 50),(R (R (R Z5019 u36 36) u76 76) u100 100),(R (R Z7065 u74 74) u116 116)⟩,⟨Z1236,Z3200,(R (R Z5339 u86 86) u90 90),(R (R (R Z7527 u88 88) u98 98) u110 110)⟩,⟨Z1516,Z3560,(R (R Z5780 u36 36) u100 100),Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u79 Z1599 79) 127),Z3721,Z6242⟩,⟨Z682,Z2255,(R Z4797 u86 86),(R (R Z6835 u68 68) u110 110)⟩,⟨Z1023,Z2870,(R (R Z5150 u36 36) u100 100),(R Z7293 u88 88)⟩,⟨Z1390,(R u63 Z3268 63),Z5456,(R Z7678 u110 110)⟩⟩,⟨⟨(R (R Z272 u2 2) u38 38),(R (R (R Z1736 u2 2) u36 36) u50 50),Z3810,(R (R Z6567 u98 98) u122 122)⟩,⟨(R u15 Z731 15),Z2367,Z4901,(R Z6921 u70 70)⟩,⟨Z1130,(R u63 Z3025 63),(R (R Z5207 u84 84) u86 86),(R (R Z7395 u116 116) u118 118)⟩,⟨Z1410,Z3378,(R Z5585 u90 90),Z1410⟩⟩,⟨⟨(R Z379 u40 40),(R u104 (R u102 Z2059 102) 104),Z3873,(R (R (R Z6734 u68 68) u74 74) u88 88)⟩,⟨(R u15 Z760 15),(R (R Z2503 u110 110) u128 128),(R (R Z4976 u76 76) u90 90),(R (R Z6972 u70 70) u98 98)⟩,⟨Z1192,(R (R Z3122 u116 116) u128 128),(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z7500 u88 88) u122 122)⟩,⟨Z1499,Z3458,(R (R Z5765 u36 36) u100 100),Z1499⟩⟩,⟨⟨(R u79 Z557 79),Z2155,Z4757,(R (R Z6779 u68 68) u88 88)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2705 49),(R Z5053 u76 76),(R (R Z7084 u74 74) u88 88)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z3226 u110 110) u122 122) u128 128),(R (R (R Z5363 u36 36) u86 86) u100 100),(R (R Z7558 u88 88) u116 116)⟩,⟨Z1520,Z3615,(R (R Z5784 u36 36) u100 100),Z1520⟩⟩⟩,⟨⟨⟨Z147,Z1629,Z3746,(R Z6310 u98 98)⟩,⟨Z691,Z2269,Z4810,(R (R (R Z6845 u68 68) u98 98) u116 116)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R Z2884 u40 40),(R (R Z5155 u36 36) u100 100),(R Z7309 u88 88)⟩,⟨Z1395,(R u63 Z3273 63),(R (R (R Z5511 u36 36) u90 90) u100 100),(R (R Z7685 u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1788 u36 36),Z3828,(R Z6659 u110 110)⟩,⟨(R u15 Z741 15),(R u63 (R u15 Z2420 15) 63),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z6934 u70 70)⟩,⟨(R Z1176 u88 88),Z3071,(R (R Z5224 u84 84) u90 90),(R (R Z7408 u88 88) u116 116)⟩,⟨Z1414,Z3394,(R (R Z5669 u36 36) u100 100),Z1414⟩⟩,⟨⟨(R u1 Z423 1),(R u104 (R u102 Z2072 102) 104),Z3879,(R (R (R Z6746 u68 68) u74 74) u118 118)⟩,⟨(R u15 Z764 15),(R (R u49 Z2524 49) u50 50),(R Z5008 u76 76),(R (R Z6989 u70 70) u116 116)⟩,⟨Z1196,(R u127 Z3153 127),(R (R Z5313 u86 86) u90 90),(R Z7507 u88 88)⟩,⟨Z1504,Z3498,(R (R Z5772 u36 36) u100 100),Z1504⟩⟩,⟨⟨Z580,Z2189,(R (R Z4770 u84 84) u90 90),(R (R Z6795 u68 68) u88 88)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z2768,(R (R (R Z5078 u36 36) u86 86) u100 100),(R (R (R Z7093 u74 74) u88 88) u118 118)⟩,⟨Z1292,(R u63 Z3238 63),(R Z5371 u86 86),(R (R (R Z7564 u88 88) u116 116) u118 118)⟩,⟨Z1542,Z3620,(R (R Z5788 u36 36) u100 100),Z1542⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u36 36),(R (R Z1654 u88 88) u128 128),Z3761,(R (R Z6390 u88 88) u116 116)⟩,⟨Z696,Z2318,Z4855,(R (R (R Z6882 u68 68) u116 116) u122 122)⟩,⟨Z1080,Z2966,(R (R (R Z5194 u84 84) u86 86) u90 90),(R (R Z7319 u88 88) u122 122)⟩,⟨Z1400,Z3320,(R (R (R Z5544 u36 36) u90 90) u100 100),(R (R Z7727 u110 110) u116 116)⟩⟩,⟨⟨Z353,(R u102 (R u101 Z1899 101) 102),Z3842,(R (R Z6691 u110 110) u116 116)⟩,⟨(R u79 Z745 79),(R u127 (R u79 Z2446 79) 127),(R (R Z4941 u76 76) u86 86),(R (R Z6948 u70 70) u88 88)⟩,⟨Z1184,Z3086,(R Z5244 u84 84),(R Z7442 u118 118)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3418,(R (R Z5712 u36 36) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z475,Z2110,(R Z4243 u84 84),(R Z6766 u68 68)⟩,⟨(R u15 Z768 15),Z2652,(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R (R Z7034 u70 70) u116 116) u118 118)⟩,⟨Z1200,Z3177,(R Z5326 u86 86),(R (R Z7511 u88 88) u122 122)⟩,⟨Z1512,Z3524,(R (R Z5776 u36 36) u100 100),Z1512⟩⟩,⟨⟨Z591,Z2219,(R Z4782 u84 84),(R (R (R Z6804 u68 68) u88 88) u118 118)⟩,⟨Z976,(R (R Z2779 u38 38) u50 50),(R (R (R Z5105 u36 36) u90 90) u100 100),(R (R Z7116 u74 74) u118 118)⟩,⟨Z1300,(R u127 Z3254 127),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z7630 u116 116) u118 118)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3637,Z5827,(R (R Z1552 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u79 Z1589 79) 127),Z3701,(R (R Z6113 u74 74) u88 88)⟩,⟨(R (R Z669 u69 69) u73 73),Z2249,(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z6824 u68 68)⟩,⟨Z988,(R (R Z2855 u115 115) u117 117),Z5145,(R (R (R Z7170 u74 74) u116 116) u118 118)⟩,⟨Z1364,(R u63 Z3265 63),(R Z5415 u86 86),(R Z7642 u122 122)⟩⟩,⟨⟨Z261,(R u49 (R u1 Z1679 1) 49),Z3773,(R (R Z6555 u98 98) u110 110)⟩,⟨(R u15 Z726 15),Z2352,(R (R Z4866 u36 36) u100 100),(R (R (R Z6899 u70 70) u74 74) u118 118)⟩,⟨Z1092,(R Z2989 u50 50),(R (R Z5204 u84 84) u86 86),(R Z7351 u118 118)⟩,⟨Z1407,Z3357,(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R (R Z7767 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R Z376 u40 40),(R u104 (R u101 Z2006 101) 104),Z3861,(R (R (R Z6728 u68 68) u70 70) u116 116)⟩,⟨(R u79 Z757 79),(R Z2478 u40 40),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R (R Z6958 u70 70) u88 88) u122 122)⟩,⟨Z1189,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R Z7497 u88 88) u110 110)⟩,⟨Z1478,Z3452,Z5751,Z1478⟩⟩,⟨⟨(R Z485 u2 2),Z2150,(R (R (R Z4741 u36 36) u76 76) u100 100),(R (R Z6776 u68 68) u116 116)⟩,⟨(R u79 Z793 79),(R (R Z2670 u36 36) u50 50),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z7068 u74 74) u88 88)⟩,⟨Z1259,Z3201,(R Z5352 u86 86),(R (R (R Z7528 u88 88) u98 98) u116 116)⟩,⟨Z1517,Z3575,(R (R Z5781 u36 36) u100 100),Z1517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1606,Z3729,Z6246⟩,⟨Z688,Z2258,(R Z4798 u86 86),(R (R Z6836 u68 68) u116 116)⟩,⟨Z1046,Z2872,(R (R Z5151 u36 36) u100 100),(R Z7304 u116 116)⟩,⟨Z1392,(R u63 Z3269 63),Z5461,(R Z7679 u116 116)⟩⟩,⟨⟨(R (R Z273 u2 2) u38 38),(R (R (R Z1737 u2 2) u38 38) u50 50),Z3813,(R Z6587 u110 110)⟩,⟨(R u15 Z732 15),(R Z2369 u38 38),(R Z4910 u76 76),(R (R Z6929 u70 70) u116 116)⟩,⟨Z1153,(R u127 Z3050 127),(R Z5211 u84 84),(R (R Z7396 u116 116) u122 122)⟩,⟨Z1411,Z3380,(R (R Z5598 u36 36) u100 100),Z1411⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R u104 (R u102 Z2060 102) 104),Z3874,(R (R Z6736 u68 68) u74 74)⟩,⟨(R u15 Z761 15),(R u49 Z2514 49),(R (R Z4978 u76 76) u90 90),(R (R Z6979 u70 70) u116 116)⟩,⟨Z1193,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5307 u84 84),(R Z7501 u88 88)⟩,⟨Z1500,Z3460,(R (R Z5767 u36 36) u100 100),Z1500⟩⟩,⟨⟨Z567,Z2156,(R (R Z4758 u36 36) u100 100),(R (R Z6790 u68 68) u116 116)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2707 49),(R (R Z5057 u84 84) u86 86),(R (R (R Z7085 u74 74) u88 88) u98 98)⟩,⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R (R Z3227 u110 110) u118 118) u128 128),(R Z5365 u86 86),(R (R Z7559 u88 88) u118 118)⟩,⟨Z1529,Z3617,(R (R Z5785 u36 36) u100 100),Z1529⟩⟩⟩,⟨⟨⟨Z149,Z1630,Z3756,(R Z6354 u88 88)⟩,⟨Z692,Z2271,(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R (R Z6846 u68 68) u98 98) u118 118)⟩,⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),(R (R Z5156 u36 36) u100 100),(R (R Z7310 u88 88) u98 98)⟩,⟨Z1397,(R u63 Z3274 63),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z7686 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1789 u36 36),Z3830,(R Z6667 u118 118)⟩,⟨(R u79 Z742 79),(R u63 (R u15 Z2421 15) 63),(R (R (R Z4923 u76 76) u84 84) u90 90),(R Z6935 u70 70)⟩,⟨(R Z1179 u88 88),Z3073,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R (R Z7410 u88 88) u122 122)⟩,⟨Z1427,Z3395,(R (R Z5709 u36 36) u100 100),Z1427⟩⟩,⟨⟨Z460,(R u104 (R Z2081 u100 100) 104),Z3881,(R (R (R Z6747 u68 68) u74 74) u122 122)⟩,⟨(R u15 Z765 15),(R u49 Z2595 49),(R Z5010 u76 76),(R (R Z6990 u70 70) u118 118)⟩,⟨Z1197,(R u127 Z3154 127),(R Z5315 u86 86),(R (R Z7508 u88 88) u110 110)⟩,⟨Z1508,Z3506,(R (R Z5773 u36 36) u100 100),Z1508⟩⟩,⟨⟨Z588,Z2212,(R Z4773 u84 84),(R (R (R Z6796 u68 68) u88 88) u98 98)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R Z2774 u38 38) u50 50),(R Z5084 u86 86),(R (R (R Z7094 u74 74) u88 88) u122 122)⟩,⟨Z1294,(R u63 Z3241 63),(R Z5372 u86 86),(R (R (R Z7565 u88 88) u116 116) u122 122)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3632,Z5819,(R (R Z1547 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z1656 u88 88) u128 128),Z3762,(R (R Z6391 u88 88) u116 116)⟩,⟨Z697,(R u101 Z2338 101),Z4856,(R (R (R Z6883 u68 68) u118 118) u122 122)⟩,⟨Z1085,Z2969,(R (R Z5195 u84 84) u86 86),(R Z7329 u116 116)⟩,⟨Z1402,Z3324,(R (R (R Z5546 u36 36) u90 90) u100 100),(R (R Z7728 u110 110) u118 118)⟩⟩,⟨⟨Z354,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z3847,(R (R Z6695 u110 110) u118 118)⟩,⟨(R u79 Z747 79),(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R (R Z6954 u70 70) u88 88)⟩,⟨Z1185,Z3087,(R (R (R Z5258 u36 36) u84 84) u100 100),(R (R Z7486 u116 116) u118 118)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3420,(R (R Z5713 u36 36) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z478,(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z4733 u76 76),(R Z6767 u68 68)⟩,⟨(R u79 Z786 79),Z2654,(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R (R Z7035 u70 70) u116 116) u122 122)⟩,⟨Z1201,Z3194,(R (R Z5329 u86 86) u90 90),(R (R Z7518 u88 88) u110 110)⟩,⟨Z1513,Z3539,(R (R Z5777 u36 36) u100 100),Z1513⟩⟩,⟨⟨(R u15 Z621 15),Z2238,(R Z4784 u86 86),(R (R (R Z6805 u68 68) u88 88) u122 122)⟩,⟨Z977,(R u63 Z2814 63),(R Z5112 u90 90),(R (R Z7118 u74 74) u98 98)⟩,⟨Z1301,(R u127 Z3256 127),(R (R (R Z5380 u36 36) u86 86) u100 100),(R (R Z7631 u116 116) u122 122)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3639,Z5855,(R u63 (R u15 Z1563 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u79 Z1595 79) 127),Z3703,(R (R Z6131 u74 74) u98 98)⟩,⟨Z671,Z2252,(R Z4795 u86 86),(R (R Z6826 u68 68) u116 116)⟩,⟨Z989,Z2859,Z5147,(R (R (R Z7171 u74 74) u116 116) u122 122)⟩,⟨Z1369,(R u63 Z3266 63),(R Z5416 u86 86),(R Z7647 u98 98)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38),Z3794,(R (R Z6562 u98 98) u118 118)⟩,⟨(R u15 Z727 15),Z2358,(R (R Z4867 u36 36) u100 100),(R (R Z6918 u70 70) u88 88)⟩,⟨Z1096,(R Z2990 u50 50),(R (R Z5205 u84 84) u86 86),(R (R Z7359 u98 98) u116 116)⟩,⟨Z1408,Z3359,(R Z5581 u90 90),(R (R (R Z7850 u110 110) u116 116) u122 122)⟩⟩,⟨⟨(R Z377 u40 40),(R u104 (R u101 Z2007 101) 104),Z3866,(R (R (R Z6729 u68 68) u70 70) u118 118)⟩,⟨Z758,(R Z2479 u40 40),(R (R Z4971 u76 76) u90 90),(R (R Z6968 u70 70) u116 116)⟩,⟨Z1190,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R Z7498 u88 88) u116 116)⟩,⟨Z1482,Z3455,(R (R Z5763 u36 36) u100 100),Z1482⟩⟩,⟨⟨(R u15 Z518 15),Z2153,(R Z4748 u76 76),(R (R Z6777 u68 68) u118 118)⟩,⟨(R u79 Z794 79),(R (R Z2671 u36 36) u50 50),(R Z5049 u76 76),(R (R Z7082 u74 74) u88 88)⟩,⟨Z1260,(R (R (R (R Z3224 u110 110) u118 118) u122 122) u128 128),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R (R Z7529 u88 88) u98 98) u118 118)⟩,⟨Z1518,Z3589,(R (R Z5782 u36 36) u100 100),Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1617,Z3735,(R Z6254 u98 98)⟩,⟨Z689,Z2261,Z4802,(R (R Z6837 u68 68) u118 118)⟩,⟨Z1048,Z2877,(R (R Z5153 u36 36) u100 100),(R Z7307 u88 88)⟩,⟨Z1393,(R u63 Z3270 63),(R (R Z5470 u36 36) u100 100),(R Z7680 u118 118)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1786 u36 36),Z3816,(R Z6595 u118 118)⟩,⟨(R u15 Z735 15),(R u63 (R u15 Z2411 15) 63),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z6930 u70 70) u118 118)⟩,⟨Z1168,(R u127 Z3051 127),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z7399 u88 88)⟩,⟨Z1412,Z3392,(R (R Z5616 u36 36) u100 100),Z1412⟩⟩,⟨⟨(R u1 Z408 1),(R u104 (R u102 Z2070 102) 104),Z3875,(R (R Z6737 u68 68) u74 74)⟩,⟨(R u15 Z762 15),(R u49 Z2515 49),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R Z6980 u70 70) u118 118)⟩,⟨Z1194,Z3124,(R Z5310 u84 84),(R (R Z7502 u88 88) u98 98)⟩,⟨Z1502,Z3464,(R (R Z5770 u36 36) u100 100),Z1502⟩⟩,⟨⟨Z569,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R Z4768 u84 84) u86 86),(R (R Z6793 u68 68) u88 88)⟩,⟨Z940,Z2757,(R (R (R Z5063 u36 36) u84 84) u100 100),(R (R (R Z7091 u74 74) u88 88) u110 110)⟩,⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z3229 u110 110) u118 118) u122 122) u128 128),(R Z5369 u86 86),(R (R Z7560 u88 88) u122 122)⟩,⟨Z1530,Z3618,(R (R Z5786 u36 36) u100 100),Z1530⟩⟩⟩,⟨⟨⟨Z158,Z1631,Z3759,(R (R Z6362 u88 88) u98 98)⟩,⟨Z694,Z2280,Z4835,(R (R (R Z6878 u68 68) u110 110) u116 116)⟩,⟨Z1078,(R u49 Z2920 49),Z5191,(R (R Z7317 u88 88) u116 116)⟩,⟨Z1398,Z3317,(R Z5539 u90 90),(R (R Z7694 u98 98) u116 116)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3831,(R Z6675 u110 110)⟩,⟨(R u79 Z743 79),(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R (R Z6944 u70 70) u118 118)⟩,⟨(R Z1180 u88 88),Z3082,(R (R Z5232 u84 84) u90 90),(R Z7432 u118 118)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3397,(R (R Z5710 u36 36) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z471,Z2083,Z3886,(R Z6764 u68 68)⟩,⟨(R u15 Z766 15),(R u49 Z2597 49),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z6991 u70 70) u122 122)⟩,⟨Z1198,(R u127 Z3166 127),(R Z5316 u86 86),(R (R Z7509 u88 88) u116 116)⟩,⟨Z1510,Z3517,(R (R Z5774 u36 36) u100 100),Z1510⟩⟩,⟨⟨Z589,Z2217,(R (R (R Z4774 u36 36) u84 84) u100 100),(R (R Z6801 u68 68) u88 88)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R Z2776 u38 38) u50 50),(R Z5085 u86 86),(R (R Z7108 u74 74) u98 98)⟩,⟨Z1295,(R u63 Z3247 63),(R (R (R Z5375 u36 36) u86 86) u100 100),(R (R (R Z7566 u88 88) u118 118) u122 122)⟩,⟨(R (R Z1548 u86 86) u90 90),Z3633,Z5822,(R (R Z1548 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z1657 u88 88) u128 128),Z3763,(R (R Z6393 u88 88) u118 118)⟩,⟨(R (R (R Z719 u70 70) u74 74) u110 110),(R u101 Z2339 101),(R (R Z4863 u36 36) u100 100),(R (R (R Z6887 u70 70) u74 74) u88 88)⟩,⟨Z1086,Z2978,(R (R Z5196 u84 84) u86 86),(R Z7340 u116 116)⟩,⟨Z1404,Z3328,(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R Z7730 u116 116) u118 118)⟩⟩,⟨⟨Z364,Z1977,Z3848,(R (R Z6703 u116 116) u118 118)⟩,⟨(R u79 Z748 79),Z2454,(R (R Z4948 u76 76) u86 86),(R (R (R Z6955 u70 70) u88 88) u110 110)⟩,⟨Z1186,Z3091,(R Z5265 u84 84),(R Z7489 u88 88)⟩,⟨Z1447,Z3433,(R (R Z5714 u36 36) u100 100),Z1447⟩⟩,⟨⟨(R Z481 u2 2),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z4734 u76 76) u84 84),(R Z6768 u68 68)⟩,⟨(R u79 Z787 79),Z2665,(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R (R Z7036 u70 70) u118 118) u122 122)⟩,⟨Z1202,Z3195,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R (R Z7519 u88 88) u116 116)⟩,⟨Z1514,Z3543,(R (R Z5778 u36 36) u100 100),Z1514⟩⟩,⟨⟨(R u15 Z622 15),Z2240,(R (R Z4785 u86 86) u90 90),(R (R Z6815 u68 68) u116 116)⟩,⟨Z978,(R u63 Z2815 63),(R (R Z5128 u36 36) u100 100),(R (R Z7125 u74 74) u116 116)⟩,⟨Z1304,(R u127 Z3257 127),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z7632 u118 118) u122 122)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3641,(R (R Z5974 u68 68) u88 88),(R u63 (R u15 Z1569 15) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u127 (R u79 Z1598 79) 127),Z3719,(R (R Z6155 u74 74) u110 110)⟩,⟨Z676,Z2254,(R Z4796 u86 86),(R (R Z6827 u68 68) u118 118)⟩,⟨Z990,Z2860,(R (R Z5149 u36 36) u100 100),(R (R (R Z7172 u74 74) u118 118) u122 122)⟩,⟨Z1376,(R u63 Z3267 63),(R Z5417 u86 86),Z7655⟩⟩,⟨⟨(R (R Z270 u2 2) u38 38),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z3799,(R (R Z6563 u98 98) u118 118)⟩,⟨(R u15 Z728 15),Z2364,Z4898,(R Z6920 u70 70)⟩,⟨Z1129,(R u63 Z3024 63),(R (R Z5206 u84 84) u86 86),(R (R Z7392 u110 110) u116 116)⟩,⟨Z1409,Z3375,(R Z5583 u90 90),(R (R (R Z7852 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z378 u40 40),(R u104 (R u102 Z2058 102) 104),Z3868,(R (R Z6732 u68 68) u74 74)⟩,⟨(R u15 Z759 15),(R u104 Z2498 104),(R (R Z4975 u76 76) u90 90),(R Z6971 u70 70)⟩,⟨Z1191,(R (R Z3120 u122 122) u128 128),(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R Z7499 u88 88) u118 118)⟩,⟨Z1495,Z3456,(R (R Z5764 u36 36) u100 100),Z1495⟩⟩,⟨⟨(R u15 Z519 15),Z2154,(R Z4752 u86 86),(R (R Z6778 u68 68) u122 122)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2701 49),(R Z5051 u76 76),(R (R Z7083 u74 74) u88 88)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z3225 u118 118) u122 122) u128 128),(R Z5360 u86 86),(R (R (R Z7530 u88 88) u98 98) u122 122)⟩,⟨Z1519,Z3613,(R (R Z5783 u36 36) u100 100),Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1627,Z3745,(R Z6290 u122 122)⟩,⟨Z690,(R Z2263 u36 36),(R (R Z4803 u36 36) u100 100),(R (R Z6838 u68 68) u122 122)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R Z2883 u40 40),(R (R Z5154 u36 36) u100 100),(R Z7308 u88 88)⟩,⟨Z1394,(R u63 Z3272 63),(R Z5510 u90 90),(R Z7681 u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1787 u36 36),Z3823,(R Z6599 u122 122)⟩,⟨(R u15 Z736 15),(R u63 (R u15 Z2417 15) 63),(R Z4917 u76 76),(R (R Z6932 u70 70) u88 88)⟩,⟨Z1171,(R u127 Z3063 127),(R Z5219 u84 84),(R Z7406 u88 88)⟩,⟨Z1413,Z3393,(R (R Z5653 u36 36) u100 100),Z1413⟩⟩,⟨⟨(R u1 Z414 1),(R u104 (R u102 Z2071 102) 104),Z3878,(R (R (R Z6745 u68 68) u74 74) u116 116)⟩,⟨(R u15 Z763 15),(R u49 Z2518 49),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z6982 u70 70) u98 98)⟩,⟨Z1195,(R u63 Z3128 63),(R Z5311 u84 84),(R Z7503 u88 88)⟩,⟨Z1503,Z3465,(R (R Z5771 u36 36) u100 100),Z1503⟩⟩,⟨⟨Z579,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R Z4769 u84 84),(R (R Z6794 u68 68) u88 88)⟩,⟨Z941,Z2762,(R Z5077 u86 86),(R (R (R Z7092 u74 74) u88 88) u116 116)⟩,⟨Z1291,(R u63 Z3237 63),(R Z5370 u86 86),(R (R (R Z7563 u88 88) u110 110) u122 122)⟩,⟨Z1536,Z3619,(R (R Z5787 u36 36) u100 100),Z1536⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),Z1644,Z3760,(R (R Z6389 u88 88) u116 116)⟩,⟨Z695,(R (R Z2293 u76 76) u100 100),(R (R Z4849 u36 36) u100 100),(R (R (R Z6881 u68 68) u116 116) u118 118)⟩,⟨Z1079,(R u49 Z2921 49),(R (R Z5193 u84 84) u86 86),(R (R Z7318 u88 88) u118 118)⟩,⟨Z1399,Z3318,(R (R (R Z5543 u36 36) u90 90) u100 100),(R (R Z7695 u98 98) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3832,(R Z6683 u118 118)⟩,⟨(R u79 Z744 79),(R u127 (R u79 Z2443 79) 127),(R (R Z4934 u76 76) u84 84),(R (R Z6947 u70 70) u88 88)⟩,⟨Z1183,Z3085,(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z7441 u116 116)⟩,⟨(R (R Z1443 u76 76) u90 90),Z3399,(R (R Z5711 u36 36) u100 100),(R (R Z1443 u76 76) u90 90)⟩⟩,⟨⟨Z472,Z2104,(R Z4241 u84 84),(R (R Z6765 u68 68) u88 88)⟩,⟨(R u15 Z767 15),(R u49 Z2598 49),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R (R Z6999 u70 70) u98 98) u118 118)⟩,⟨Z1199,(R (R Z3175 u117 117) u121 121),(R (R (R Z5317 u36 36) u86 86) u100 100),(R (R Z7510 u88 88) u118 118)⟩,⟨Z1511,Z3521,(R (R Z5775 u36 36) u100 100),Z1511⟩⟩,⟨⟨Z590,Z2218,(R Z4781 u84 84),(R (R (R Z6803 u68 68) u88 88) u116 116)⟩,⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R (R Z2778 u38 38) u50 50),(R Z5087 u86 86),(R (R Z7115 u74 74) u116 116)⟩,⟨Z1298,(R u127 Z3253 127),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z7596 u98 98) u122 122)⟩,⟨(R (R Z1551 u86 86) u90 90),Z3635,Z5824,(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R u49 (R u1 Z1669 1) 49),Z3764,(R Z6494 u98 98)⟩,⟨(R (R (R Z722 u70 70) u74 74) u110 110),(R Z2344 u110 110),(R (R Z4864 u36 36) u100 100),(R (R Z6890 u70 70) u74 74)⟩,⟨Z1090,Z2981,(R (R Z5197 u84 84) u86 86),(R Z7341 u118 118)⟩,⟨Z1405,Z3351,(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z7731 u116 116) u122 122)⟩⟩,⟨⟨Z365,(R (R Z2001 u37 37) u40 40),Z3854,(R (R Z6715 u68 68) u70 70)⟩,⟨(R u79 Z751 79),(R Z2476 u40 40),(R (R Z4950 u76 76) u86 86),(R (R (R Z6956 u70 70) u88 88) u116 116)⟩,⟨Z1187,Z3094,(R Z5266 u84 84),(R Z7490 u88 88)⟩,⟨Z1452,Z3434,(R (R Z5715 u36 36) u100 100),Z1452⟩⟩,⟨⟨(R Z483 u2 2),Z2142,(R (R Z4735 u76 76) u86 86),(R (R Z6769 u68 68) u98 98)⟩,⟨(R u79 Z788 79),(R (R Z2668 u36 36) u50 50),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z7054 u74 74) u88 88)⟩,⟨Z1235,Z3197,(R (R Z5337 u86 86) u90 90),(R (R Z7521 u88 88) u122 122)⟩,⟨Z1515,Z3553,(R (R Z5779 u36 36) u100 100),Z1515⟩⟩,⟨⟨(R u79 Z648 79),Z2242,(R Z4787 u86 86),(R (R Z6816 u68 68) u118 118)⟩,⟨Z980,(R u127 Z2841 127),(R (R Z5138 u36 36) u100 100),(R (R Z7126 u74 74) u118 118)⟩,⟨Z1307,(R u127 Z3261 127),(R Z5393 u86 86),(R Z7640 u116 116)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3642,(R (R Z6027 u68 68) u122 122),(R u63 (R u15 Z1572 15) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11807 ok11807)
