import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864786796906020910) (lf 120952453726250) (lf 57349)) (node (lf 1333122667058069512) (lf 1008919577906233390) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 118211661586583) (lf 1004413777510744084) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 909801898767892488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 109960827576452) (lf 138552827732092) (lf 1098986069003436100) (lf 109960827576452)) (node (lf 65424633159703) (lf 927851487286640704) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 14966784042) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 127550328799244) (lf 3408145) (lf 3408145))) (node (node (lf 434197) (lf 1008926172962832400) (lf 434197) (lf 434197)) (node (lf 1581217) (lf 15034138828) (lf 1581217) (lf 1581217)) (node (lf 1925227) (lf 1004423676470984774) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 945837291111841812) (lf 3293509) (lf 3293509))) (node (node (lf 778267) (lf 864790088797028392) (lf 778267) (lf 778267)) (node (lf 129207314768011) (lf 1044940126038065160) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727329300533) (lf 666607514057605128) (lf 68727329300533) (lf 68727329300533)) (node (lf 3359103) (lf 134148203872292) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597575) (lf 837769597188259894) (lf 891810588123512882) (lf 1597575)) (node (lf 1433745) (lf 123158725558324) (lf 1433745) (lf 1433745)) (node (lf 138003542139083) (lf 105014500835364) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 101165002031116) (lf 2105583) (lf 2105583))) (node (node (lf 1206980094170578948) (lf 1008892088101863440) (lf 1099005860212703312) (lf 1206980094170578948)) (node (lf 9076653868811560468630) (lf 1008919579114192960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 105015709941810) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1044916484390027284) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 918829991964557340) (lf 14429642887) (lf 14429642887)) (node (lf 125907571875973) (lf 9298140911126400680014) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584211023) (lf 1098989367538212938) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 101166210138148) (lf 3490127) (lf 3490127))) (node (node (lf 1826959) (lf 112163071459368) (lf 1826959) (lf 1826959)) (node (lf 100949364644899552838074382) (lf 105015306240012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 101164196855816) (lf 16712130791) (lf 16712130791)) (node (lf 819744752043212816) (lf 801732000385220646) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 10000343173) (lf 1080969474624847936) (lf 108863999836230) (lf 10000343173)) (node (lf 100617462112403) (lf 1117012566435643444) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709890977997) (lf 14965932068) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657969217) (lf 801731996492808204) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187857) (lf 8043591143241168617488) (lf 1187857) (lf 1187857)) (node (lf 16845856947) (lf 9298239982621621616704) (lf 16845856947) (lf 16845856947)) (node (lf 7986798631) (lf 111063023214666) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 1044916484390076436) (lf 3244331) (lf 3244331))) (node (node (lf 10537361555) (lf 1008911880116764700) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497927) (lf 1135039062526099568) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342685) (lf 882803388063301668) (lf 3342685) (lf 3342685))) (node (node (lf 319523) (lf 14362968104) (lf 319523) (lf 319523)) (node (lf 63228026183699) (lf 14965932044) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315284712) (lf 101164196904968) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 810733699330375708) (lf 945847186716491814) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 13355901063) (lf 15034056867) (lf 127555697737832) (lf 13355901063)) (node (lf 1387137825643986964) (lf 123158994010166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 1004400584578973734) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 107764488110092) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 981894679593959440) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671697354908) (lf 16644751560) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1621353597059760168) (lf 945863686705791044) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3391803) (lf 1044936278552674324) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875818004) (lf 8043708243428550230044) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127556839325832) (lf 860285394489851912) (lf 127556839325832) (lf 127556839325832)) (node (lf 7986896947) (lf 1099005865245966440) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 107757508788260) (lf 3342701) (lf 3342701))) (node (node (lf 88859811084653856798556166) (lf 131956428636200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7852499027) (lf 122605478903828) (lf 7852499027) (lf 7852499027)) (node (lf 16846315707) (lf 101164197216264) (lf 16846315707) (lf 16846315707)) (node (lf 13423108136) (lf 1098976173398310954) (lf 13423108136) (lf 13423108136))))) (node (node (node (node (lf 90119) (lf 123156980588590) (lf 1098999263142838314) (lf 90119)) (node (lf 10994736881380117200906) (lf 1008908583192444980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951382) (lf 945860935041040404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975708) (lf 74774039101448) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2885787659) (lf 1135026961187029059) (lf 108858899562566) (lf 2885787659)) (node (lf 101717107957911) (lf 1080973874617516096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 12818448426) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 127550597431308) (lf 3522833) (lf 3522833))) (node (node (lf 85771907383428) (lf 864776894657396764) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 123159933714522) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1098987168514957382) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 1098959680724140052) (lf 3227975) (lf 3227975))) (node (node (lf 1319067) (lf 1080962874132037672) (lf 1319067) (lf 1319067)) (node (lf 8634058123378647646346) (lf 122604674187272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905641320629) (lf 828743704423596040) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539327) (lf 1098999263142838308) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 136351656992822) (lf 97863783284786) (lf 7158066364012550996100)) (node (lf 1974465) (lf 117661435854900) (lf 1974465) (lf 1974465)) (node (lf 138003407790235) (lf 12819300388) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 1044916484389896204) (lf 2056431) (lf 2056431))) (node (node (lf 3154239495) (lf 927820693310341136) (lf 1044956067077619804) (lf 3154239495)) (node (lf 136902151184565) (lf 981902379396579392) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693605) (lf 1004411580500721714) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 6567788569145960087572) (lf 3260709) (lf 3260709))) (node (node (lf 188425) (lf 7600869292068403839004) (lf 188425) (lf 188425)) (node (lf 8412634141899923931268) (lf 123159933796442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194347) (lf 120959097602128) (lf 16175194347) (lf 16175194347)) (node (lf 3244369) (lf 990883183660941348) (lf 3244369) (lf 3244369))) (node (node (lf 2214830097) (lf 123158187737128) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 14966784012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 990866690986508296) (lf 16577880247) (lf 16577880247)) (node (lf 112161125957648) (lf 101166210482214) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 1105927) (lf 1135012670153392192) (lf 1044946176573243466) (lf 1105927)) (node (lf 102816619585683) (lf 1135030263480287284) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733389981) (lf 122610311200804) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018097) (lf 1044926379994693644) (lf 17249018097) (lf 17249018097))) (node (node (lf 44531361882121) (lf 963872584502820880) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980123835) (lf 15034056904) (lf 16980123835) (lf 16980123835)) (node (lf 15638257863) (lf 122609640865874) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 7231925398996240449556) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 927851484870721564) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 105012487356424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577312605488510992464) (lf 122609640243282) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260771) (lf 97863783039012) (lf 3260771) (lf 3260771))) (node (node (lf 1466531) (lf 16644669480) (lf 1466531) (lf 1466531)) (node (lf 133605092909203) (lf 120959097602060) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315186360) (lf 990866690986557448) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 927831143905607708) (lf 1098969576328790054) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 1140924423) (lf 138552156643452) (lf 909834882237677636) (lf 1140924423)) (node (lf 101716973740181) (lf 918839889582620730) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 120958627840012) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1135017066924834832) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 131956429357168) (lf 516143) (lf 516143)) (node (lf 132506789404873) (lf 1004423676336767044) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 7748515297854340235284) (lf 3522875) (lf 3522875))) (node (node (lf 10537361557) (lf 123159664885788) (lf 10537361557) (lf 10537361557)) (node (lf 12175328519692063694914) (lf 882780300131205128) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 134148204101727) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 107759387836452) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 138555109113896) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852417045) (lf 122605478952980) (lf 7852417045) (lf 7852417045)) (node (lf 9298289549712696230074) (lf 101164197445640) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 113260637044776) (lf 12348686378) (lf 113260637044776) (lf 113260637044776))))) (node (node (node (node (lf 1106053) (lf 112162266964020) (lf 891813893235064882) (lf 1106053)) (node (lf 11142112669538808283150) (lf 963875885453672500) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 1004423673115541524) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 990866692060708872) (lf 1007735) (lf 1007735))) (node (node (lf 13624270987) (lf 1135039058432458864) (lf 1044946171204337738) (lf 13624270987)) (node (lf 135802102669463) (lf 117661435953216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990891) (lf 122610311200810) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 81366679322644) (lf 3490073) (lf 3490073))) (node (node (lf 98966516703364) (lf 117658213482524) (lf 98966516703364) (lf 98966516703364)) (node (lf 1614019) (lf 138553499156604) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 1004418179181199434) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 9002956945263654748180) (lf 3162443) (lf 3162443))) (node (node (lf 1826977) (lf 864793387331960872) (lf 1826977) (lf 1826977)) (node (lf 13758972100) (lf 105013292728332) (lf 13758972100) (lf 13758972100)) (node (lf 1135043461982863588) (lf 7748299118475156291592) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 13691543619) (lf 801731996492840998) (lf 13691543619) (lf 13691543619)))) (node (node (node (lf 2483101701) (lf 1080966176089964602) (lf 1098976173398786098) (lf 2483101701)) (node (lf 32439284441139) (lf 1135019268364009524) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029609626) (lf 122608700391460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 2818867212) (lf 2023647) (lf 2023647))) (node (node (lf 11745239183) (lf 136349105848336) (lf 11745239183) (lf 11745239183)) (node (lf 136351858475188) (lf 1135024766727454784) (lf 136351858475188) (lf 136351858475188)) (node (lf 16443580645) (lf 1044932977064927282) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 8117315071340380995604) (lf 3211559) (lf 3211559))) (node (node (lf 1946378259) (lf 8855247889082935050268) (lf 1946378259) (lf 1946378259)) (node (lf 1468229558850871362) (lf 16644833494) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16040943823) (lf 127550328922192) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 12348375076) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 13691846696) (lf 4362346513) (lf 4362346513)) (node (lf 62127843434513) (lf 108864469516300) (lf 62127843434513) (lf 62127843434513)) (node (lf 9150697582724241866934) (lf 747672307753074696) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 123156242235408) (lf 101166210711590) (lf 123156242235408) (lf 123156242235408)))) (node (node (node (lf 4765048839) (lf 14362935491) (lf 127555697705040) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 918839889314185270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103322218653) (lf 7248535588) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248821441) (lf 107756703268876) (lf 17248821441) (lf 17248821441))) (node (node (lf 9731956873) (lf 963875883037753360) (lf 9731956873) (lf 9731956873)) (node (lf 16980074653) (lf 117661570236494) (lf 16980074653) (lf 16980074653)) (node (lf 16577781959) (lf 12819300460) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 801722104780570644) (lf 3277107) (lf 3277107))) (node (node (lf 14698373275) (lf 1135017067730141212) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147973) (lf 666607518017028104) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194345) (lf 1044956066809110620) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 111063023042596) (lf 3211625) (lf 3211625))) (node (node (lf 10773348927599102173218) (lf 1135020364117164072) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1089988771729391762) (lf 12818677772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615707) (lf 828760197098258440) (lf 8389615707) (lf 8389615707)) (node (lf 136350381867036) (lf 9003001991155533185062) (lf 136350381867036) (lf 136350381867036)))) (node (node (node (lf 9740061023700435124228) (lf 123159128334414) (lf 1098986069003206724) (lf 9740061023700435124228)) (node (lf 134702322573461) (lf 1080973874214862906) (lf 134702322573461) (lf 134702322573461)) (node (lf 140752589668572) (lf 1044926379995160614) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 107757508788236) (lf 3293449) (lf 3293449))) (node (node (lf 14161436819) (lf 123158993698832) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1135039060915486832) (lf 1564847) (lf 1564847)) (node (lf 136904835899593) (lf 122608700719172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 9002893894868871446548) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682645) (lf 1008926173768138780) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416455883) (lf 105012487913480) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315731) (lf 747672307484426248) (lf 16846315731) (lf 16846315731)) (node (lf 3252619) (lf 108858899480612) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 1008911881324724270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 958533) (lf 101165002645524) (lf 958533) (lf 958533)) (node (lf 68727329366109) (lf 7748515291257270468616) (lf 68727329366109) (lf 68727329366109)) (node (lf 15032934440) (lf 909834881834975274) (lf 15032934440) (lf 15032934440))))) (node (node (node (node (lf 1597573) (lf 981883680853614644) (lf 101167016017970) (lf 1597573)) (node (lf 16040452263) (lf 1116998272784269364) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 81371108990996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 81366276538380) (lf 974943) (lf 974943))) (node (node (lf 15944059559941) (lf 7084252365015470014480) (lf 1044956066809086032) (lf 15944059559941)) (node (lf 7010591510958326464662) (lf 136353133625408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 14966161450) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 891794094777729044) (lf 3490077) (lf 3490077))) (node (node (lf 450583) (lf 136349911154716) (lf 450583) (lf 450583)) (node (lf 1613893) (lf 1080981572138434638) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 1044946171204460618) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 9003056024455457079316) (lf 3342667) (lf 3342667))) (node (node (lf 1826971) (lf 123157785034792) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 6375637004) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980596) (lf 9002677715489687502856) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 734172510832263184) (lf 91264834158630) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 4630618117) (lf 112163273834560) (lf 1044942878038360132) (lf 4630618117)) (node (lf 63225878470707) (lf 123159665082420) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869853) (lf 122609103093796) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 5369004044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745222791) (lf 7084360451406527102992) (lf 11745222791) (lf 11745222791)) (node (lf 32439015923739) (lf 1080987068757049408) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 107764958822468) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 801722100888190996) (lf 3375401) (lf 3375401))) (node (node (lf 3959644179) (lf 900825489059872796) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 136354476015706) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 14966161488) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 5369053220) (lf 3490139) (lf 3490139))) (node (node (lf 15101075617) (lf 131954818023464) (lf 15101075617) (lf 15101075617)) (node (lf 184725470322704) (lf 111057050353676) (lf 184725470322704) (lf 184725470322704)) (node (lf 141303956283625) (lf 8117315064743311228936) (lf 141303956283625) (lf 141303956283625)) (node (lf 85766403588124) (lf 882796793678037030) (lf 85766403588124) (lf 85766403588124)))) (node (node (node (lf 13355786375) (lf 138551888207996) (lf 1098993770148298834) (lf 13355786375)) (node (lf 29140480991253) (lf 112163609296950) (lf 29140480991253) (lf 29140480991253)) (node (lf 1135030266232520860) (lf 134155384815652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 97861903990796) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1116998270368350224) (lf 1543675923) (lf 1543675923)) (node (lf 2072769) (lf 1135020369217814606) (lf 2072769) (lf 2072769)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 909828289731313684) (lf 3506485) (lf 3506485))) (node (node (lf 18143888187405) (lf 1080976071224852508) (lf 18143888187405) (lf 18143888187405)) (node (lf 127556839325892) (lf 122604673597448) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986913395) (lf 1098999263142862940) (lf 7986913395) (lf 7986913395)) (node (lf 3178861) (lf 127555697704996) (lf 3178861) (lf 3178861))) (node (node (lf 1368103) (lf 16644751400) (lf 1368103) (lf 1368103)) (node (lf 680005) (lf 134148203995148) (lf 680005) (lf 680005)) (node (lf 16980599019) (lf 9002812823478508863496) (lf 16980599019) (lf 16980599019)) (node (lf 100066497314856) (lf 101167015542826) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 900799099506311300) (lf 15034138819) (lf 8560280149878373056580) (lf 900799099506311300)) (node (lf 16443154581) (lf 123159665131578) (lf 16443154581) (lf 16443154581)) (node (lf 843877) (lf 1098983323579875366) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 108857020432396) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 963883579619262480) (lf 29139004465171) (lf 29139004465171)) (node (lf 1441222253865320480) (lf 123159128408142) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1080992019110461640) (lf 108858027147334) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567))) (node (node (lf 270363) (lf 9298239962830412316700) (lf 270363) (lf 270363)) (node (lf 120410282221707) (lf 1004418174752014344) (lf 120410282221707) (lf 120410282221707)) (node (lf 2007157) (lf 74772159496200) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 115454224498724) (lf 3391869) (lf 3391869))) (node (node (lf 57727112241161) (lf 1135017068938100782) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241689621) (lf 1004410478975811604) (lf 6241689621) (lf 6241689621)) (node (lf 14020102025498824900700) (lf 891787498379329544) (lf 14020102025498824900700) (lf 14020102025498824900700)) (node (lf 138546787147816) (lf 111056043720746) (lf 138546787147816) (lf 138546787147816)))))) (node (node (node (node (node (lf 90117) (lf 112161864310830) (lf 127550328799274) (lf 90117)) (node (lf 32438747488267) (lf 123159665033262) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116164759) (lf 105013293219860) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050869) (lf 945830694042075144) (lf 17249050869) (lf 17249050869))) (node (node (lf 1138699) (lf 123159933378650) (lf 945864778902536262) (lf 1138699)) (node (lf 11437512784544503578646) (lf 117661167517760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 107764957872170) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 7248412684) (lf 3440913) (lf 3440913))) (node (node (lf 3557007381) (lf 8855419019271705673744) (lf 3557007381) (lf 3557007381)) (node (lf 2105537) (lf 131955758301296) (lf 2105537) (lf 2105537)) (node (lf 7315742795) (lf 1044943972181205062) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 990873288056635412) (lf 3342661) (lf 3342661))) (node (node (lf 188431) (lf 109963242799144) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 1044909887320743944) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389566517) (lf 6124985639985762959368) (lf 8389566517) (lf 8389566517)) (node (lf 3383707) (lf 1098993765584617508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 864791194952532022) (lf 9002902918560800620594) (lf 1204363)) (node (lf 1974447) (lf 1080973873812209716) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 12818137124) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 882786895388639244) (lf 2105567) (lf 2105567))) (node (node (lf 1206980094371930116) (lf 864770297587630096) (lf 134148204101712) (lf 1206980094371930116)) (node (lf 106115288719541) (lf 8855365002464456196160) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047258149) (lf 122607895986226) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 81371108507668) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 7084360458003596869660) (lf 14429905047) (lf 14429905047)) (node (lf 125907840311429) (lf 1080987069696573518) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 882796790993436708) (lf 3539279) (lf 3539279))) (node (node (lf 8191210140627507527822) (lf 927847081589604392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 97862910623756) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 882780298319003656) (lf 16712130775) (lf 16712130775)) (node (lf 837759150552727568) (lf 9002812839971183280166) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13221568645) (lf 136352327270435) (lf 1044943977549987910) (lf 13221568645)) (node (lf 133602945179827) (lf 9298140896832749518900) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103322218715) (lf 115455096930340) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050873) (lf 101166210138124) (lf 17249050873) (lf 17249050873))) (node (node (lf 9346855575561) (lf 1008905282241593360) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845856923) (lf 1135043458425126976) (lf 16845856923) (lf 16845856923)) (node (lf 6912794663) (lf 122609103994954) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 81371108556820) (lf 3260715) (lf 3260715))) (node (node (lf 10537361547) (lf 8855301932278463594524) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 105013293342740) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722695761) (lf 1044950569250971730) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 891810587452260388) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 119860458373160) (lf 352291) (lf 352291)) (node (lf 12470512453668770955282) (lf 115461539381260) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 882780298319052808) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 819744752848519196) (lf 990883183661285414) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 13356032135) (lf 131955086876784) (lf 1099005864776204392) (lf 13356032135)) (node (lf 1387172460461703188) (lf 1008919578443104310) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778331) (lf 105015709843494) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 108863999754252) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 123158725263376) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 123159933681754) (lf 532543) (lf 532543)) (node (lf 1621357445551800360) (lf 945863680263340100) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3440955) (lf 101165002752020) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875817996) (lf 1008919576698273820) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127556839309448) (lf 1004400582565707784) (lf 127556839309448) (lf 127556839309448)) (node (lf 7718199347) (lf 1099005860212703327) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 945863679390810148) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 16644833320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241804309) (lf 860278798225293332) (lf 6241804309) (lf 6241804309)) (node (lf 16846250203) (lf 945857085945036808) (lf 16846250203) (lf 16846250203)) (node (lf 13690535971) (lf 107764488110122) (lf 13690535971) (lf 13690535971))))) (node (node (node (node (lf 155655) (lf 1135002774548742190) (lf 127550597431338) (lf 155655)) (node (lf 1433647) (lf 900825490670485556) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 945837291984273428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 1098953083654373384) (lf 1056891) (lf 1056891))) (node (node (lf 5033271307) (lf 131956429054064) (lf 1098987168514834502) (lf 5033271307)) (node (lf 135802102669491) (lf 136352865189952) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 6375997482) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1099005860212703244) (lf 3375385) (lf 3375385))) (node (node (lf 98966516703378) (lf 109961632088092) (lf 98966516703378) (lf 98966516703378)) (node (lf 581699) (lf 1135026966556016730) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1099000917913403462) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 8117513229723985657876) (lf 3260743) (lf 3260743))) (node (node (lf 1319063) (lf 109963377033256) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1098983321566609416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028069) (lf 7231790284410349322248) (lf 139104933028069) (lf 139104933028069)) (node (lf 89619861889040) (lf 127550597431332) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 1089541) (lf 1135007172595253302) (lf 1098976173398556722) (lf 1089541)) (node (lf 1974417) (lf 123158993993780) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029675210) (lf 14966784036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 81371108376588) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 981863889644093456) (lf 9003056064037875679324) (lf 5301985295)) (node (lf 105565532897460) (lf 123159665180736) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852564549) (lf 97862910869554) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 828753600833699860) (lf 3309861) (lf 3309861))) (node (node (lf 172041) (lf 963869286773194780) (lf 172041) (lf 172041)) (node (lf 1026930679425286276) (lf 136354073329754) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 120952655151184) (lf 16175194343) (lf 16175194343)) (node (lf 3260753) (lf 91266713174052) (lf 3260753) (lf 3260753))) (node (node (lf 4362346525) (lf 1080969471201902632) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 107764957872140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 1044909887320260616) (lf 16577781975) (lf 16577781975)) (node (lf 927831143100301328) (lf 945857087958302758) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 1543577607) (lf 13691846691) (lf 111063023321162) (lf 1543577607)) (node (lf 133603213631667) (lf 1117024661063729204) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 127556167467044) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018081) (lf 1098969576328445964) (lf 17249018081) (lf 17249018081))) (node (node (lf 10035172900632860393480) (lf 1008908580776525840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1532085) (lf 131955087179888) (lf 1532085) (lf 1532085)) (node (lf 15638257831) (lf 122610311954524) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 7305712375291212873748) (lf 3457327) (lf 3457327))) (node (node (lf 14698111123) (lf 981894680399265820) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 74773166129160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323242064) (lf 1098993765584724050) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3309923) (lf 1098976173398310948) (lf 3309923) (lf 3309923))) (node (node (lf 29139809902597) (lf 138552156323880) (lf 29139809902597) (lf 29139809902597)) (node (lf 133605361344659) (lf 122610311200780) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153058410180968632) (lf 1044909887320309768) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 981874339434151964) (lf 8560235097389424853030) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 22541129293831) (lf 117661569933390) (lf 990899676335702084) (lf 22541129293831)) (node (lf 134702591025331) (lf 1008911882130030650) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 122606687223846) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 127555697704972) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 927853683088670736) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 16644833480) (lf 1581247) (lf 1581247)) (node (lf 136904835915977) (lf 1044942872669577284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3350935) (lf 8117450179329202356244) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 1080981568782991388) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 1004410478170505224) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 134155384815724) (lf 16443662515) (lf 16443662515)) (node (lf 3506545) (lf 1098986069003108388) (lf 3506545) (lf 3506545))) (node (node (lf 819750800901554310) (lf 1008905284254859310) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 761925) (lf 1004400583371014164) (lf 761925) (lf 761925)) (node (lf 2072701) (lf 1098979473275912200) (lf 2072701) (lf 2072701)) (node (lf 14362632232) (lf 127555697705002) (lf 14362632232) (lf 14362632232))))) (node (node (node (node (lf 1138821) (lf 927840490224205876) (lf 101167015788594) (lf 1138821)) (node (lf 11142328850567594852366) (lf 8043645206227906461748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961290) (lf 1044916484390510612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 1044909887589253128) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 138555109433468) (lf 111057922818122) (lf 13624369291)) (node (lf 100617327796375) (lf 981896881838440512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 127556167467050) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 801722100888141844) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 981870486713860124) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 136355549642864) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 990902975072010314) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 8560280123490093989908) (lf 3195211) (lf 3195211))) (node (node (lf 1269911) (lf 112162668757032) (lf 1269911) (lf 1269911)) (node (lf 14765629642) (lf 81370235961356) (lf 14765629642) (lf 14765629642)) (node (lf 9298276040563618513076) (lf 8117233999950018412552) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 113260637044803) (lf 101166210170918) (lf 113260637044803) (lf 113260637044803)))) (node (node (node (lf 4630585349) (lf 136351925428282) (lf 107764488208452) (lf 4630585349)) (node (lf 32439150206995) (lf 8043708256622689763380) (lf 32439150206995) (lf 32439150206995)) (node (lf 9224371956382669815962) (lf 108858027065380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 97859890610188) (lf 2023615) (lf 2023615))) (node (node (lf 13892722831) (lf 1134986279256391696) (lf 13892722831) (lf 13892722831)) (node (lf 136352328261814) (lf 1008926176184057920) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638241477) (lf 97863783407666) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 8560036929110215540756) (lf 3227943) (lf 3227943))) (node (node (lf 1946378251) (lf 1116991674103791644) (lf 1946378251) (lf 1946378251)) (node (lf 1468216364241534982) (lf 138553499238524) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16040943791) (lf 7248412735) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 107756703268900) (lf 3359067) (lf 3359067))) (node (node (lf 10805813393) (lf 113263120072744) (lf 10805813393) (lf 10805813393)) (node (lf 184725470322766) (lf 108858027065356) (lf 184725470322766) (lf 184725470322766)) (node (lf 136905775554793) (lf 828753600028393480) (lf 136905775554793) (lf 136905775554793)) (node (lf 136350381768720) (lf 1098979475289178150) (lf 136350381768720) (lf 136350381768720)))) (node (node (node (lf 9597689991) (lf 119860190535770) (lf 12348915792) (lf 9597689991)) (node (lf 8929061900174174208146) (lf 7600923349557583544374) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103053652125) (lf 14966161444) (lf 139103053652125) (lf 139103053652125)) (node (lf 9482761497348356702400) (lf 111055640805388) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805715081) (lf 8043645186436697161744) (lf 10805715081) (lf 10805715081)) (node (lf 1581237) (lf 981897981886939214) (lf 1581237) (lf 1581237)) (node (lf 16577781927) (lf 14966784108) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 9002812830075578630164) (lf 3309875) (lf 3309875))) (node (node (lf 8043618171440365453450) (lf 927853683893977116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 110514274869385) (lf 1004384089891045384) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248952553) (lf 1044957723861254236) (lf 17248952553) (lf 17248952553)) (node (lf 3228009) (lf 12348686372) (lf 3228009) (lf 3228009))) (node (node (lf 10773348921001831055364) (lf 119861129461800) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1089990970752647314) (lf 7248535564) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 801715505831755784) (lf 8389615675) (lf 8389615675)) (node (lf 136352529350684) (lf 1044926380263669798) (lf 136352529350684) (lf 136352529350684)))) (node (node (node (lf 110510650499207) (lf 136353267605582) (lf 8117513256112264724548) (lf 110510650499207)) (node (lf 12416622741) (lf 927853685907243066) (lf 12416622741) (lf 12416622741)) (node (lf 123709958095008) (lf 105014501408806) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 945863679390810124) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1080976070419546128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 138555109736572) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 1098986074036666436) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 891794095449096212) (lf 3473729) (lf 3473729))) (node (node (lf 14832378013) (lf 1080987066341130268) (lf 14832378013) (lf 14832378013)) (node (lf 129206509478091) (lf 74773166686216) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315699) (lf 74769609359368) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 1098987168514752548) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 1116998272381616174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565269) (lf 122607895740436) (lf 565269) (lf 565269)) (node (lf 14020102025499227619420) (lf 8560172030501967134728) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 131952334995496) (lf 107757508788266) (lf 131952334995496) (lf 131952334995496))))) (node (node (node (node (lf 1138823) (lf 123157383241780) (lf 1098979476094484530) (lf 1138823)) (node (lf 16040452239) (lf 9298023803242437673012) (lf 16040452239) (lf 16040452239)) (node (lf 121510733439179) (lf 122605479493652) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 747678904554258444) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9887580933094851559428) (lf 900805697044971536) (lf 120953527566416) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 1135019269169315904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 134153237332010) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 81369229459476) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 1134992876326158364) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 136353804828750) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 111063493083210) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 1098959680724369428) (lf 3359055) (lf 3359055))) (node (node (lf 1237135) (lf 1080966172666970152) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 14965571596) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982748852) (lf 747672307484622856) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 89619861667856) (lf 1044926379994726438) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 2483200005) (lf 927847087293972544) (lf 107764488437828) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 1135024765922148404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 5369225252) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 127550328438796) (lf 2105473) (lf 2105473))) (node (node (lf 13892706439) (lf 900818891184701456) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 136354475802688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274567) (lf 107764488331332) (lf 7047274567) (lf 7047274567)) (node (lf 3424553) (lf 101165002211348) (lf 3424553) (lf 3424553))) (node (node (lf 6107127827) (lf 918839887569354780) (lf 6107127827) (lf 6107127827)) (node (lf 127007486189767) (lf 1135030266030424154) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 134153237332048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539291) (lf 127550328487972) (lf 3539291) (lf 3539291))) (node (node (lf 1008911880453062800) (lf 16644636712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728595) (lf 122609103093772) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 747672312182259720) (lf 141303956283577) (lf 141303956283577)) (node (lf 783715955829489692) (lf 9002893904764476096550) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 11208351879) (lf 113263389204558) (lf 1044956072177893468) (lf 11208351879)) (node (lf 64324987412517) (lf 123158725574710) (lf 64324987412517) (lf 64324987412517)) (node (lf 9298167940976811278492) (lf 105014500868134) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3219847) (lf 1044932977064558604) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 9298023783451228373008) (lf 3422724115) (lf 3422724115)) (node (lf 1482909) (lf 119861130362970) (lf 1482909) (lf 1482909)) (node (lf 62129454243881) (lf 1004413780731969604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359031) (lf 101165002522644) (lf 3359031) (lf 3359031))) (node (node (lf 51129237020685) (lf 136353133330460) (lf 51129237020685) (lf 51129237020685)) (node (lf 110514207752328) (lf 1004393985495842824) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 1099000919389798492) (lf 7852679251) (lf 7852679251)) (node (lf 3195245) (lf 12348915748) (lf 3195245) (lf 3195245))) (node (node (lf 30239724216359) (lf 123159932780584) (lf 30239724216359) (lf 30239724216359)) (node (lf 958547) (lf 134155384815628) (lf 958547) (lf 958547)) (node (lf 16980599003) (lf 882806691161735176) (lf 16980599003) (lf 16980599003)) (node (lf 102265520603176) (lf 909824986230177834) (lf 102265520603176) (lf 102265520603176)))) (node (node (node (lf 900799099506311300) (lf 131955757965424) (lf 9003002007648207601732) (lf 900799099506311300)) (node (lf 1098979476296319124) (lf 1080987068354396218) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 876645) (lf 1099000915765919782) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 945866977925742604) (lf 3293453) (lf 3293453))) (node (node (lf 3557007381) (lf 123159664787472) (lf 3557007381) (lf 3557007381)) (node (lf 1441222253865320480) (lf 136353267941454) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1117020816129425608) (lf 122608834707526) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178821) (lf 909808493958610964) (lf 3178821) (lf 3178821))) (node (node (lf 778273) (lf 112161863352360) (lf 778273) (lf 778273)) (node (lf 129206375243915) (lf 990896930509520904) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389566579) (lf 1044909887320064008) (lf 8389566579) (lf 8389566579)) (node (lf 3416479) (lf 120952453726244) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 123158993944622) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852498965) (lf 891794096455729172) (lf 7852498965) (lf 7852498965)) (node (lf 139105067245789) (lf 909801896888844296) (lf 139105067245789) (lf 139105067245789)) (node (lf 810743601377476654) (lf 1044946171204288554) (lf 810743601377476654) (lf 810743601377476654)))))) (node (node (node (node (node (lf 155653) (lf 117659422449710) (lf 7248412714) (lf 155653)) (node (lf 58827831894059) (lf 1008926174976098350) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553951430) (lf 81370236452884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050845) (lf 990866690986868744) (lf 17249050845) (lf 17249050845))) (node (node (lf 1006739467) (lf 1080983768276009050) (lf 990900775847329862) (lf 1006739467)) (node (lf 11437512784544503480342) (lf 981894682815184960) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925349) (lf 107758515421226) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 134148203872268) (lf 3457297) (lf 3457297))) (node (node (lf 99516339626117) (lf 136354475409424) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526433) (lf 16644751564) (lf 12953526433) (lf 12953526433)) (node (lf 7315742763) (lf 108858899685446) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 1044916484390387732) (lf 3162439) (lf 3162439))) (node (node (lf 778263) (lf 112162266054696) (lf 778263) (lf 778263)) (node (lf 8043708269824413548682) (lf 105012488142856) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936101522781798452) (lf 666607514460258312) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3408255) (lf 1044956066809085988) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335435) (lf 123157517459510) (lf 9002920932959310135346) (lf 1335435)) (node (lf 16174817455) (lf 1135017069340753972) (lf 16174817455) (lf 16174817455)) (node (lf 138003407855819) (lf 14965620772) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 891794094777597964) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 109960826781712) (lf 9003002015344788996178) (lf 3154255887)) (node (lf 136901614297269) (lf 1117005970171084864) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 1098959680723779604) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 900818891990007836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878649893058) (lf 136354475917390) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927727) (lf 115455096930384) (lf 7449927727) (lf 7449927727)) (node (lf 3178833) (lf 91264834125860) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 117660629598248) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 12819300364) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 891787497707962376) (lf 16712130743) (lf 16712130743)) (node (lf 864780748316999696) (lf 882806693175001126) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 13221666949) (lf 136352328081472) (lf 108864000065606) (lf 13221666949)) (node (lf 133603213615283) (lf 1080987067951743028) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709890977949) (lf 122609640030244) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 882796790993436684) (lf 17249050865) (lf 17249050865))) (node (node (lf 44531361898509) (lf 9297969740255699828752) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126004372998078618) (lf 113263389507662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040927463) (lf 12348809296) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 1098959680723828756) (lf 3309867) (lf 3309867))) (node (node (lf 12550643867) (lf 1116998271173656604) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 107764958093380) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084186193) (lf 1044957723190165586) (lf 70926084186193) (lf 70926084186193)) (node (lf 3514795) (lf 97861903990820) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 15034056744) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 115455096930316) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284664) (lf 909801896485928968) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 864780749122306076) (lf 1044926379995037734) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 7305658333200028598407) (lf 16644669603) (lf 134152767570028) (lf 7305658333200028598407)) (node (lf 1387172460461588500) (lf 123159665098806) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 778319) (lf 122607895887910) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 111063023042572) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1080973871396290576) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 1080983770759037018) (lf 516155) (lf 516155)) (node (lf 1621357445551783976) (lf 1004418178778546244) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3473723) (lf 1098979474081218580) (lf 3473723) (lf 3473723))) (node (node (lf 10478164980977407000588) (lf 9298086840443081441308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 105015709597704) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1099005867393450088) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 990899676335603748) (lf 3375473) (lf 3375473))) (node (node (lf 88859811120685952352403462) (lf 138553498501160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852417093) (lf 1004393986301149204) (lf 7852417093) (lf 7852417093)) (node (lf 16846250171) (lf 990893082218823688) (lf 16846250171) (lf 16846250171)) (node (lf 13691543592) (lf 108863999754282) (lf 13691543592) (lf 13691543592))))) (node (node (node (node (lf 155659) (lf 819754099167117364) (lf 1099005860212703274) (lf 155659)) (node (lf 25841409253391) (lf 918839889179967540) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1004418175557320724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 9002956938666584981512) (lf 1056879) (lf 1056879))) (node (node (lf 2885902347) (lf 16644833475) (lf 9002956972751445442630) (lf 2885902347)) (node (lf 101717107859607) (lf 1135017070146060352) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 14965932074) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 134148204101644) (lf 3408153) (lf 3408153))) (node (node (lf 98966046916740) (lf 112160655343644) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 131956429389936) (lf 614467) (lf 614467)) (node (lf 137454927306954) (lf 111063492853834) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293511) (lf 8560235087493820203028) (lf 3293511) (lf 3293511))) (node (node (lf 1319055) (lf 123157516566568) (lf 1319055) (lf 1319055)) (node (lf 121509793849541) (lf 1098953083654496264) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028021) (lf 7453151213295266594824) (lf 139104933028021) (lf 139104933028021)) (node (lf 100066497421366) (lf 1099005860212703268) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 872488965) (lf 864793393975787578) (lf 8560280139982768406578) (lf 872488965)) (node (lf 131954281660560) (lf 1080976072835465268) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191345281055680184474) (lf 107764957872164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1098959680723648524) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 123154966315024) (lf 1099005860212736104) (lf 9731956875)) (node (lf 1116998273120780468) (lf 1080981571198910528) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852564517) (lf 1004418177570586674) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 7231871355800711905300) (lf 3326245) (lf 3326245))) (node (node (lf 1261025489326342152) (lf 8043591149838238384156) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1026932878448541828) (lf 1135026967227105370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194319) (lf 122610311200848) (lf 16175194319) (lf 16175194319)) (node (lf 3293521) (lf 1098969576328445988) (lf 3293521) (lf 3293521))) (node (node (lf 270353) (lf 136352327270440) (lf 270353) (lf 270353)) (node (lf 1071978770998050958) (lf 107758515421196) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 74774038741000) (lf 16577781943) (lf 16577781943)) (node (lf 117658684096528) (lf 990893084232089638) (lf 117658684096528) (lf 117658684096528)))) (node (node (node (lf 2617319431) (lf 13691846819) (lf 115461069619280) (lf 2617319431)) (node (lf 6863008549520194945170) (lf 9298239976024551850036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103322218701) (lf 127550328922148) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249018049) (lf 97859890659340) (lf 17249018049) (lf 17249018049))) (node (node (lf 10035389081661512728588) (lf 900825488254566416) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1532061) (lf 16644669640) (lf 1532061) (lf 1532061)) (node (lf 16040911047) (lf 127556168122472) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 801722102901522452) (lf 3506479) (lf 3506479))) (node (node (lf 12550627467) (lf 123158725361692) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 122604673400840) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323209296) (lf 1099000918718709842) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342691) (lf 107764488110116) (lf 3342691) (lf 3342691))) (node (node (lf 55528894308389) (lf 981897974504865832) (lf 55528894308389) (lf 55528894308389)) (node (lf 1089990970954113218) (lf 127556167467020) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 74774038790152) (lf 2056315) (lf 2056315)) (node (lf 123156242333724) (lf 8560280133385698639910) (lf 123156242333724) (lf 123156242333724)))) (node (node (node (lf 2751537159) (lf 981897979403911246) (lf 1044942872669454404) (lf 2751537159)) (node (lf 12148170901) (lf 1116998273186922554) (lf 12148170901) (lf 12148170901)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 12348915724) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 117661435559952) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 138553499123836) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 107764958199876) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425))) (node (node (lf 14832345243) (lf 136353804419100) (lf 14832345243) (lf 14832345243)) (node (lf 12175328513094792527882) (lf 1004411577682149384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880275) (lf 666607512983797768) (lf 16577880275) (lf 16577880275)) (node (lf 3539313) (lf 108857020432420) (lf 3539313) (lf 3539313))) (node (node (lf 1035927981531652258) (lf 900819992709611566) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 958557) (lf 101165002383380) (lf 958557) (lf 958557)) (node (lf 68727732084845) (lf 7453367386077380771848) (lf 68727732084845) (lf 68727732084845)) (node (lf 119857706909736) (lf 12348915754) (lf 119857706909736) (lf 119857706909736))))) (node (node (node (node (lf 1204357) (lf 117659825102900) (lf 990893085037396018) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1008911881727377460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104575551798932480008470554) (lf 1044957719029415956) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 9003056017858387312648) (lf 1007711) (lf 1007711))) (node (node (lf 111061010333835) (lf 702640709391581200) (lf 1098989367538090058) (lf 111061010333835)) (node (lf 135801968418983) (lf 123158994092096) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 127550328922154) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 101165002162196) (lf 3391773) (lf 3391773))) (node (node (lf 188435) (lf 123155771621404) (lf 188435) (lf 188435)) (node (lf 1663171) (lf 1135039061183922288) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868458) (lf 1004423676739420234) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 9003001981259928535060) (lf 3244363) (lf 3244363))) (node (node (lf 1269903) (lf 927843783054671912) (lf 1269903) (lf 1269903)) (node (lf 120960038027460) (lf 122605478772748) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863540) (lf 8559955857719852957704) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 15033720899) (lf 882796790993469478) (lf 15033720899) (lf 15033720899)))) (node (node (node (lf 1409392645) (lf 109964049014848) (lf 945863686236028996) (lf 1409392645)) (node (lf 63225878454323) (lf 1008919578308886580) (lf 63225878454323) (lf 63225878454323)) (node (lf 1810525) (lf 122608834625572) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 12348325900) (lf 1958111) (lf 1958111))) (node (node (lf 11745222795) (lf 900815592649768976) (lf 11745222795) (lf 11745222795)) (node (lf 136352328261812) (lf 8855419045659984740416) (lf 136352328261812) (lf 136352328261812)) (node (lf 16443547845) (lf 122607492759602) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 747678909252026388) (lf 3309863) (lf 3309863))) (node (node (lf 3959660571) (lf 9297969746852769595420) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 138555109851260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 12818677840) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 108856349114404) (lf 3391835) (lf 3391835))) (node (node (lf 15100813469) (lf 119860189937704) (lf 15100813469) (lf 15100813469)) (node (lf 184723389923344) (lf 122608834625548) (lf 184723389923344) (lf 184723389923344)) (node (lf 136905775554745) (lf 7231871349203642138632) (lf 136905775554745) (lf 136905775554745)) (node (lf 1134996725959720976) (lf 882796791798988838) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 10134560903) (lf 15034024099) (lf 134152767570000) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 1008911881861595190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232520908) (lf 134153237332004) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162371) (lf 134148203560972) (lf 3162371) (lf 3162371))) (node (node (lf 87970662170760) (lf 1008911879311458320) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953493661) (lf 123159128375374) (lf 12953493661) (lf 12953493661)) (node (lf 15503777959) (lf 134153237889140) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 882806691967041556) (lf 3326259) (lf 3326259))) (node (node (lf 1286173) (lf 117661435658268) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 105012487553032) (lf 128106595147913) (lf 128106595147913)) (node (lf 140753663541480) (lf 120953527591004) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309929) (lf 115461069619236) (lf 3309929) (lf 3309929))) (node (node (lf 88255274414891845003001860) (lf 15034138664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929206034056095482002) (lf 14966161420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 7748434226463977652232) (lf 8255135803) (lf 8255135803)) (node (lf 95668450738216) (lf 9003056034351061729318) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 110510650499205) (lf 1135020366734786638) (lf 945863681135755332) (lf 110510650499205)) (node (lf 16443187381) (lf 117661435904058) (lf 16443187381) (lf 16443187381)) (node (lf 1153045214564941984) (lf 91266713640998) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178765) (lf 1044942872669356044) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 136353133232144) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 117661570269262) (lf 175926223028256) (lf 175926223028256)) (node (lf 9150666052579048063176) (lf 1098986069003329604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 7748524305053594992660) (lf 3506497) (lf 3506497))) (node (node (lf 14832345237) (lf 1135030261869674524) (lf 14832345237) (lf 14832345237)) (node (lf 113813212455051) (lf 122604673957896) (lf 113813212455051) (lf 113813212455051)) (node (lf 16309182643) (lf 101164196659208) (lf 16309182643) (lf 16309182643)) (node (lf 3187075) (lf 111056043720740) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 112163609231406) (lf 22542605918217) (lf 22542605918217)) (node (lf 958485) (lf 882810540257738772) (lf 958485) (lf 958485)) (node (lf 14020102025499227553884) (lf 882780301003620360) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 16644333608) (lf 1044942872669356074) (lf 16644333608) (lf 16644333608))))) (node (node (node (node (lf 1204359) (lf 1080962877555081268) (lf 882803388868755506) (lf 1204359)) (node (lf 1071961176664227982) (lf 112163609280564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139091) (lf 1098959680724262932) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 81366679191564) (lf 2105595) (lf 2105595))) (node (node (lf 1206973497100812292) (lf 918820095554453520) (lf 1098999263142838352) (lf 1206973497100812292)) (node (lf 9076653869361651925142) (lf 963883582840488000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 134148203995178) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 945837291111481364) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 6641611578635998052380) (lf 14429642899) (lf 14429642899)) (node (lf 125907840344261) (lf 1008926177123582030) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211051) (lf 111057922941002) (lf 7584211051) (lf 7584211051)) (node (lf 3408207) (lf 91262283989028) (lf 3408207) (lf 3408207))) (node (node (lf 1564823) (lf 136351924568104) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 105014500835340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 74769609555976) (lf 2023543) (lf 2023543)) (node (lf 783715955024183312) (lf 828760199111524390) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 4630683653) (lf 981890282822516800) (lf 1098986073566904388) (lf 4630683653)) (node (lf 92487031319406406267060242) (lf 1008926175378751540) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8389369885) (lf 12818448420) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 7248052236) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892968591) (lf 918833289694183440) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 1135030264285593664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274535) (lf 122608701341764) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 909808493555695636) (lf 3162411) (lf 3162411))) (node (node (lf 6107127819) (lf 7600923335263932383260) (lf 6107127819) (lf 6107127819)) (node (lf 113812943986823) (lf 9298239996915272777818) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 134148203995216) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 134148203560996) (lf 3178845) (lf 3178845))) (node (node (lf 1335331) (lf 138551887888424) (lf 1335331) (lf 1335331)) (node (lf 7718264915) (lf 12818448396) (lf 7718264915) (lf 7718264915)) (node (lf 136905641238713) (lf 9002758780282980319240) (lf 136905641238713) (lf 136905641238713)) (node (lf 810733698323603484) (lf 891803991053746214) (lf 810733698323603484) (lf 810733698323603484)))) (node (node (node (lf 13355835527) (lf 113263388508227) (lf 120958627971164) (lf 13355835527)) (node (lf 64324987412501) (lf 1080973873946427446) (lf 64324987412501) (lf 64324987412501)) (node (lf 1135028616763637916) (lf 122606686912550) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 97863783038988) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 112163608985616) (lf 5570207763) (lf 5570207763)) (node (lf 2072757) (lf 15034138824) (lf 2072757) (lf 2072757)) (node (lf 1621357445551800420) (lf 107758515519556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424567) (lf 945857086750343188) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 1135019266753396764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044945627757707400) (lf 105012487602184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7852679219) (lf 127556167499880) (lf 7852679219) (lf 7852679219)) (node (lf 3244397) (lf 134152767569956) (lf 3244397) (lf 3244397))) (node (node (lf 56628003282983) (lf 1080983764853276712) (lf 56628003282983) (lf 56628003282983)) (node (lf 679957) (lf 105013292859412) (lf 679957) (lf 679957)) (node (lf 16980598971) (lf 891813890416492552) (lf 16980598971) (lf 16980598971)) (node (lf 105564055535656) (lf 97861903990826) (lf 105564055535656) (lf 105564055535656)))) (node (node (node (lf 109960357789828) (lf 16644751523) (lf 1044942872938086468) (lf 109960357789828)) (node (lf 1499191) (lf 1117024661466382394) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 105015306240042) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 115454224498700) (lf 3326221) (lf 3326221))) (node (node (lf 237589) (lf 136353804320784) (lf 237589) (lf 237589)) (node (lf 1581241) (lf 1135020369486250062) (lf 1581241) (lf 1581241)) (node (lf 1117024664621465800) (lf 1004418178912763974) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195205) (lf 909808495837659156) (lf 3195205) (lf 3195205))) (node (node (lf 221207) (lf 927837185984806952) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 990866691188293640) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329415221) (lf 74774038544392) (lf 68727329415221) (lf 68727329415221)) (node (lf 3506557) (lf 127550328799268) (lf 3506557) (lf 3506557))) (node (node (lf 1333122667058085924) (lf 1080976072432812078) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 7852302357) (lf 1004411578487455764) (lf 7852302357) (lf 7852302357)) (node (lf 16980599029) (lf 7748542312855034740744) (lf 16980599029) (lf 16980599029)) (node (lf 819750800632234030) (lf 111057922768938) (lf 819750800632234030) (lf 819750800632234030)))))) (node (node (node (node (node (lf 548869) (lf 981880387217866798) (lf 134148203872298) (lf 548869)) (node (lf 10994736874783047434250) (lf 1008906384169156660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999917328870719638) (lf 122605479264276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549853) (lf 1044909887320621064) (lf 16980549853) (lf 16980549853))) (node (node (lf 1812045835) (lf 1135026963804553306) (lf 1044943972181082182) (lf 1812045835)) (node (lf 101717107957927) (lf 123158725656640) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 122608834625578) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1098993765584617484) (lf 3490065) (lf 3490065))) (node (node (lf 810733704834072708) (lf 1135030261064368144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559289) (lf 138552828067964) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 122608834936902) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 81371108868116) (lf 3211591) (lf 3211591))) (node (node (lf 86441664369572614215221262) (lf 123157382332456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634004080183119200394) (lf 74774039224328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104933028083) (lf 6567707497755597504520) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506559) (lf 120953527566372) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335443) (lf 1080963977066709046) (lf 1044932977064804402) (lf 1335443)) (node (lf 1581201) (lf 927853685504589876) (lf 1581201) (lf 1581201)) (node (lf 120410684874907) (lf 122607492284452) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 81369229328396) (lf 2056439) (lf 2056439))) (node (node (lf 5301739535) (lf 112159850037264) (lf 9003056058540317540434) (lf 5301739535)) (node (lf 136902151184567) (lf 9298086860234290741312) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 747678904822841364) (lf 3227941) (lf 3227941))) (node (node (lf 1543675913) (lf 918833290499489820) (lf 1543675913) (lf 1543675913)) (node (lf 918844288368394372) (lf 1135030265225117774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449731119) (lf 122609640030288) (lf 7449731119) (lf 7449731119)) (node (lf 3211601) (lf 945847186716147748) (lf 3211601) (lf 3211601))) (node (node (lf 270365) (lf 981890277923356712) (lf 270365) (lf 270365)) (node (lf 131405532684431) (lf 12348809228) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 74772159692808) (lf 16577880279) (lf 16577880279)) (node (lf 109962102702096) (lf 891813892429758502) (lf 109962102702096) (lf 109962102702096)))) (node (node (node (lf 107762072748165) (lf 136352327295040) (lf 1098987173078532166) (lf 107762072748165)) (node (lf 133602810945683) (lf 136354475704372) (lf 133602810945683) (lf 133602810945683)) (node (lf 139103053766861) (lf 120952655151140) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050849) (lf 91264834125836) (lf 17249050849) (lf 17249050849))) (node (node (lf 18143082815497) (lf 900819990696345616) (lf 18143082815497) (lf 18143082815497)) (node (lf 1581243) (lf 119860459274330) (lf 1581243) (lf 1581243)) (node (lf 16577798375) (lf 14966784080) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 828760197903564820) (lf 3326251) (lf 3326251))) (node (node (lf 14698127515) (lf 112163609083932) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 122610311200831) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 115455969452114) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162467) (lf 1044932977064558628) (lf 3162467) (lf 3162467))) (node (node (lf 1368227) (lf 131955086458920) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 122609640030220) (lf 120410953375891) (lf 120410953375891)) (node (lf 1121531563521933496) (lf 74772159741960) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 112161126055964) (lf 91266713518118) (lf 112161126055964) (lf 112161126055964)))) (node (node (node (lf 1122313) (lf 16644669635) (lf 891820483728162884) (lf 1122313)) (node (lf 12416622771) (lf 1008926175512969270) (lf 12416622771) (lf 12416622771)) (node (lf 1843423) (lf 1004410480183771174) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 12348686348) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 136352864796688) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 136354073215066) (lf 516151) (lf 516151)) (node (lf 136905372803303) (lf 990899676537126980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875768844) (lf 981902376980660252) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829174300683) (lf 122607895642120) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846332147) (lf 134153237332076) (lf 16846332147) (lf 16846332147)) (node (lf 3457393) (lf 1044942872669356068) (lf 3457393) (lf 3457393))) (node (node (lf 100617059360903) (lf 1135039055815114792) (lf 100617059360903) (lf 100617059360903)) (node (lf 5570600981) (lf 105013292908564) (lf 5570600981) (lf 5570600981)) (node (lf 16846119099) (lf 1044936277747367944) (lf 16846119099) (lf 16846119099)) (node (lf 13690757160) (lf 111063023042602) (lf 13690757160) (lf 13690757160))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790095440904244) (lf 882806693980307506) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 7600923348458071916596) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 990873288258060308) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 8560280116893024223240) (lf 1056863) (lf 1056863))) (node (node (lf 5033517067) (lf 138553498820732) (lf 990902974870585418) (lf 5033517067)) (node (lf 135802102669479) (lf 927853686309896256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892515) (lf 120959097602090) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 747678904554389524) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 927827290380107804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 680003) (lf 16644833484) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 111057050402890) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 945837292856688660) (lf 3342663) (lf 3342663))) (node (node (lf 1564833) (lf 1080963973643681832) (lf 1564833) (lf 1564833)) (node (lf 120960038027460) (lf 1099000913752653832) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905641205941) (lf 666607517010395144) (lf 136905641205941) (lf 136905641205941)) (node (lf 105564055560256) (lf 134148204101668) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 1409359877) (lf 112162669617210) (lf 9003056040948131495986) (lf 1409359877)) (node (lf 1466419) (lf 136353133527092) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 107758515421220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 91262015537164) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 1080943082922639376) (lf 9731956871) (lf 9731956871)) (node (lf 1116998273120780468) (lf 136353804714048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778560549) (lf 1004423675128807474) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 747678907372978196) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1008905283046899740) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 131956429471856) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 127556167467088) (lf 16175194287) (lf 16175194287)) (node (lf 3342673) (lf 97859890659364) (lf 3342673) (lf 3342673))) (node (node (lf 532513) (lf 1135012667535654952) (lf 532513) (lf 532513)) (node (lf 1071978770998018190) (lf 122608700391436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 1098953083654012936) (lf 16577650871) (lf 16577650871)) (node (lf 981874338628845584) (lf 1044936279760633894) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 4764803079) (lf 113263120769102) (lf 120958627840080) (lf 4764803079)) (node (lf 8929061901273753084066) (lf 1135043457619820596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709890863261) (lf 12818677796) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248952545) (lf 12348375052) (lf 17248952545) (lf 17248952545))) (node (node (lf 10035389081661512728584) (lf 918839886764048400) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2072763) (lf 138552156946556) (lf 2072763) (lf 2072763)) (node (lf 16040911015) (lf 127555697705055) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 8560090972305744085012) (lf 3162419) (lf 3162419))) (node (node (lf 14698111115) (lf 1080973872201596956) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 860268901815189512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132188991568) (lf 1044956072647655516) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3178857) (lf 108863999754276) (lf 3178857) (lf 3178857))) (node (node (lf 10773132748219717271556) (lf 123159127375912) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 981902380672499858) (lf 127550328922124) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615723) (lf 1098953083654062088) (lf 8389615723) (lf 8389615723)) (node (lf 1080953531236483100) (lf 990883184735125542) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 2751602697) (lf 123159128072270) (lf 107759387934788) (lf 2751602697)) (node (lf 16443154611) (lf 123158725607482) (lf 16443154611) (lf 16443154611)) (node (lf 141302345474209) (lf 1004423674323501094) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 134152767569932) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 981896878617214992) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 136355549610096) (lf 1564855) (lf 1564855)) (node (lf 132506789388489) (lf 107759388057668) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 882786898073387028) (lf 3408193) (lf 3408193))) (node (node (lf 10805813397) (lf 1135024764311535644) (lf 10805813397) (lf 10805813397)) (node (lf 12175328519691862294538) (lf 909832137216704520) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 74769206706184) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 990900775847247908) (lf 3277173) (lf 3277173))) (node (node (lf 1035923583015338118) (lf 918836590242381870) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 761877) (lf 105015709696020) (lf 761877) (lf 761877)) (node (lf 70926889558125) (lf 882780299124572168) (lf 70926889558125) (lf 70926889558125)) (node (lf 15033720872) (lf 134152767569962) (lf 15033720872) (lf 15033720872))))) (node (node (node (node (lf 1335429) (lf 981883685752750132) (lf 1044936280565940274) (lf 1335429)) (node (lf 11745419407) (lf 8855301945472603127860) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961242) (lf 105013293449236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1098953083654602760) (lf 974959) (lf 974959))) (node (node (lf 15944059559947) (lf 6641530507245635469328) (lf 1044950569250865232) (lf 15944059559947)) (node (lf 135801968320663) (lf 1080976073640771648) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 12818677802) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 882786895388770324) (lf 3473693) (lf 3473693))) (node (node (lf 188423) (lf 1080949679992406044) (lf 188423) (lf 188423)) (node (lf 1728707) (lf 123159665295438) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 1044946177043005514) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293515) (lf 1044916484659019796) (lf 3293515) (lf 3293515))) (node (node (lf 1564827) (lf 117660226895912) (lf 1564827) (lf 1564827)) (node (lf 14765629636) (lf 12818087948) (lf 14765629636) (lf 14765629636)) (node (lf 1117027414004498612) (lf 666607518889443336) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 16644333635) (lf 909818389160345638) (lf 16644333635) (lf 16644333635)))) (node (node (node (lf 2483134469) (lf 112163072270400) (lf 990899682509815876) (lf 2483134469)) (node (lf 32439284424723) (lf 981902378591273012) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369947) (lf 111057050353700) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 107756703219724) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 1008901983706660880) (lf 13892706443) (lf 13892706443)) (node (lf 1531963) (lf 1117012567240949824) (lf 1531963) (lf 1531963)) (node (lf 134155989721284) (lf 1099000916571226162) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326247) (lf 9002758786880050085908) (lf 3326247) (lf 3326247))) (node (node (lf 6107144219) (lf 918834390011133980) (lf 6107144219) (lf 6107144219)) (node (lf 1468229558381068294) (lf 1080987070501879898) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911023) (lf 7248535632) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 111055640805412) (lf 3473755) (lf 3473755))) (node (node (lf 15100813457) (lf 15034023976) (lf 15100813457) (lf 15100813457)) (node (lf 1513271052884099088) (lf 111063492804620) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136905775456441) (lf 747672310303211528) (lf 136905775456441) (lf 136905775456441)) (node (lf 89620666974236) (lf 8560172046994641551398) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 11208302727) (lf 131954818441328) (lf 990907379091210322) (lf 11208302727)) (node (lf 1482805) (lf 8855301946572114755638) (lf 1482805) (lf 1482805)) (node (lf 1008927827197264028) (lf 134148203995172) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3187075) (lf 101167015542796) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 8855301925681393827856) (lf 1204243) (lf 1204243)) (node (lf 1581213) (lf 136353267908686) (lf 1581213) (lf 1581213)) (node (lf 9076870068535266164902) (lf 1004411581708681284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 891813891221798932) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 123158993797148) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595131529) (lf 74773166325768) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990771) (lf 122610311331932) (lf 1990771) (lf 1990771)) (node (lf 3342697) (lf 120958627840036) (lf 3342697) (lf 3342697))) (node (node (lf 10773348927598900822020) (lf 131955757547560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 761939) (lf 134153237331980) (lf 761939) (lf 761939)) (node (lf 16980599027) (lf 801715507710803976) (lf 16980599027) (lf 16980599027)) (node (lf 98966985670696) (lf 1098969576329019430) (lf 98966985670696) (lf 98966985670696)))) (node (node (node (lf 79174032212100) (lf 15034138787) (lf 9002956971651933814852) (lf 79174032212100)) (node (lf 134702591025301) (lf 1008919578711539770) (lf 134702591025301) (lf 134702591025301)) (node (lf 140752589668512) (lf 122606687453222) (lf 140752589668512) (lf 140752589668512)) (node (lf 3195149) (lf 1098986069003108364) (lf 3195149) (lf 3195149))) (node (node (lf 3556941843) (lf 1135019265948090384) (lf 3556941843) (lf 3556941843)) (node (lf 175930450911294) (lf 981897982155374670) (lf 175930450911294) (lf 175930450911294)) (node (lf 1117024664621465828) (lf 1099000917779185732) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 891794097328144404) (lf 3522881) (lf 3522881))) (node (node (lf 990879889489084564) (lf 1117024659453116444) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314784459) (lf 945830694914506760) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224480056519836713138) (lf 882780298318807048) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3219847) (lf 1098989367538040868) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 123158725509166) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852499013) (lf 882786897200971796) (lf 7852499013) (lf 7852499013)) (node (lf 14020088513050675347548) (lf 9002893888271801679880) (lf 14020088513050675347548) (lf 14020088513050675347548)) (node (lf 138549404860456) (lf 909835981346619434) (lf 138549404860456) (lf 138549404860456))))) (node (node (node (node (lf 1335431) (lf 1135006073083625524) (lf 9002893911361545863218) (lf 1335431)) (node (lf 1581231) (lf 981894682009878580) (lf 1581231) (lf 1581231)) (node (lf 121510733439131) (lf 1099000914557960212) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 801722100888010764) (lf 2105591) (lf 2105591))) (node (node (lf 1206980094371930122) (lf 963856091828158480) (lf 127550597431376) (lf 1206980094371930122)) (node (lf 9076653869361651826838) (lf 8043708263219759530048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 134155384815658) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 990873288056274964) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 900815593455075356) (lf 12282159239) (lf 12282159239)) (node (lf 112713432342661) (lf 1117012568180473934) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211047) (lf 122609103372362) (lf 7584211047) (lf 7584211047)) (node (lf 3440975) (lf 801731996492808228) (lf 3440975) (lf 3440975))) (node (node (lf 1564815) (lf 109964048203816) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 122606686879756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 801715503818375176) (lf 16712130803) (lf 16712130803)) (node (lf 810737552788455440) (lf 8117369124431514189862) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 4630814725) (lf 123158188548160) (lf 909835988728627270) (lf 4630814725)) (node (lf 102816619602099) (lf 8855419039062914973748) (lf 102816619602099) (lf 102816619602099)) (node (lf 1567320846287716380) (lf 6375997476) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067521) (lf 134148203511820) (lf 8658067521) (lf 8658067521))) (node (node (lf 7600842263877932630150) (lf 7600869285471334072336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824091) (lf 1117024661869035584) (lf 12550824091) (lf 12550824091)) (node (lf 7986798663) (lf 122608835559494) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 81369229508628) (lf 3195179) (lf 3195179))) (node (node (lf 6107389979) (lf 963875883843059740) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 136355549806704) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946281) (lf 134155384815696) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277149) (lf 101167015542820) (lf 3277149) (lf 3277149))) (node (node (lf 303139) (lf 113263388508200) (lf 303139) (lf 303139)) (node (lf 6107586579) (lf 6375997452) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 801715503818424328) (lf 141303956185273) (lf 141303956185273)) (node (lf 810737553593761820) (lf 7748542329347709157414) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 11208417415) (lf 119860458971226) (lf 1098999267706437724) (lf 11208417415)) (node (lf 64324987297813) (lf 1135017069474971702) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135030266232406172) (lf 860285396503117862) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3260675) (lf 1098976173398310924) (lf 3260675) (lf 3260675))) (node (node (lf 5570453523) (lf 117661167124496) (lf 5570453523) (lf 5570453523)) (node (lf 2072733) (lf 131955758268528) (lf 2072733) (lf 2072733)) (node (lf 13282160193960349040680) (lf 122608700489796) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 990893083024130068) (lf 3359035) (lf 3359035))) (node (node (lf 85837127537679366701088780) (lf 963883580424568860) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1044945627757707400) (lf 122604673646600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896979) (lf 127550597431391) (lf 7986896979) (lf 7986896979)) (node (lf 3309933) (lf 891820483057057828) (lf 3309933) (lf 3309933))) (node (node (lf 30239724199943) (lf 1135026961187029032) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241804357) (lf 81370236092436) (lf 6241804357) (lf 6241804357)) (node (lf 16846315739) (lf 909828288926007304) (lf 16846315739) (lf 16846315739)) (node (lf 105557613084712) (lf 1044932977064558634) (lf 105557613084712) (lf 105557613084712)))) (node (node (node (lf 109960827576454) (lf 16644751555) (lf 9003056050843736145988) (lf 109960827576454)) (node (lf 65424633258023) (lf 112163609378880) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 12819300394) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 120952453726220) (lf 3375377) (lf 3375377))) (node (node (lf 172037) (lf 1135024763506229264) (lf 172037) (lf 172037)) (node (lf 17248559289) (lf 119861130395738) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621449416) (lf 990900776048754758) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227973) (lf 9002920916466635718676) (lf 3227973) (lf 3227973))) (node (node (lf 221199) (lf 123156979630120) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 1004423672310235144) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389566565) (lf 1098953083653816328) (lf 8389566565) (lf 8389566565)) (node (lf 3539325) (lf 7248412708) (lf 3539325) (lf 3539325))) (node (node (lf 1333122667058085896) (lf 1135019267961356334) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 135804116164807) (lf 909808494965243924) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599005) (lf 8560199052099731406856) (lf 16980599005) (lf 16980599005)) (node (lf 837765199141748782) (lf 1098989367538040874) (lf 837765199141748782) (lf 837765199141748782)))))))
set_option maxRecDepth 524288 in
private def p35674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5c010514d89aa45328c0c507230145562ba9154a3d712a40eb512b85ca44aa88fc30b223d42fe22590be843b0bc410e432986220ca2215c46908550c96188832487170c541c54385862a0e121c1c31507050eae23683aa875311b41d443af88da0eba14dc2ef05350a7e177829e85430bbc15043cd862e0f32162c2ed058907c60e381f083db071c0f641f3838e07ca126c1c9049909460e4825087ab0c5c1ea43cf862e0f3a0f5c1c703d50d36189834c881b11ac206440b88d6102a204c46b08110a661778298853b0bbc14e425583920952127c1c9049d094e0e48252869f0c4c1a7434b86260d2a1a3c313068d0d261898348870f0c541c34389862a0e221e9c31707a510162358404880f11ac203443388d210ca217c469085d10b6234842c886311a4218447388ce11ca238c46708e111d62338474a3a70c4c8e9519f862e467a87bc46b21ed448e0e49122a1ff0bbc87f4519838e14628f4c0452199479e02091a5020d47960ba80808d1f1dcc34751e39e9a0ff47ae51e18a863d4a0f7c4d503dd477e8e68eb707e63eea8eec4b109ee476e24685928d771dcc35d46dd8ee61b728ecd1490d71475e26984cb0b85475602b806306bd474e03184d5069d02d605c80b5005147468e08554a39f0f6c1fa83f11dd10f4618b83d0a39b0fd41f88eaca39706ac8e4c13502c1471e1f49072a38b053c05681a28d371be434d432b80860caa8e1c4cb09f547062958529093146fe26584f6a37b015c8ddc04100ed46e636786faa36f3bc41ee9076a36b3c5483d83e721490f462ba83d0a36711ac2d5833f081546c660f8d4d07ce33da1e8c0f107a146be03788e6a35b015c03b51ab8a0a022424082070e9a1b1e37586c6865b0e34196402181ce0f4a00cc019004201da8d4d19d2341469e0208109234b007403b51a398920f5c62251a180ae07c28cfc46908d60f328cec4d3099e18e211dc1c50475466e18b80e707a1449e3229126a3330c5c1e851978eaa19c63a18670a1cf0a7c08f807c8d93071c26581ec8cd3153487386c88ac3029410a44c18982158413f848103c619a43a65195a312463a8c9c4a109c1464629b85330931463e0e18089041111de3278476a31b04ac710518b8a0a070c044916d041246268708674a30f189c30e85c8a30b18f42f9518385da159c2b582c4a1ab0c3428390d52303070c04782088e031d0c380517f8aa6154431c517d8c0e16528bdc48b091a17a28bcc485090e17a22cdc4d50b3545de0818160a2eb18b4314862703d20a840cd821ca2e7194423a51718a460ba4052821285f318fc17c516f8612129c18d516d8112443a8b5c4a90a0a070c04481d7040e45a687086a2a2cf45043218638a2cb0c4c236846b069d457e328915ea2c716dc2df8638a2c3023c10346cf8eea1b3a8afc467037211da8aec0b301a9456e7d281f51e9945668ac84ad095242028accf69094a3daa8abd15720de12ac8515157894a129c838515581e20f52141c2e70505454e2e586fca2a300cc18d514f8626017405e834e83df071c031821903dd4536143859aa2971bb48a4c7830d91451e0c7819f01a91a563bd8694a28b15348a1d0e70e3545062ec85d7093144fe284853aa27b071c0f7459b838e166a89dc50b070e0e0c01285df093144e60fa8f7ea26f12c42de84f6a26b05fc0665133826e1062898c5230a9944be29181db04290eb623680bd075944b617381db0a4608540c18284a257175409f82baa2530bb42f291278a5218e2892c46905da179c31c51238aea03c412851098902442428b51218946075288fc4c300a20cda88ec1f52237074c336c0710d4a172e3bb866c8b8f172c30f85c6a233191430451178eba1a9a88ac0c90a860eda889c1fb03a544462f88516a21f00b4064809ca21b195c37d510b890244263ac87750e8d07460df81d083af06fc01b81d6a20f150c882c5030a25440e2828512a2030c6c28b90fb8dfe1d763b8875c8d7b43ec35e50ff8b5e048c14e50fd837e075a388c71121f71dd437d50f9895a097c0eb50f78b5e048c20450f58e221dd433a50f38b6616e431c411182b6028a085c5db085d02060888015021501fe040801100fd43c623384768a33132c146805f03e1145628c847b0a2943be86d8106a1db140c28b50eb893214ec2b38638a1d311f426f50db81c603840d143ad8a720eb2193c311064d42e60e482712171001e003800321b51ade23683ac8cd319a435b470d8e861c32873c7830ec943963ba87108e0b0c4419646578cae1c12871c0e50219433618890cca1c31dd435e50df84e6435a86ec7070e25435e17e82b48ea3141486b4001800e0004368c4bb0669196e32d87508cc3198436847078cb61c1a86dc50306d94366188832aa1af1d6428b50d586da434e33286c4a1a31c443ba8758a19f18f42a646b18eee1ac2866c4b50659432e018802d1c711c5e072810e8ccb199438b50c98d621ddc35f46af8eea1aba360c7710d81431e073810e8d0b1da434250c5836605da861c11d024200a2860c11f023600a285fc5db028e10ba85ec0a5019d166e03181f085f70b8c17d45958b36121c2ca50bb87ae0fac81a50b981ca15ac12850b787ee0f7c82c50b5850e0aba0e9c1bf03a542ce1ec83eb1e1542c685790b1005a00c470c50b1a15e360401b8d6ca15f00bc01a803b1add) (ReplayFast.packedGroup 6 0xec456b52bf828e0ddc2184905967e24141d88b24a57b14e405e83aea43f02dc90f52bb82de436a95cc04502194ade37086eea42f175490b5131836245c432091490dda0bea27fc137087245da27ec4fd090613fa342c523014a1a4c34b91490d0a1d9c8984a4f83521a1c34c8a4ea55f4abc0a5824ca56b01340f152afa2464abc12752b38b06098a958c0fb034e058294dd29b02c14abe2b9842ea55b05fc15d52ab81ca0932954c12308154a9e1bc814f08614a7e1b8929ea54b160c0818f14a5471a7439152a1a3e6033a94fc61d0c4210c494ec1950d6d46ae06791ab02c14a6e34c86e6a53348e42f95297826e105a94ac195086119961cf839d097619941b7529380720c6c948c09d251f19f4381523f81f248fa946c5570e8d4a2e32d86fca51306d492a5287808244ec0145285a27601da941c043064d4a06364927f8b360d8293ec04124f7436c0865279890a12442cb5277867a0eba93ace071b4e07dc6db52738962165a938c44d08e9057e07e815ea40b06d422792548cbf06b403780ce82c70bec0b181438d321bd208bc6472409045608b81150476198432f41418282050c014526f8ad2466a936c1a305260872935c7350e3949a625a8596a4cf145c932c67d0ec1498e2d38638a4c3149c1ce456f8ade18e2109c5270425497e270925d8cb61a92332c6650d3d01e602c8078a4b704d40b152598c5e0872898d1310ac207e40675257826a174c15e52558c9e11d2929c63f24a30bec2fa924f8ede1bba913c147244d493632d875aa4970d941ce52498c8e11348fd52478d5a1c0a33fd1490cfd4916860829ea48702ac1cf52418bce10ca91fc13102c148062909200a47b0bec90380cca477148c907876d0a9548e634d877e948f04fc2ea82bc8a9f153c5235217827e10628c2c4cb226b015c89e4a4fa26a058a517c52f0aa924ce265913c8a9f153c3278933145e28662268470926728bc8af8a4f143218fc2a7864f246224cc0d582fb0dea1a6490b8435230948de0a384308a9f153c52352358a420e72919c4d50699153e517854f2463113c525c1b508e529060ca80d48a9f292c2a786510c8e293c5178933143206ac90786f50dd61a64377876f14824612917c137087648b62e88418a30b24cc15a808101fa10f476f4a41886a110452081370ba2105c0b083e9230948ae0fd8e08a3fb06bc906454f8a9e0b7c8fe8a46a453029c29080cf03f61532913c371086148962549223a3d6488688b8516a3fb28bc5259221143224cc0d5920f0dea1a648fe9216a4430b642a7ca2f0a9e4874523521f86ea025290ec1b5089e11d290dc1510bce10c290cc3390755153e4998a4b145e293c2a78a190356483c37a8699148e10f490bc4710882290490ac137242703f40b0521186720ebc317840a8c1b06dc878454fa2be291a2a4c54f0c1a1522907c1ab241b190417d520b888a11d2904c5650b2d481e34386f4a40b11448fb52038dde0bea900c0a7073947fe3b3854c8edb1bdc3b651fd886a11c28fdc1b708e947e634a868ca3ef06d423a51f58d221bd28f9c71b0cfd47c6113807ea38b149c10a51b789964682893c0cf224e15328d5c6850d2d46a62e88416a2e706d487851618a0a463c350c6c70d4145461cb839106e2116289dc05300aa068a899c6630d3d449e344876ca24314b41d7511d8a5a1552888c3390815440605380cea1f303c42ba8252a1cf004400e810ea1ab17cc25285f4a17b070c8d54789861244023c3c2ef21cd13060e084c08f0b071c8d44783806244723c0d1cf236d044601a81108ef71294888477988d247122ecc5d9224d1dde04790d4865b0c54196456185d215823bac46722e50be617182f88ee70c248a847718a0e45823b4c46322651b4618586d08e8b00ec87c4743837e448239cc3152275073e0df81ce84270ba4109420983860822103c1c3040d1be60d890bc86630c2c198433786160cda142c2e70509078e0e081e283c307040f041e58382079210ac2e904290846174821086db0c341b641d5837e075211ec1c504790bde17182f685eb0b8c17a431b86120c6a199c30b06650cd6185833487870c3c1e1441588c6105220cc46308310e76232839c8827118c209469d8df21a7237bc6f90ded1ba637c86e88d131be434441878e8a061a34cc7450d311c863a287208dd71d1439c46878e8a1a1a348c7450d21003e375800e8d5b1bac356467d8dd619f2339c6eb0ce51b5637586d48cc71d0c331472d8e861cb233dc7430cf51d9e3b487668d971da436546d78ee61b5a3b7c77b0ef11cd63bd87348dc31dec37047498f061d22333c7830ccd1cce3c187328e371e0c38d46df8f061b7a36dc7830db51d8e3b1876e8e7f1d8c39f47298ee21ca238ac7710e2919e63b886788e4f1ddc39347478eea1d1a32ac7750ca91cc63ba87308c371e2430d474d8f0a186a3a5c7870c351d263c0861a89031d2424047478e8e1202350c74d09011a7e3a58480830f1a7c0c3469d8d42061a333c69d030d003e333800e8cc7198c007465f8cbe003a32ec65d001d196632c800e8cab195400751ef872e0e228f6c0450e090aee17282ba857b0b9415e441788c6105a1d0c46507410e7e232839e86d70c341b5436f861a0dba1b4c30d06d142ce1f990b286570c44195410b88d2042a23bc46708ed46860e391a08043)) (q (ReplayFast.packedGroup 6 0x4fbe0aa8080a7db01648b253eb88d611b402c835306914fa60aa80a0a7cf15ac12953e1871a4f829f2c60708b14f8e2f58458a77b17ac9de53e188d211b41c283830026121438253df88d611a49df53dd85be02029edc56b0b31084e0558212a7b30a7c12753d788ce11ac56e466f8cf219ba9eac6410a4206c41d893d3a3fe0bea9e8c6790cb947fe8ff86f2a79f0be49e6d24f0be54f2e1d88b16a7930f649e28bc6a78f0a1c15553c588d611a49e053c38ad2467a9e0c0e7079d4efe18b9154a77b05d422c53bb84be07529dcc2fd055d2e7e5da91d3173d494631f85d124a148ce0319232a76f19242e453b5a516137a520c18914814ece27c84fb0a5a458a9b7c08b26dd4ec63a686e10575361e6c3825b04ba36026c3cd8704be367a98ec08b0a064c729d7c4c906954eb6021804507ba0f6c6cc53ab8c9217049d4c62f0aa94e968859312a72f06fc3a25369893a4da48b0d25d03a542f62b190bc877f010c02284b506460c8425980110026005401583dd077d445606480a29e2f002404d4659811602721dfc4870936120c1df8f171e323a846ca8e29272e47ac35586710cf619640fa8eb3227a082c8b58ec08cb338a478280c9221e002403843bf89060c3c1df8d971b0236646b6855b22c247ac35386a50eba196c88a86590a86363a88ac1f71b0644f4105916b1b09196624d90e90a250efe242849b09064e941df865907b63a9477f81fb070e074c1cc86ab0e5a445478453a788aa117c425c1470865196678d8ea31dfa156c0fd911307121a8c355840f0e6219c478383c30192002c03843bf877e3c6c75186590a0e3b0a32cd1130d4643940df855b01160c3c3a384bb1dee0d2c1cc836c877f4e9c1df90e50eb2441c74d43bf8a06022c187939d06de0e641df834b1d3212ec0278337109619629d3c503011607ec0e986a30d561a9c872867b0eba0dbc88780a10a2e103c21b81550bd6117478153a587b638b29d1c6a303a54e8612d8ecca73b022c9ce5161837e121c24d825704b6361c6c4825104a60a1c15b8d831b0a12f48b0539f8976013c19a539d8a060db29cdc28703e14ad625e92b4a73312ec270539784ae096c9cb8ecf1dc2094c14382b71d663b040fa850503a645a48c7539784ae096c1288ecea58b16bc962539580360e1a9c9c347069e01641b15391806e00c46bb538f895e00fc0e9538da7020fac5e4538184f20bb4175817527014e2e2b49389883600829c3c4af007e43f25c8cb9117554e1611d86cf0d452e461f98b90a70709d42ca41638356058a9c0c60705c14dfe2828516a6fb1bdc17d537b8d5e0782610c48d090e13ea5e1d377172230845e18ba526f20fa45eb537985da0bbc2b5826b049d4dde17682ef04da4aaa9bac22b09f14dce17882eb04594dc6282877aa6df10441b74d299a524c129b6c1d126d7445c28953698976465e2a184de8cd301c48cb84de800f022435186ab0d4e438433d875d040e027488785130a2e148c31e86690ac100061cd800721ba00029b3c4bb09bd4d9693290eca6c7127425d854309be49342895331a1ba0db25cecb9d26624bc49b0c6370c4a4d7e17882eb228e1554116535d802243629adc6c50cf64c129acc2f105d6451c116535784b232829aac03b17ba2d3a9a9c56923314d460448c82a69f141c3509180a69b1af418d534b81be19529a2c03f26894d260089347803a04329a2c1d526871aac9a0c70106354cfe127824d091a00740f94c938a0a324a99ec10f26770b7c2cc53398112027299bc65b09bd4b9e973831aa66b497426f53338a0a1d1a998d32317394cbe283836c97bb00c40178bdca65b095c1554d299a52056c601525f80221c123a1c4a324be1d0a995c4650156061a32cc7070cb14ca62568d60a64f1a8c32b86d0a64b198c35548f9873623e2991c2ef05e21b22990c4f30b814c7e1a9832aa63b1a8c35586a721ca19ec3ae836d013a0ec4289531b8286058298cc4b323d94c5e04586ab0cf6028298ac4bb06614c4e2a18512a62301641a652f3811e141c1b752238116443a63cc08b014131ce185804f0cc5318e35487630b09317e2b48590973b2e7463c92f304ea318a5cec3f51739316e259832498430bb41778be381e215d412a432986ae010c1944b9d973a2f8c9798c732622308413c8c79095a09b462f825723d6488c35385f10eba144c62d91eb0d5619ec35190e1006e45ac8c78089260a0ae4291809d035215840b086990d99488e9888c2125e6095c91153118a0a316a987c1cf261b1aac33d809ca617106c22e53098ad6093a983d26501414c1604480a0a60714148c753018cf21a9a97fc4b506554bf6264834ca5f7039c08652f986ae12cc19552f78ad2008297ac2ef05d60aaa979c2ef05d60aac63152f185de0bc4977c05703d54bb617285d30e914bae320923d836248f2974cae915aa0ec447152e7a48e074a972c3c9081915be2b9856ea5c7174c2fa52e19db6415412f8f52a5bf00ec0e752dd8c3e102a96dc1b708ed4b660c98432a4c302ac93052d781220e4296ac1510bce10ba969c64b0b894b4605680af00514b3e32591f6a4e3191c9385207a40e0bea966c1350ba60aea3bac1b90ee94b2e2d682a0a5934304014824105394b1e3b38696a58b048c20652c381de03ac0d152c1835e0be293bc0bb0a5a49da473c8e715de) (q (ReplayFast.packedGroup 6 0x11b40df84a318ba2d7c280838b0046004c32b803718d6074c35586a50cf61c0432d93390636137c67893eb1a72341c1d8833098d700dc0fb8c77237a03048d5933898bb00dc25186750d46074c88981f7171231dc8de8be981824ce25afc30f21c21d1c8c785630ab60adc65a8d531ad51e0e02687828a8315043bd8505011200dc60a84a30c6a188c60393130aaa1d643af90e10cf6081c99c820b01824fd411645418ef600042a08b5e96eb1c0c33e933896bf11a42368383090a0e140118013182a18d431185550a0a00dc251846708d22dd435586a70cf61d7498293130a2e05542f5845b16bd2dd62828037094647ac12b8c5d16ea2fa418d4c5d8ebe19ec9828155020d2dd698991ed19bd15063bd8505011200dc60a84a30c4618c42a08155260a19d433e867b21c21c0c3b086ab040e4c4c28b81d323d6444c10585eb03ee095c18d8cdf16ea331c63582fd00ae4fec89e82b5063a12342cc85c08a831dec2828037182a128c2a093050cea19f433d90e10ec21aac98193130a2e47ac15b85eb04ae331c17e82e08a8300043bd8c150a8214140448037182a128c31a862308ce15545af854326261d643af90e10cf6081c99c820b018208b416c82fd199632045a04b5f8a0a022401b84a31a5a31743ac875f21c219ec1038b5f26713176282843d0a2d2fa62828089006e128c37d87030dfe438433e875d040e4ce49898b5f84160304663868585fa08b22a0c505011200dc25181bf086a4f14481838d16be0c6c37d87030dfe438433e86ad0eba4c0c103933903a64c4c289813503521504342816096bf339466f8cf728020c3c2ad93a48ef700045f48c99182a1dec62e8c9116be18d43118555191a150c64085150ec21ab48f58c9f84ae0202640c46708d210ec59b4c5da81a32025afc037094611a42368c5d16bd1dee3bd8c8098bb1aac353867b0eba0284041838b0a024c4c646477b82aa00dc251846908da05d41398c9116be1aac353867b0eba0284041838b0a02121424885170ef617ac2cc8c9e96bf00dc251846b08da074c88981f716be317402091d300ae01dc64380c10976028c64686770a8635928d5c67b0d564fdc12b810ca2cb4cd40e94d1f87364fc2620d28f01411046233846928110ef60d491aa8003504c20883bd1a3e503c281808b061a000460a849d278a501c62081d323d607dc12b9165277a50649d1940d1991506624e8d3f26de505e883941587361d64872939ca74706fc2ad93a2a77b140c24e84db0a261d7c33d8659018250429d1c49d08ce11a49de9108a2cb444c0df849d278a119c235846908da2de45c78b5b0ab6474c5b68175097611642f59108988310441de940f0002347c60a849d0c6a188c6208555220e4e8c8b287590ebe4394380939d06360e6c61893eb1869504e20889030779501e23384690d561a9c33d9406a82301048d2810ca81f330ca06c175281709cc04054098e061bfc33e94078eba028428b93e382aa4f8aa02c4bd009a07e40f053a3811612748839347a4ca443a8b2c46708d62dd461cc543165d000601b8c39006e00b401c8d1f182a30c40008b589a3f347c01b8c529a3f4d1c5c48c151a3e1c0c3568c532227128c8894d1fa68e2e2468f9165182a314c0fd84a327463454045830d037e128c32a80d7021a011418d8cf0a68f4d1c68f54038946074a9a3c04122ca4d1c60a8041011601dc0608d39013a19f4381940319e2128418d5403a7d63514683516581160c349e28d49182a095c669826918a632d40df803727ee037c35186ab0caa19ec0248d151712010403b80c101393456235846d009e01345f2cd0723a631da481c17508ce11a49f24001a7d630d40008c408d3f4a3c18d43bd98020ef460a86350c4611ac2368c070736306c1e0c5550a862c621decc01182a2ff448183bd17f2306c236846b23a62f949f58b53009a07e40169165181a0704045830d280e127428183c10e9e465c60343c18caa0f043a343bd9802240c236846b17fa474c5f281c1061a3054a0384a100720c6c3808c1b0a061a7c2ab919f077a3032481cbfd1a2a2fe49f58b53182a18d40d08623032211a460380d51836155406485431205345660a808b094200e418d86fb21ca500c1b7441188223454a028c10a80f11ac23684bd09762f948e98bfca80b0fb460f54038a06306a68ac4111a2a4f141eb83ed1a994a8e5bc93eb19f90e76951839ca80311ac23684bd0976319c8e98cd6a7ff140c67853fda78a33929fdc04127f3015c03e536f88d611b463d91d31a1543b607282529a2b0e4c68a46c798de474c6804411982a1b1c8768411071e345660a86350c4611ac6ab8d150aaa2c0a68ac5431a59104668a808b071e1044250803906361c0c33e80a108ce11a421c8b0888234f0c233846919ca10445844d15a786344468a83df19b543b61c991e88d8f4f0c0c88199182230040bb8c0d18361274281936f0e32439436386ad0eb243b42f58be917c24c0c8f582b704ae4fd417053f78946075a9fac2fd17e5359632d84dc9aa715ac072827104a535161cd846708d611b458b4c15982a354c6b293c307ae351260acd652786351423384690c0e11640ba83dd18294d0e9a190fca7e301442618334a2cb11ac23483cf233e007424691649acb35949f883f518294fce38a939ca7e335949e283db1a89) (ReplayFast.packedGroup 6 0x4bb43765483853a0a6c08f913ca90318a4317824b28fb51f41505455887a5152a3fc13522ed51f60c982c4a8f70ce42025479838e072414d5477898a13daa3ac43d28e74b3409a929a997f14d465f54719e1e0f64777546f8c6e18d486d8108a8db10242028121069551ae18b8313080951a60e483170aea1262a33c2430539519687b82aaa8c318843179460a8c7018415054618b120a942e2545f8baa04fc20b545da186102aa2dc22f0aed51662b48596a883102ca208404a8af174409b94558be648e691c8160a8a7160c2a7545181fa0592225c44b246d4f469e880a0a3f347e4096544f847e43faa26c1230541512e0dc9270a89344d4a0c835c9e8f03f408089309e8b188431785c09e8706b44564d079a0e3d0c7a38f8c9a7334e47c08e9b04ba3d12a09c1672825511e12a827aa88b01641d54f4784ba097c7a35443831210baa20c11d07a550fe218842b029646627a1cd071d41345668a8f42a87b03b40d1543b8bda1d22a1cc0db264950de0a8814907a550d60188b9f009e19b2a19c123053d4dee9bd86a2a5cf00fc97354318316102aa17c18b21e150b6754825b1d6d50ae076940e8e6b1cd43775429806e509499c5427806e027ca12d30103a505e607d812c82cf361c6cc82591bb105960b2817902cd508e01d81d2a843017c0f84f7384ba3a427a1cf731d3209747a1541fa1f20a82a0ec4470c11506e0a882c4a833018c89e53ff80be4ffaa0bc04d22a5504e6c38daea81f0afc12954099dda359478c54078026006c03e540180ae015415050c984ba3c7a386c59b06b5078686481e08d6b1ad4386911ea7ff0a340f853f5805e368a9dec0e504a1028e96183d4813f028c001809ea2a700cc8a953a586aa01649d7515380e2454c3b953a380b20d2a9d0d3b506354e7e06d8c26a6db12a49b6534f861a4d3a3c4c4a70f1112562d384949d9f06c47675391806e4da28cbc49d232d44560169114a6271274989538d84f2020291dc64124754a9621e92a48f0b4bc43c24c77894631da9b7c03703a5441e24e9106a6570ba49955363835a0bd2897c2e9225d4aa625792a8a56b07e495a5341807e4e42972c5a725c9482e0da920aa57f112495f533383560be2913c449244d1dc60e18770a17f11a485f52a9807e0c6a945c4a10ee5496e0448505040d46f620d8388892b125c24a90c300520d0420551b186ea02dc1d551ab808212d41a990d8a34716bc954519f898a131c31c432989660ca28c9c147085d452e2ef914aa2d301841a451558326062c0bb514b828e0f14224842ea22714241c5509d80ba068a1d0c0ab0a4e0e82767c2f522961582765c1b3015e068a6b2c3f707fa3c4a003c505000d35166e38d791c1245ac6d34d399a72096412f902a9a734e847844d159a2a096c12c8ef89a2b3b2c12f90229a0f341c817825f1d9d341e12d82591e3133f65ce81f7199933ee9c68baa99cb15bc1294cdf81fa04044914cdb8462098a665cf031ef6097c84e4cbf8a62126265ac44106e24a7c23a8189031a10c431486b69933029c1d88521073d32362b58590990f188431486089903190c2e04c7b83664572634c3dd07ea0fcc6348cf698cf06ac92d4c278aba08ea5adc25f04ba309a369c6d316b6319c26c8c7b01ea00045e593e1177635145e04c7b89b20d9c3bd46d387ae4f0c26c86d3178d2c662a1839b1631319e26c83670ef600049e48c6698db09ac1284c69a7863392633c36709b2319a2c9c56b0b25319e0008bae986b09d486b4745802a4362369c367000112060df874522d21dc21b3c3f306ce4f0c61a83dd19c90d9e634803b094606fc61a8b5b06162db4235846908da1b4c6338cf704be0fa4672831722aa0f3c8cf8ca701ae008c246855709220e2c66d836716d6468413e823b0cc24ffc24046d398d200ec2518c3501ea11ac23483fd236231ec18b9155079e467c65b80d7003a12342ab82590da608ec13e81f086cf128c0df830b009e31dc35186570caa1d1c1b3939e8da74d043694c69986a31a461883fd18b131a663493c3188931a661a8c6187ce30c261acb5b186a4f8463083f507ba31b49e18c6898db128c5e38d111a4e505c6a44c699a462f6ca0c8d6a98c30f7462283f52786316262ec70d0d5530d661a93c307de0fd46ad4c3587de0f746a04b5b89b22d6c6364b9f8062444a5adcb9f02562d6a5cfcc8119f62e7c6408c69186a128c02b84d90002341c64380890a0a4c4c3ac876121c21ab410393f7041609640f58c61050e3172640c46d08d6474c9f58c6709b232041f9877a9903136407a8c6c98c311ac2368c6098ef07ec0ea4c6b8c6a188c2aa4b6d897612f45b68c7726dd2db625d84bd09b20f6c1fa8c6b16d931de25d84bd09b24f0c5b683dd18db00045cf4c6ba78a1dea630cca923a631825b6c46b08da31b48e98cfc96b711ac2368b6d23a62d6a632c2fd05553176235846d197e474c6324b9f88d611b45cf4c5384d2438a612c1f703f62d6a3bdc001172915063a784dc8823070c24e9332800300042a08be080031dec2a08001182a10449e291a2882330949f08c310072127418d8505011200e42084be5a516464a5afc50526c51dee6298541800230543bd854118362f945af93c51a912f96235846d097a12ec5f24b5f806e2d7c5c48d1503f6444c355867100e2032469c4b5f88d2)))) (q (q (ReplayFast.packedGroup 6 0x11c2adfcacb158a56f656495bb8c9e4472adcc6fd19ea119438387270766150c6b1832918af0d445c68d0917b3013c19946fd98ae56e45c6846525521bf439383b501922f62adcc04118ae119495486fb0dfa195c39383b5018201dcadbc465009201641998d08a5bf119496f408da1c2023410481390ca956d62b1823aab67140c1b755b1805a01c2ad7c6ad173d56b61a8838d295955160559544946b0ec451a46a183861a82ad5c5870b1632faad4c2ef0b4a18e2ad3c0632b4d3d0627684e709313b267a0825f04b63b2245dc06f1175569e26a834aab4b16ac2054f419d2e09747a055a38916121427d55a1a8a62bca94dc1352536495aacfc5710ada18e2acec3f707fa3a7a96fd2a90e520eca07bc0f725bd566e26581f0ab33237403789b08e531ca437f55978ace159431c559584ea16f48be559389e615528e2c0ab23895646293958f83b61582ac6c1612b171a5437782f4ab1316842cf84988a9714841d8854aa40f06c490351278362029c32085210762449aac3c5a5024650cc20482a1054a43e2ac2c5a32b070ce4888958183360ebaabfc65921ea4e72abec1b100de481e90380ceaaf713acabd45d78bb6175c3138c810b16510419f9140aaf713c48a055798c861822abbc339257955d629080a7224d55ce70c825d1c653dce7b98f2eaae3161c640556f8b46102aab6c3cb086555ae3258470aad312cc86c5567891612441e9801d069555962688638aac7153cab0c58313d1557e0e3821caabb06c4a675259a4b20a82aadc05d069155660d882faaaaf121c86c5555a6024c12aa2c52724c2551410a55538ad20f32aa8c34d00ba1adaaa7c045064d4f3631f93cd258155362858382aa9718a430e8554a83f048c8d190f72832507aaa4c4ed09ce4502aa3c21324c2551639086ccaa871b4c60a55418c9643c2a9fc4c906aa13e2992d325039d54e61899538aa0712bca8154bf835a52faa33c5a928cd490e293924298ef00c463b553d89524dbaa9dc64b0c19112e2ed844aa86716bca19541989aa5062972c11d25c94afe2f192be873b11941ce53b388da4eca99ec279267949b6178926c822b046408a5539899a1262a9bd0511f5207dc7a94b7596ea0c6aa9ac03703ee4c3aa99cfb303ee3d72a98cfad20b607dc7ab552f802a007403e552d898a12cc27c552b83fe54a635d86f0a92b525487b5527802e007c03e5525898a14ea8e7c33923451e063c091cf07e60f64788552387da0fac838546f808251ba8fad1f505e9548626683a32745547e02b94fea68b12bc9a2551d9d2e3ab40fb8eec83cb01440f2550fa1563e240fb8fd09f9b06dc8ae4db99b72543c0fd81f51f99546e26781ec8d43141c3508770aa33140c2828fe6aa2f3d6c6f481f51f6144e67e391391c11542e1fa8d6c9fa745b48c4925a9b7736ec7e98f8b03ea384a6ddd50b1b5a07dc6dd550b83f6542aa8ac0b101a9533e906876d299d4cbe047932eaa270f741f790a49e170fd41f683db1e15383e1fa8d8a9b7336e46d481f71c1d392671d81f51c9144ce0fa8fb29af701448994d719ae207dc6bd55119c7607e4717550f9f0a07e4794550d87b23e0aa85cf2b03f23e2a9c3ced51dca0f9476e5247a70e491c95450ad894642b2a84d5071b4253eea7d8de6aa0f541479081f91eb154160fd81f51f5d540e25384a11f15540625184a9095e41f2a7fc4cf227953f62678219227953ee0fb8db2a9f312f4a7bc1f70e8553d62008432a9e753cc1fe83e720b153ce81e83e9206937562ad855d1ba953c67b38f2303f2368a6d8cdcb03ee36c2336c1f50cd953be7d48f5303ea378293ac2b304ce51327cdcfc524e93cee79d81f903f63c7279dcf3b03ea3e6a7e2cfc503f207ec7924fc59efa07d47e2466d809a12a4018866d03a953b61d1913ea9d70f641f88e0ca97b15d4a5e530f81124c3aa74c03b1b15539e25481d4a4cf141404492670139539625391589f7b013c0268fbca9c718bca358405078a4642a51c1af294547fe32091ff241d5386262913ea9bf04d40b154dd895250a2a6dc6370c6a536696183cea9af12a43c154d59e160f9477554d3894650a2973c4af25cd53462058b30a99f19042a5415f834e057aa66c58d0b89532e1b883aa8a8f19042a3876d241953260c5819b01a917d62e981350be948e62e881370876105a2fad2390be951fe0d4843528fd531e87c92c4a98b01440f15213887a484aa61d1b3093148de2229236a983128497354bf835e069c44c54b5834e03eca5a54bd81e20f4aa5dc4430c11511e1659446a86350c487854b9835208c4a3a54b7848615daa5ac23128e540b631b86350c5e0a840d1940f0c6e18d4074943c9e273c4c7c28259205952ce0738108a96313341a74f499d4609747a454af8ad60942a56c0b307553b4612d8ed0a95702bc032511b8062446aa54c0310cda073aa53d1a3166152962668346a8bb51aca2e54a3834e2502a4dc6370c5218d4310949aa94314241c3549f81da0afc126549d80ba0d2aa4dd19d03e5526624b83d2a92f08bc8955495824651a4150549380460422416c1c9107a506c416549181fa24e2a47c055024914de31781230a6e4b141899191038e072415045378a6614dc317831728d246440e382a0a7274e4c1ac548d898a13e2a45c48d092214eaa44c18b0811521e09a932aa90b) (ReplayFast.packedGroup 6 0x553c5028d052936075c878818f03161194231846115b62b4c2d1956f29ce4b4c2e083430c524ecaaa7c46315cd539e18b959f075e1adc1e683d306860dcc01384989a0b2814a4d8b8703ae1bf423086210c4a192c237864f1e2e4b0c1d786b7079e0d0c27a8d04a937118c0c6954115cd3416682838d14cf0fc46754a0588c62b8c23181d70dfa2c242318465163a2e6495e8a051652468c5338883062e46c4a73819b218604841d7831f29360d6c02089db2a43076c8e654e7ab4a444431785a7075232761b98498988f32746238ce2993b0f9464e4cb39a860f941f48cb2a93b0ea41d5862f03361032a49c3a9075618a40ca8432a53b4a7494a544396664a762238b00a52b0ea41d58629252910ae215842d0c524a7298ad31d23d549060a89240a617111c57c52038d2a480a88ac69524253c5e2328463163d35a62ef85e30931356629686b69a4301bc4ea4d0981660eba682cd5107ee0fec659cceb1826321602290d898ef118c57f4c4787fa302a621cc33183a430c084840d01ca13242bb84989867005c0138108985f004ca494c1d898e169c24c4c0f844250625c3c6fd170e150c24f846518392e8e2f88514970f1bf45c38ba297bf11942318d20975b0114a594b87975a075c37e846507da35541c68bd31a3a315c38987070e4e352c1da8d0501924c7c5c34bb980861c125a8c3f516a12ece1fa8c0e975b2eb40eb86fd23da0fd460c4bad8dfa2e8e1f88cee8e2300e462b871106351ca6394831a973311942318b2906722c725abc6470c1911fe323847083af2eb437e81d708fd2d2e2328b8d07661d5639387128e5b19242aa472b8c921c3e2d185c08a8301646ac4321803a04220ebc3210a82150c0eb84630e5a30bc5648445158d075e2a0854317a63144190849b0e5634146a5870f0d5a075c396c3ed1aa91cae2a0854317a6314401b832102aa0d4c5c381fb019211941da872f0ce619f478b95b08a83126c232854107661c9439686570eaa352c6428c511a0a0d4c5c381fb09c9075e0eb825f02ea30622a0c54109660c8a2a0c32102aa126c2328463063a0ecc617872f0e561ab439f8541190a2f4c6aa843f0b06075a2a0c46318a2311c2f8843e864312cc232854118a22e642a183b30e4a195c8728d4b18ae30cc61b832116960c8c1c683ed188d2d2e1a98b5702560f6c5ef94b318850c8e23295be864312cc241801106420c8c1a58acb15920e8c6b445418966126c2418cb317a6150c2a0804500862e4c5a5825f03f6342463b454197a6150c23284631746150419383b30e4a1cbc32b90e50d5a352c5c68c7717662ee45a593a32a420dc45718ae51ad3193c2aa45418a822d2c01881fb29ce3426352865b09c92e8e12f8ba3172515061a98bb30976352c32b85409747095c12d810f01ca2e8a659c49b190a119465986a30d56195c3968d4b076a341406080c9170e340e021835300f132ce24d8c850936075c12b825f04b6306464a8cb299630e94a4e4c8588ca150c60ec3b30e4e1cb43ad87550a2611f426e447f975a12cc37e8bcf183a12cc23f83ed1aa111fe2598c4d190a357c23f91eb272e095c12d8c1319623256022871688ff12cc62680371abe126c23286a30d561a9c98e86570e621cb43ae8d19076a03245c18043064e12cc6af849b08ca118c1a98d0306620ccc23e847f0016145c1e185eb2616350a642c0371abe11940aa8c851aa2325435186ab0cae19ec050911500122e0c19980431a060d4c1934c95a72e05d46094c8582aa00dc23185f1087e1d0433e9305192930762598c4d179e00dc6af849b08ca118c18e8323183a05546178d510be210fc39e87410cae19f40509115013e00245c180c1066601e46814c2f88c611242278ae2983b2f3c01b8d5f183a0e3468c931d23d64e5c12b8081182530765e7846508c635441c983e11a8630744a48371129530760ad94b318252eb66848cef1ad21bf45d68465185e30745fb939704be1aac39683b50766030429e8c8522d6082c11682fd197530766178c1d018203245b48175234d307601b8465076a1cbc33e8c1ca4ef004c03b4d699a121bf41f68ce69ac711942a183b29a431c2432b87150df60dac001831a98af11942318c569a130fc437e4cf5aa5e042264ec3e917ed307699c8c8493830ce44e04b8d88ca118c28183688dfb32745c686fd0256307264ecd2119ea327497c8d62993b327439286572b6e348467a80431a9634246acc35300f9352e2329314993b348467a8465076a030464e8d6306ae01fa64ec4651939348637e83f3183932761d985431ad1315e045836a8dfb35a437e8cf51a96358c2598c9d1a42011423284630a060da4389870725f2315c86c4d4b993a348423284631ad2140c1b490e50eb2441a64ec6fd19ea01146a5838d1ad20cb4aa79319093656e46b1875b0a86440c64e4d4b8dfa33d402283111ab235a4ae1954f0e0a121c24484b31ac6150c6a580212b89352e6ac846528862be458683d724ee0dfc6a580e70051570e6ac86fd19ea011418884652b860de41bb83712b8e21bc58b90c307ae352c1e28ad529870c4418e94c2ab8f1bf467a8045288711c452584730c3a52cca2155c39ab21bf467a80452b86292ca5995c587ae352aae1cd590dfa33d4232846316522c741ba804507ae352c0738021090e125486c55c18c9e)) (q (ReplayFast.packedGroup 6 0x2bec2d1956f0b824e942158351064910ae23288eb137e01bc1f88b6887030f141998a05170e075c37e861f0c3a51ac425842b149611cc0c4818b086210bc8d9840b068233041c0835118662e0a215ca0506661104215864b08ca2bea425c3330856192c2328ad68897188430f95828857075c199864f140a32d437e8b87078a1884325836907520ce41a1832509ea299a1e2c333140a11941e2864b163632d458243c586662814238844122e6457c1e2818102f62a444aa93330286484a1e5d1ed064a2e4c5c1835107550f161998a0508e2110c2208b0686d32e4c6604333940a2e1c37e8c4306660da45338cc108560f2c19c83d1078a1adc59883390a5a18843178cc1075a280c1aa85c513aa506422591cd03b6299415082a703164574116444b889609cc51c444b84ae160c599844b01010f161998c4307960ce443b833b08560c5c0eb86fd08c2067c1d383c5233615b44258a390b062cc48b38b3290970f1419980b718860f2c19c887708560c5c19e80e700520e9c230819f2336567c07a81d7140a0cec6b486fd06d233040ca8431086a06040bd810512d22cc4326958d15550f160eb8a0518860ccc215831701660f141e583390dfa2e1c1b48a6706aa34845a843cb88560c5c19986fd140a0da466083ad170e299c62181d708c20d6c94a83a90756107c3178637031a066c05b9111253a21dc5018b33197e160c1e58b3114724a1ca3089d5236e5484532442b8dfa28141b48cc10666524c37e8a0506d23304199842b086a311c07a8c4303ae0c4c19c833b10ee35a45cc884b12d2510c43b817b24821adc53c862f197e516ca39436998862e1c37e836916ee0d5ca4d43698dfa075c502833317260da46218b8716fa2e0c1a883a9075618bc0cd80b7017644441998311188628140eb8877197e0f2c0148ba7863e2c025c1c3f518252df65c98311008a039c3828b7d252a0ce419e8877005235a49534b7d808a52221e2c7b111f60ce41e293b296ef1bf40eb8a0506662e4c6218b87170610ac8f68b7d07b6350c5bb83512b5a032456d88fa97270dc4382804507da2ecc20d8b8387ea0f6c6054b7d87b62f121b4c3110666310c50281d7091a123c19d853527664b641d4433398862e0c985846510e221bc0eb8b17140a1bf45c38c4319c635445d38d6929c60fb41998b51179e2df2199c46503ae2e1c5028c43162e21bc4388ce31aa21bf41fa83ed1ad2538c1e284990a022e0c1a884631726344c67f804f06661c2438a836897271194438886f03ae2c5c50286fd170e310c6718d511ad2538c5c18351179e2e4c5fd8bff18ae013c86e8332979f119458b83c7008a32ea5c1c465170e2e9c6a88b831a322f3c6af80c9005a55faa71c4330326101c1a8949b87b6350a92fc14b005135466718ba708ca21c44378b17188628145c381d70dfa35441b083db06820cfc1c08d429aa3075c671846510e221bc58b8c43140a1bf46a883c5261612641c0837724bd4c2e232954e9aa3310c671835108ca2c5c2028ce78b462c921c0c3c7078a106c24c8381005201141f68bb299c7281437e8bdf19830fc41f683db19ce106c6714cbb88ca2fdc0844bdf88ca0e4457c4ba78dfa075c5c38a0518863544232887110de2c5c2308a67274a56e45d38407080a311c0c9818b033a047460e843307024a1a5d3c465162e281437e81d7170e310c6a8886f08c2468c1ac8a632b722f7c02089cf236e0fb48e68bb303b6106c500930b05e2538c593857f164a458c6608cbb0e222e9a5efc6fd03ae28146218465170e35441ac95b9162e0f14438886f2936064c8618bdf08620e04aa78498ab731194438886f1ad2553e2758b2497bf119458b949b0dfa075c5c38a05188635441ac91a3078e106c9858b270afe2c94275942117be2fde2248af897bf119437e8963021203f48e68bf717fe2fec5ef911ea6172814232930aa937119458b956f164935461ab80430e0a0fb41fa83db1aa2304c6a19489889252ca621c46515aa28140eb8c43062e2b741e28855197e4ecc1a18d6909320df428653b3997e0ea41d7837d0336569424c4cb38a5a5232621ca05188632cc96cc371160132ce5028b8703ae1bf496c8433032a1adc296948d19654b665028c4310ee21e45c381d70dfa18a46b483a9099232ca621ca0515b6310c3178f178c520e8c96c84089887310c502819b0d6e0dc45644c4395b60d0c1898a0503ae102431385a717321adc1be885509312e660ca83a508652b6e2038405033618bc1d74a0595b628142318b291672168c2028b9915c52b6e2318adb188656e45964c4395b628145c381d70dfa4ecc1898c771e2e0ce41a1949b196613d423b864f0a5a062c0da84710d6e102422e837306ea0e343138c1d188e005c6214c77aa82168ca444adb940a191c23890f1089a062c63b93b30812168c78b83392a9d28162318a0515b656fc596864708e22bfe2268afeab7f28142318adb2b7356dc595c64b165556de8af8463155245cc4b395b70d2a1bbc99955b7830205ec9094adb940a2b6c8af846508c606040bd93b306722a7c78b95410c9606d42388961086a03f4ac654e7889a2bda9d9c46508c64ecc0c5818d081655bc31783af163d4eceaa090f10c3e188420595811e2d2b6e2318adb158d3416232846315ed2b6e502846315b611c43258ae695b7) (q (ReplayFast.packedGroup 6 0xb5430a846508c606040bd860f14022bdc2bc844d089e299c59045d986d60b540eb85790c2a1194231818102f6183c2ec8a01140a2c84531844f14cf10ac4b04a6385aa3412502c36b05aa119423194e69403119416a846306d611c43258b1e8bb30dac16a81d70af21854232818102f6183c4268a01140a0e5c2ec4a0586d60b540eb85790c2a11940c0817b0c1e11042ec4a0186d621c416a8465140211044a94a0185aa11941b58871072e254a438c4451495214e2ec8952909b191c22184708bb310ac57e4565885e1874238436b85aa075c426836b08ca258c2bc8615030205ec30780fd140a16f42158b270b1a02045f8436b88ca0b5458b8a630b4621344b181d70af218540c0817b0c1e0dacab88a0086d7119416a8565162e298c2d1836b067e21344b1885310e221bc0eb85790c2a11840c0817b0c1e126407e8a671686304c2158b270bb22c8c2a18c1894cf258c2bc80810b1a2802531c2d5140b1194592414f829e497a500c42b164d0dae23282d515aa0b54426885303ae28042328b2508ca2c5c4b1886f08c62c742d1956f023a03f45028bfb17e216f41b083431826010c6a5945d0e12020c1bc871506d62ffa502c0450211280642982d508ca118c58e887110de21341ac930b1ad20d6c58b81d719ce11944b18b1708c2102c0c5819b033a03f459285bd21e651bc5f8484d85aa11942318b1d17ee075c16a846508c62c7458b88531402281456a886f10e2213495f84990b560c7c19f945d06f20e4a500c2d508ca2802502c46505aa2be2429c46505aa075c25a885314030e5c57c485383ae0b542328463163a15e430a817b0c1e10d457c8449088e214c59393cf1541214e16a846503ae12c425a856510a608a45918463163a106c241821f1402273ca248a050a86350c6388ceb03b60f9c5318ccf18260a8c0404a059abe31440fb8c7490a7075c25a82d517bd159616a846515a90b5616a8a670896159456482d514ce112c2b28a050c3a075c94f92270c022bb42b282d514ce112c429894c94cf159450282d50c3a075c2bc8615030205ec3078a67253e489c300896908562cca533cb010acb15945028cb505aa192c582456583ae0b543238a05196a112c2bc8615030205ec3078a6714961592533c1d70af218540c0817b0c1e11142b24a65a97a43da502c2d5140a118c5958b28940b281416a862108c62ce4ac28ae2940b0b54231864b08962b9a501c1b708e5215619c8ada90a7075c2bc8615030205ec307842a909b159c2b491928eff03f44b44323a6fa1dfa16ac32310a62cc42318b2903ae21344b482d5147204045018b33217e49bc5a18854940717ac429832303ae2cc416a884d12d2118c5948a030b32159c9138b009407075c25a846316522c04224839685ab21344b48463165215e430a817b0c1e163416a8b331556280c3bf86f705f1280e2f9843516020dc41c9485590ee21e42318b2908c2176cad58854909b03f40aa887710f2118c594861508c206040bd860f109a2ccc2ed95ab0b1a02045a1885597e216d431c48538646118c238917310a656dc57f8b2c90a70c8c65a8443160e0c8c0eb8615030205ec3078955109b15e4215484b831e11d2199c4c926210c8e199818d03360c8c878846316722b8c1b4c5a322210d0e1ac8bb906c10c8e199818d21e20d0c199819f08c2075c4259597109a214c1d4831506d2218419193b286d30ccc4258343109a215442983a906fa16ac0eb8369096a12c41ac485590960ccc1a1884d15b6214e31383ff173121360cf819b08c218e4426833915912136206842507510f163ac91028687212c1b883a9067232d4575884b06e20ea4199819f08c2075cacb85a30c72178c1a1831306720f141b8839090970ccc0cd862f074e102a37ec489092e16422b2cacf128e10ae21e929924250f2e25a8324878b12d486c801709310e0625885908667075c2318333070218bc1e2856915b6102419c818b21e22b8a1e2c62f28d614c40eb944106720e8c1e284b521b2005ca9c43c58a5a075c23186fd197e12c421583c507962b921c0c33303ae118c23086b7075e0e0419c83430aca10ac37e884b09621554571917308c6252c57280fd0a86304c573802118ed212e18a846309320dcc56346fd88c6214a2b2c315096a43641928017193910ae67783f307b230640108d4686670ccc35b83af06e20ce4191842a8703565c2b4838088570ebc1a183390d6e0df41b8831503ae11841b4884d0932212c1c0c565033a10221b4c3150ad2106c24c847110c10c8e0eb84b5096215541b4832319d6150c5748471083631dc577432383ae12d41b484b106462b242a1847108360f646a1436999de0f641f58d4708363552199c1d706d20ccc25a84b107020dc420d83a308e20d6456443cb8a8633aa199c1d706d215a4317946b0a6214d419984988703075c25a84b107020f1466c8ceb0a862d2a1e2c3c5171a346461b854325bd0f1687286fb0e261c9c6b192a918990e060eb84b509363474677871117a50da63178f1715b50cce31483330326062c878886106e253d41d543338c5e44444268cb510a9075e37e81d7170e281419983c5070211c48788441031a10ac1b483cb0d6e0eac53383391965212e6b486390d6e169c1be849888570ccc1c090f10316281423884410c1a0f140eb86fd08ca) (ReplayFast.packedGroup 6 0x219a791c1ab026e058278bc5d10c7e17ca764d2b725993a1e203861f285d39262d2829a878b43841e243c388c60f0a0f0c03703c135ee01884a926d6074a6b1c0391abf4d3492d4d5b8c0e16626abc4a70a2643ec3b94d558c4e18742e24d518c8653326a3c4c32989350e18883150721350614781f09a5b54440fd8e488ed348d493587689a43168ca354d1d8206160ca2a4d198a5a0ea211fc23f04fd042e9f390f901da042a395c4f30e55344e21e89569a0b0a94a274d01802a004c0b68152884b18e42128bde99ff163c2e34cf3829a0252677c09307151a7e764869e99db0cfc2d7949499d715a42cc4ce98c3a15da673c6430b91338e20d845894cf0eb45334ce197fe03c487b4cd9888e042a667c64b22e5330608e8c32997715a41e94cb981221432659c62f0c421722657d5012a063da424e8f66994b161c2c58498993b1a9423e9336964719345914c91823a1022641c5a30b5e0ac263ad03507b640f2638cef107da3baa637c3f307e23c6a628c65b140131360ba810e989313442d1834e988f00e418d4c43869e122c1c54c378b4a0a82619c5a3081130b677683f520fd306620d845a87930c4c19f811d08120f2424c4a198c8e2862609ce3b02b63a82608d53b00ed302e29694b0877f0c9c1df832497ff16bca264be597ca4a2a34fc69f1ed52fee20d94bc97ef4d6c9814bf58bca0b12533ca6723a52fc6276958897bf567c1e94bd3884255325e7c4b50b312f2e2b48bc588360f4a5dcc0a708ca1bc437a868f0d0e061c0968bb382ae032a5d5d4c721fd2e6624284910b312e4e0fd9434970f12441e94b838dea1c841d88521014e492c1c94b7f88d6498a5bec56f04a92dde10b913c96d302cca64921096a30d4c97f42e785ce046434e4b4b87de0fd47c441638c7e04dc21d8162968f06c45a2c0a7254232625a1c5a9053e0a8412182b4965b0ddca1f4b2b890612342cc467f83b6029429185610cfe033a151c2a328652c962c685c696470a9c590c5a50b912bde20e83cc95cf12a45734ac7a9e64e1a531c48b0922094ca414839907220dc01443b581be56d2001c8711496113c0da90f10c3e298c57b8b210c4a457caa0811708ce000c1da812305b60ab42ca8e6107e239ba1dad46b0812102c02c8ac701de52640a0400394962c8c08b81b52a82000c12b8595044221c422790f10c3e298c57b8b2122be05541da87f907e23d72591ca4b022e06d4aa0800304ae1654438844f21e2187c5318af7164218942338b25164603040aa809f251e4aa2592c0d124f92c8e12b869f297a102487b811d15ff0b34126469f9d92407c12c8ef0893712bc25190388007000c01b88711496113c0da90f10c3e298c57b8b2125b6550408b80c102aa126c87e86ab0cf6027a24dc49b095e540434f91588007000c24d822110e2292c22781b521e2187c5318af716424b6caa0811702aa0ed425384ab2a063e3c34fc591091a13da001c69f000608844388a4b089e06d4878861f14c62bdc59080c102aa0ed40aa8afe8d3f08844388a4b089e06d4878861f14c62bdc590815501821a7c1dac0c11ed23d8404f86750cee195c3938b2307720ed42a18399274a3d9a591c40b2882468c7af8121091a07cc88f8f2296434a0c3828353090e510258fc03922dd1a7e01c869f01352c6e1ec83f11d0d2bfe34f809e8e5300e439483b895ef06d4525844f2a822c12573c03726292b5e245848509ed2b3e247848909ed2b1e06881a294cf43dc2cd4a63836a5504525844f00ea2b323fcc2db05691f7e8d1941928651ee6177811b287a09fe2d2829c841312cc264835109f5077e1758b9d168a07046168a6304ae0b6c16e8c83175633b49a880370a0a47ac8b586a30d56083c87086cf0412299c6798ac7197209cc5fa80db184e09fc0ef81db0cc61ee43ef87f902b20bd42f79484958f299c6798a6305da0bbc6528be304da33841f48bf494cf298c13a8cb894c74bd465c4a0589524daca9e4a01897a137a429c2ed05de09a412646c7a8e20fcc1ee9074800f001c6244615a4ca4c12307c1c3011219522adc1c11af51186235846d06a20602168c39b136509c600d9276800f001c1388ce8800f001c5bf82d10c1e0d5c9eb42d19796355ca9e86a70eba324428284a908ce11b428994291a5a0ec44e7427184e2356c9e183d91a8109c61fe83e50c2a3042003cbcb04e2356c25680071922214ca144007992202242ad84ad05a200dc0df8b4708d6118423681f503f631bc8e98d010616214c500809d1aae34b433a850524ce001c8c58fd3011a1d1c2f785ed23d608cc29284bf276111ee948877284e309c4168c46b08da013402786c684e32f2c6488089140a33a425a93c31a820c3c50080d708f6037c6088caf008a354c2b58271021e0b442cc4a01806e06fc32e86791401281601b84af0ee61c0c33e8a01813a214e0648d2c8c2b4f146a0447b81ba036c23d460f982a07dc1b380011795156e2ae855b08f732bc9ef8d4083c30224307847b08f20784103460f83a61594351847d21c2081a2ecc4a303f62e7c92e93988acb4dec0e9436b836a11da16ac439252d075e2d18404830313241a3417b86d6075c2ec8a01030211040bd4181909a12d423984710312192c62f856482f7075c1b58a0110e2213416a85790c2a11940c0817b0c1e214a500c1d706d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9c00f8489002e01dc0378dd11b42096c12c8deb267a3622441c68d08a2076c0e388832a12209400b801f182220a2441c88310493cee5e583968573071c0e48e49003e1224247801700ee542427b82290392071c00b801f00ee3924a77817b0532044c79d845105d221143d9883303624d8c052806f0dea37046e882b9030d3cee228820b0392071c24792e29b633cec6d88d9ca5c70a64a4181930c4e0b12945d28b07214b7e5ff82b2847b158c11e52db89e6168c9db52d99c8607dc7354c378392071c61b507387da41ca95bc63f25c52d1e1d88b46a54f5414a7d42498292092211fc2a5047d4a8613c91e495ef15c457b414b829655b294fc59f2ae1214e0728852980b05ec6024cdd82f633725b9c17b16e534c60bd8d309a5705ec6954cc582f6331261fc17b187d2efe0bd8bbe9a6f05ec69b4d0f82f6343a692c17b1a4934f60bd8d3c99f305ec67c40b58032082c22880b4a53b10eca2b4115838a045294cc037261d484e0d39212a52f070c9a7529187ea544a27fc1ab09fd4a2e1cb844907153e667cc81f51b8d49f605986b6a45307240e38119240f1f648eccbff0fd544560138017021d3f16105822c991705ec6454cab82f632aa292c5251d9d3d7e21d92b0905b17342e885d3105935c637691490dea0ba405281b10ac234b61408186857b18fcaac93330f31081615d820505790836106866691270a843ec488384561224247953b09ed219601c9304898307240e382a71c91081610284c08fff076c89791d903fd1a360e481c717fe392443e44518d1a11443f7468d8d1a088c3ff48618c92564a41bc6450aa920c605392068fff1ffc22888608fff1a3410f87fe900b0ec443747ff88a2222c41b84510f62114441f88310ffe1144346880510de1904aac86f30ece1bd434381b1038e0ec42909101245247fc0fc8f24906320dc228868d100a125c244802509260b7c16d886507160e4c0ba8599111611443468805039221bc40d88310f61219641b84510d1a20142248865107e21bc3d8864110d72e0caac486588a2222a41bc2210d1920467d89061101707dc7ad47ff88a21f323fec88308721f32228c68d044211423fdc1af1ebd1e9e0d8920c88a31e9c0e3868d0c42087422887fb089e1ff23fdc1c90f4e18740e3868d0c4208740ca82c50c96194432387b30fa2224c24784890d1a088c27b8805087a1fec42281a9038e483c37a868710e61fd41d88fc522011e9e40584510d1a1e9c3ff881090630ec469c4811900a125c013801f091e11c487883610882062c0c6834f07a6557c31784089017114434687a7243a201424b81c9004e136440592f906a228648af847121e210d422081a50312062c0c683d32abe101c28d8629058a0b8412b87fb10d61eb41d88d451ebe01bc3ee47fb8d1a088c42087cf11221fec418480b8f4e088c4028acf092e009c00f848f002e3044238835b08820d3c1e98c768f4f088c244848f09f21e9a3f0c44107151e9e4028223038e1ffc42787e10f4e215c1d88f9a901334b46b88d6e900f390c71a81f51ae9200e0cd821c8fff007c00b807688a31a3411087a90d1a071c22887ff10c614bc10e818d08ed1ffe34688030c821ffa401c7c7100621a4346880510b60ec429081a9014e1e440e481c7043e0b3c41b87e5105e483c37a86f3299e47fc34387210ece136424e84db220248d49148f3b03f21a8416e8f1f046a2042401c68d100a216c1d880a7043e20dc3f293330dea1a1c32f44518f52201442d81b510061144434847710c60ec431e880510b6029c10f88372afa1f92402c0bd0a72557a401d2cf10c91ffe10f88368ffb06340ca8027002e05dc16d810c8d1b2024346880b1432200a3fdc5d3026a18fc0d5933329be494c37686ef0dbe1dbc3dd82bc8d1b1ff42f587ff0d191eee86a83c5878a496a346c80b0f761a343fd48018ba6494a3fdc7fb1002201c86e82e090031a3440081370876219a3ffc7bb05961ffc346880105f306ac17c86f50d3204d490947fd900648c440447d5892e12242cc479d88763c5a346d29125160b1c3ff8135034e445434688050ffa0464113879d0faa4a3c07d927c900b07240e38bff10094a4616c880aa51f06b4037812ca5170b5c3dd527d85a61fea8fcc1a723f2472286ec15121b9182e299821c8bf334842e385a5055517de2fc860b0bed49de00c954922fd49be07e8101124d092612482c4a4d714e4a5052638a423d7a8e8c0190c9213cc8e8525f897a128c0fb84e0a497168426b4e0d803217842f28f409bab37546ec85631c19156e261855aa0e70fc41ed9072a44f0fb41f583d720ed473621c843d167544460d581a911a943760e485e7058942fe0d581a90f4941d6219842d0bb6117a7b3c44b22393d7e32093d29d733d3c7a8839b1ea5350e0f88f9a9a4319249904c75835e0bd2446d4c9062f169414f43159d223ae412d8ec4862707648e2401986260c5c00c840703160c54a35861f08ea3484446487f8c9611d243cc3dd20e521461eb8ee88fa731d41f883d920b10c5600c8d21062a1f4c4464315862651ac18a8317080e064c313843302aa3d7c7b38d4308b5006643c887f10a254ec00c4867a562050c960467f80de19fa3e9c7d3089e219a188d31b2ab10066188831300320d6a7b3d46b0c3e0c4c18b942f080d3d7e690888d089a) (ReplayFast.packedGroup 6 0xe743f4c06d0fdd0e7665f880f00da0b3c2288817014a0ba43db87e90fb606a429381350fca11341c9836524520e72407c80f102f01b43cd480f997e205c407881f8596114417481c9038e01b47208e2f0fb61edc3f481b10c7e0af409a85d308ca149c37a86ed26561d24089859d1ae2224a40bc2d3101f3aa43dfc06d0fad1566228852708ca1efc0d4881f05d20b8440782b721ba18fc99988170dea1bb437785d108764944375872122921d243b785f3094a48bc9218213097e156494b45f988ee13cc0dc85f89d53125c24485990392445469c4cbf85be0b6c65f8d469c8301b43ee4e2f80da1fda6b4c06d0fd1351e03687e4997f1f540e48027002e481440e810d1a71201640287b08ca3194490e4ca58892051c8624c1d896216625f8c06121392fa627884eb015122060a0817690fb18743148e0d0aa921ee27985f890ef02ec0144833826e46a439a933290570ec44564829880a468c2d3825085870b0c17048278c5e18842e14823837e4c9235ac04525f5139635a8d4689c7139423c84e290431334ab240198032329240ac01917e1203600c8d688ffb006460e414f8032053a0a0c01902811f0e00c957a8baf00642eb4797803255223c7c0192b111e3600c92448ec70064ad546c380323d02354c019197d1a3600c92d08cf300649644661803246422fbc019250d161600c91c0893300648b342b98032450211ec01921d508de00c90c0841b00648614029803200a2054c0190931026e999924f0bed01eeab98e3e80db01ec054827d00da09d4632406d815209f403d82fd056602a403d820d047a01b417e8451013603f408c81af05ea1f3437886dd050a185ca9d8ecf0f31026e07e87c480db08f4054807b05fa08340e481bd038e0ae433082731d6a3adc7478ea91c363a9c8f584a50aba00dc41980890d461aa435390e10ec61d74981858526e208dc2f7809b0f1e1f1432a811900da47e204dc0a905ee1bc437a868f0d32472c04d8119251d198615c8027038e005c087880f0f7e3ad475b8e8f1c363a9c0d591eb05ea1a8c35386f521c21d7434c930326e2472a15cc027002e095c0878678847b01ec054827d05b63192054c68d00f608340e481c7015231945ff823d1e563e8432e82b91d6908f60e3807b041a1a340548027002e08f4330810d1c35198610681c703923904717868d00f602a46328bff0573096440a423d8d1a01ec10680a918ca30dc0e381c917fe0bf424b848905721e342dd865d047a4cec24b84890b3230dc0c58193038e07245ff8497004e17f43039199085e11d43fe8f9f04b23ac211ec18b0326125c0e48027038e3c7c74780db0f2e08f417085fd0c0e466421784750ffa3ca211ec1c703923c7c78e8497004e0adc86e930307aa1b0c793866104791e5e24b848926751e361068027002e1e3408686788f1b07240e3878d1e5a09647d1478d8392071c12f90c88cf307240e3942d1d1d1976013801702190ae6346807b041a02a463281c703922ffc40a40a9838e095c98782db04e609d43e1865d057202a407e8e8e857307240e38e2f1c82386c15c8e4a8cbb07240e38f2b1f423ad47eb82b981b60ae49cb4525a2da499428942b98aba4e1211cc2591d4d01ee10681c71e42083424b81c9004e12240e380171f3a197410681c700f619e415c8fb109523e4c2828e4303923e748f586a321c24c0c11c8451037a153c3d9879705a61d1c29288448cf3083406081c71c863ec433c887685730ae403d8828815312a401b880d23d60b7416d82d305961aac353882b0f86208c410867b0eba4ccc37686df24ae2fa4228820b104e08b203dc07b038e0724724820d08a2082c7908f931c863ec425480a901821e3440691eb05a61a9c116875d104f14f4881478d841a071c0e48f9d1e42125c0138489002e197233cc1c703923e747908497004e122400b867b0d5647ac32ec25904b63aac99e8fb28153071c7218f9301123c8401b8fb103923e743c68451037a1e84115822710ee209c41186750cf619e429191fd21c21aac376930323d6452411982150152197203dc20d0392071c03d8f211f3a3e4c7218fb1006e4ce4419c6750cf64384355883290ef071c790803726723e4a412c79f05a61e9203dc0c1041a072400f81c7002e3c847ce8f931c863ec401b85050952209403d8fa910ee21ec18d8fa490f70d4c1ab8fa71f5e150c25d9313249a137243bc6fb0e0643843568833a60608c48f54825841a071c7218db301923ea23e8c37124f9083643b82cb08a2076c43b820d0392071c16e882b17fe2202106c20d04520834115887708a2076c16d87d1261e208c3e1882125c60af23e8c45103b61a360e481c710522ffc43e420d90ee114410582dd05b60b4c165822d0d1a11440ed88250392071c1598bff11022b3c98d81c703922ffc422863f05ee1bb443d859d0542044c36f845105d220cc3e881af026a083492b487b8c7e4c5443d531b987e07dc698531588a2148c97688328d1b1144105887705a608b40ed868d104b54ec98788248d1b11440ed868d10514c3e0e481c7054a3922971c13511071bd434c921290ef1144105888305fa4b8c43b930f045a193c15a942f186d4c3e43b888305fa54ec15a487790ee4b8a985c52d10c121de0e381c917fe21da971cc6511071a3422881db11061e8440684970392)) (q (ReplayFast.packedGroup 6 0x1b8c9e183dd18891ece1178199000e1ec45f9877b2b2a1b8a3d8c199000e095c8f247af88ce11ac59847ad8332240c00347aba3aa07c23d4c6cf07691e96264834e8f470b1417047a1899613e23cfcbfd04b232a23cec5bd18691e6e064847a88d311a423586e3277e1b94606479982562d9a315c1d9184a07e45ac419987ae18ac9e1819907de4e34606462b8c4618ac21a86090332119c23491cd0f3210dc4ba479988d2119c8e689708f2b00eca7b40dd88d611a406b80dd079e35320ccc2df033210dc3ca4199886a06440cc82db05be05dc2348467147a2cec2c193c501ea1e641eb8cc9178e35342de80008f33119c2348b388f2b119c2358b328f232c2421b8b108dd32c44584843b12ad1b966a6825f18891b8e3718c1f17c2096c5f546e396b632dc12c8c588c37160c21e85f28a6b18bc31085350a62186626085c48b2733f461445819e92097c76844c18b1e162405442bda832468a140c829023a101a118c4b10b7a164a0c2d12324810236036808d0fae0b6c16e82d305961edc3fb87dd05f21f6a046c06d030a02343f292050fdd058e71a8e6f04b6395a046c06d030a14f4140808d073208a4720879b0f6e06c417a86f50dda1bbc37586df0ede08c43ed90dd059e1fb43fb81630f3a48bc21d92510b024e74868910484631a6403687b704ae07240e382b705c2191490381b10f210616228820b00da205c26087d9045a0af43f982c705ae1fdc29187db0f6e18f42e98231026a06a40c2428384be3b1a0c2c451014a0ba415d86e30dce1b9437486dd0d96158430d81850c320a0a30dcd2d0c351e4e08092b28f2304d411882bb0b9a182421a91768f17176ca0e44c180da114410587f5098208b23a8c5a30b891d2609b8f5e8df3192c90e4281850208a40368257092e12242cb808d05021e6c3ee86490df218fc3fb87ef0c0e11c237cc64904ae1f74296857908da556437886d70df21fdc2fe82df059e56a43db87db0fb2040c66d46f98bd61f522fcd0b31dd5156631e929c873b10ec419428185020af6228820b10250a0612b87d4837b192c35b810f831a43c2046c4510416007c01280bf011a06f4140810f057a1fa41ce8025004e007c00b915f10710e762ac801f091e0d2c2338257092e072424480250926005c41a884f05d61dd40dc944b088249ec2cc8859071634542c1839b07391566327847104ae125c244844d0b3217e48af8844873b072477f902504b23dda15ec84122be222a087c281102e06f40d882bd1116218c91887cf0206043c22684411122221431f85832539043e00b80272462095c08787cf092e122450c88910b324a9215ec2bd1a8e48143f442bd902e1e4c140808d1ad211440d882f304ae0ba40e48027038e005c087806d24520bd43f58bb917fe0324155918c85031efc16e82db0502207c40b4281837a0b4c40e881b037211da0dec08d100a06f43d4828114321ed2140d15f0f4a1ecc3258ccf08e21e6415e8435088203f437a87af0d323c8a0dec3b110b6286443a863d037a457c41d41bdaab21bd434c88730c96487423887c9086a110407e8f2310d904fe97990e50ea10236228839d0a460ba40de82810ab202943c5879f027e21bc3ca883f111e1194320955d25d606c4aac850f0dea1bb43438721229201b437c9201193245c410a802d009a022c2af80a1011a061a09fc79f08a21564052839d0502148c17487490f921f1423286412aba4bac0d895590f8e1bd437686870e42452403686f9193245c410a8b83005a157c2208bf7030e04fc3e547498f3e1e2c1ce85590502009c00f8025002e0b349188869107218f422880a50a460ba40de955d25d65564288850f0dea1bb4036882f10b61e44343872122921b7c2e984650df248048b882150e9200b4026808b01420814046c08d0ce91e7e14082d70f2701b43db478b85b20a043c9878b05be1f223c9c2df0f991e2e2ac839d05020b7c3e286412ab21bd4390920106ca1f1c22683928ab30a043cc87ab0f62156416f87b48ab30b5c3d2845125821bd4390926106ca1ea42278392850311441ce85230ab21e4c3d587a301561e2c3da863d0502114417988250f3e1e8411892cd0dca1b2c897879a8f3f07240e38bff0f590a0609a8451015611940e481c7217e1e9417d86f50dda4cac8a492ed022608542ce828105421e823c5c1350f1605542288523039206f42f582d905ba42fc3d2879f222a47fc320923b05f6040c24e86f50dda1a64390914902ba498492182130a0e12ec9339109006e08d4749479388a20e7429e820b0f26204e16c822c8f270e742ac879305a606a403687db0fae1fdc407c1350ba618f468e4793873a114429e8fc48abf0464272455982aa0e742af8793058e0b3c2ac880f10921904aac86f50d3213fa3c9c2cf0f69157e2af879305961e7a3c9c55f0bd605542acc2c705961564409455f873a18f486e82b708a2148c17482c7217e1e4c3d587af0f4a119405581370ba210ec92882fb0ed2144437a86ed0dd61c848a487492352490c10984bf0abd1e4e31e90dd0f2610d421d883d10da21ac42f47938c7a437415b8793107a20b409b8d1c8abf157c94b479388a2029431e8523037a557497595590a1e025c04c86f50dda1a643438721229248fc37c9171042a01348c786c50cc60c2c64c8792901f43741678886873b) (q (ReplayFast.packedGroup 6 0x4940d14baf96860aca5d4c4a127412e6e25093b5188d19a602684bd0cd12e560a081a2971f014ca224b89896a33aa5c1c0fd0202225a5becb7d1c7a127471d4b7d894612a47444b79a32a4ce25b6ce391e7200d499c4609832a066c07944f5a7ce093c08d84f485730ae43044b6b901a21ba5b3c20d08192d8e04981a296b7053c21744f5862e0a7c26384f496b354a417a4b539cd21ebc82e4b4d895a00ec9dd4b3b82b612a4a134b39a63a54f258cd30111252b4688b8ba2941312a42568f1a920700dca128892917f08342034893806e1962448c6330c4a1712447c5a328d9222e2818a04910f2a041d88a88910b4ce4307867490eb15bc1284429885221ba439c551291921be285838a90db16f413a93b890d70ddc2864869aa560bea431c80d0861028e40680a290bf0bb470683c090b7022c3d748598d1a00a41ea884f829e0de404a48498782182417682e0908b18d401444e38cb6138a420c47308e2062c96e483f8d1a035241ec647088611d241dc0b5043920e602f805b03451e6e019879a906b09749cf482f80460432416c40b2ade4822414c0410f910f7e41483df1e220fdc77443df87be0f847784829a9aa3c520bcc1ab02f120961c383850a1610ba410c5af0246507c67080290d1a05340d142c9942a0b24504481f9b4204ac74a400180022fc240ec0012509206e0008820902f000493b442580021092409c00117bd2016000927a8fcb00045be47b980021ee23edc00129b11f660008ce48faf0004acf47cf8002565a3e5c0012b511f2600090ee8f0b0004765477b8002467a387c00122fd15be000856e8c73000495d463580024b0a2fbc0010bed18c6000926c8c47000489d456d8002467224cc0010f0911b6000916288d7000424c4469800243ca233c001225108f6000823c88c3000486d43c1800218e20d1c00103450d9e0d59203239508c60d5958b09fd028e000959f014500363c785c4800b0034002809c8333192c3874191806e00d474a40dd891a15b489a82a08003064400084af01ba00e4118934281bb037400093c91729064606e800107b211a206ec00107ce000401e819122de1c0c35680dd046206645ed91eb18b10666000803d032245bc38186ad04624f0c5e391eb1889064606e8d6b2786352206ec3fd0001001e2a19102800303741ed863108c206640038467071a06449f580010c6a188c235846d1a1635ac691839b15a20d5c1e08c1481bb18c42308199000e119c1c6819127d600043bd8d0b1ad62f6c6918d4d06160e6c04593c527be4e7460f8cb725f2037438c8035038a3054007805106cd1dee23081910f924f1497c83f50ef51f2631884610332001c233838d046235246888bc715ce3112318c0011a7e1f243188d268f9300041ed8d3e8c634f141fa8c0688cf11840c883290c46000431885c108ce2c3a3d9d30d27ed1ebe8f5803726191eb6246848709f1118600084608f2b130c3a3400180021e543d68bf88f2b00043ca87af0b7a32f23cac001182a2db4aa182310f2a30c2000c199000e4f0c0c893eb008612d419692f9182a550c63587b30002064403392a31a22349c6a487bf9a3e0e6c9f98708800306440cc800725f24fac02184b5065a305463587b307ba00023d9c46b08da2f545dd8bc116322ed23ccc2db08b11b4e352865b26cd06463cc81910f662e3c3d78b590b7a3054aa1925f0da61d5a3d9c7b307ea2d4a3d9d3c507b62de2369c6ad16b208c45a691eb171106463cc81910f5d18ae17e82b28343121c27b4191834206443158c59278616f413b8c4507ba1dea315c19104620664003862b04ee11849f08d3f1a462f6c5738d6a8c5704ac3bd85bd183d06861188199000e06841ed83f527c211a43158b95180e30045738c1a8c5708c43d94469988a4f145f041918c5616f40c8846198d2068467b8c1f07b24f146a641a198d20fc41ed93fd17f1064623482310332001c0d0819108da11843698d0b1a7e4f846918bdb01aa0e6c06488be8da708c40cc800707b60fd49f086d30f674f146938d491a222b9c5e346d388ce11ac2368bfd180e30041cd8b1688d331640958be1278a11a2315c2310c4618c460a85c116da1b4c315874302561eca3a1c0310e851e663cc8bf3278a332461587bf07b232f23dfc2310332001c9f08cc319a62ea45738cc68f6b46fc15047b19266088c8df479f891a165a372c1f503a511a61ed8c4484631b9411887b108d20f6c60f46e584621f241ee86e48dc713cc5984231a78608c43cf86e318c23112371c2310332001c30393c30dc6095c25a85990ad60f74656479f8f6a1e7c3df8199000e181c48186e304ae12d42cc856b0f962d8a3dac7bf04623054aa1879f0f6a07dc97347b582562daa3cfc7bf2a8630540fb87cf0f3e2ebc3da848327da33c466b953d18ba447a3dac7cf0dc61e7c3da8ca68f3f066400387bf182a550c0fb84a316da181c4818257096a4fac2cc84e10ad61d3c3cf87d58cae447a3e7c31918d208c23dfc199000e56543df42318332001c30389030f7e1b8c12b877b04622faa3e5c12b0ef51f261dd93c3278a11a23dfc7bf0c62188c2e287ae8f8b039462647bf8dc6328c12b8199000e1efc60a95431856181c0fb93db096a4b9c65e47bf8dc6328c25887b58ad6095c0cc8d5b000d1ece0008b9a8dc71ecc12c80f5045e) (ReplayFast.packedGroup 6 0x52c45f04b87970e0e2a9cfccbb18654e360be8310a62b528498a538790de444c3e55385871a43329bed51f1a114dee3548d08a6c7106c1e7535d8a0a2de29adc35918864e4c210881aa4bf26fc4e383b1114d28d65228a351185458692f84a322c14d4665182aaa69f17f495953438bf64aca99dc7cb18d5208641081c917fd4cde1e78780a6633a6c7c083fd1ec14caea0082aaa64b1a3c94752c39e8a192c2e392b3253b1f2c155525381f64a726b2c03f25850fe6a048d6507f242aa309c61324a54c866858b7e997f0bbc65f531ba8822cc298ac73907814c062d1841b08094bb6a508387070a178c5f052eba3321e02972c5a50cf14b8e245848509f14b762608d22a5a30d5468452c9aa764a8a8fcc0fd23f13e7e01c8f9ea58700dc01d8e22a57723c457c83b116194ace313861d0b8104762058405023a2f2a952c62f0c5215dc35452a3981a0e5a886d10d27e14a5e20d83968ab7157406d80890a0a156a943c7e1072d068624681a0a50b128ca134c5997fa491cace8c591d4929de1d88a769057278441589cea4fb1aa41d74b7580722dd283cd07f07f641e22fac1a701fa10f42fa527b831632b293bd0f7297a0af28d2c015234949d67ef82591d81434e3b890d325e5217e324885e800f1274003474383f61d0a06ec57501b949b6254937ea40302b406a45d78f86175a8cfc573233d31b62b58c6c8bbf0ec4900433386aa0cca0a5c5df0295493e115808ca48b106c1c684850712008c24383d28adb07642b64bb9835a2ee2188c1a9062110ae0d3842a88f700cc23d4d578a0a355a676cced23451a8618686a0a48716bca0f4679a8f219e291fc3ad283148ee87f81e928d134b61f58d2c98e3303422f857719ae02a25fecbfd18e13b7676e8ed507ba40d23f0c7e107213536115808d1a9934b61f88d2c9dbb0f641f98edca45340cc76d83fd20a93bae7758390a0ef500484e4d6b9ad6071c14c41158aba0452626c3e3189a41da904c01b22791e36a3c878ca40f1f5c204520394de2bb48ebc5d32799475607681a2a38f196493291048c33139c32488150c3146d610684089a9b16146a64c45a36a31148e383dea38318d440951b98b46339a5bfcb7f078146a63cb846ca33f0b04127519d84ae0ab28cac8392279464627780a8a31b0b0413387d8a2ff107422a51778f9e49ca8b8d4192a112e560d980d100e601d45ca51678366035267ec62719f920861778820a2c702243d7515b8a5214ac653480b90163ec236ac6d50ec145063af87010ee64aa46d0513b973a2d940fa8c28a25f456c6ed47b3806e1eca67ac04119e944a6294852b0982209a88bc1d903da15b65ce856ca22b4be41cb5109a756162c8e850f3a8321324a31834c980734ec1fa8c02a1df0bbc2d2881719024a7c2fe858b0b0a328a875c555223a444a86ec6490aa216dc42f42bd857a2ffa86dc0930051431608690c4a1a3127c3344245848a092c15550c9836e03525fcc33f06822fe2861c193012a08da860ccdb08b142fe1e8878099f733ec5c8509d85de08dc01481a301da0a8283acde520b607ec7ab502588c204225dac62317693f160ed91c496132c2421c89569f67069c09b842a97531f3c2c84a59936229644fa4b9b97522e6c7d2c03f1c693e7e01e8e188a83010c2a04f779f4a3d340fb90389ebf4b6471a4f498a5e547a7a0c459072d3cae17681a29e53170413a8cb29e4f189431b85549e3f187c9d44f1d807e12f40fb8ba89e2b0a34159466983f219a2788ce1d07ea395277fc483091a1642775c38b08460e5a774c093029e0e2a76fd27505691d5625781f5282d0ede1cd83b70eaa4cba1dad1b907693b4610682370b613b2e7d890452096141e283808f07364cc468f4eb182563a6a52cc1db14b13aa69ae93ae9c830bbc05485ad0ade520a2adc30b0ab538ee0fa8e469c5f0e6c9ce8755076d3836ad3834722d24b2a6b8cbff2b4e468a2d8c4c70b6135ae2d6829c9ad316b41504d5b87fe0f026a6c50d015112561b9850c879312541e492e48bc317942f08be89a931dec89b4d419332174c4f24d3f895612bca728f8e984b0b142f08c249a5b2ff478a40a381460f02079c26704e603ca693cb37073a2ae2691c62f0c421712688c4c92b4930c617683c108ce30c2685c633033a102a67ec50d0ff933de2f082c499cb189c6724cf18f1e1702675c633033a53420f9d1d70b8616940f94ce58a1a16b266dc5e72835335e1c8839706ee1162092c01b0249334e3eb919899930dd435b4cc7907207aa60ac5ff1829330ea1f83cc997f16b41e04cbd854a13042e14cb7921a03ec4c2425d9eba3cfc12e8e94995b0a7c1508ca984ce0ad2653cf45196613041554beb9eb62fac7714ca38c861f2a635c56d03e131a614783c098c306ec159828d03453176891828098b30fe41fe8f88989b0fe41ef4c4587be0ff48da4c318bc202a25bfcb7f0b5602a2615c019104d30962f280a8983f0bc440d914e983718d48cc4c158c0a0f02606c45f19c60e42603cc0707f20fec81e4c07a06e0ff482f4c0187ee3b7a5fec3f307ea0fbc83d45ad8b5a16a40544bf9901a053c2184bf38a160f025f8d0cd0b8d2fae12c901897c316d42dd83c0824b008c0924bdf8c7205bc0b48bb497b715cc2f44bd589a635025e3d07508ad2f06313861d0b852eee1e38458976b)))) (q (q (ReplayFast.packedGroup 6 0x116c0a7809526022ed21bfd07104b64072131ceaf1e0a07dc74d41a5965e151c555416580b215041aa842507f216ec1bf8271234a46ec0b28ccf059a0b6c9f382ab034a0ce4921812321ee2ffc1058a2f03de085c9f9839725da4aec409840f04c60fac1f78ee684c74004869908e834b0d5421283f90b760dfc0b282db0556469416693e7199e01642da85410bd208b4a128be10f9e45d49c983ad17e61004580416586fe10941fc816504ea0aac8d285b50af20d541978067067243dc2b483d5034a4d3c2c5853717c106962dd8a2f21ee15a413a85b50af20b841e98cdb224a179c1178287043650f40dd956b088210d40d2810104c61b6436b87210de231d44678a9719322a3a1eac33905560164138808d06aa1504033822d28320af492180bf2a9643bc117943d03764a5cae08435034a040413186d90dae1a6434886f118ea233c54d89a112764a3c0be9212834b28c45068927117a289c31f933305c649bc9c68bb882cb0fe413a82ab00b20dfc8dd91a504e210942dd85b50af215041aa8caf0bd208b4105942517c21f3c2e6934f058646341709175224a2fd48a7939307aa08741d681d9051a47bc0d18435034a1514363855902ca337c78083d91dcd059663a93cd0dea1a6451d896f020613fc0b28f0509b6277a0b2c10309fe059475f8ecd1e02222485e45599042285c50989231436337c2ac45458a8a1b1c59e8cdf155a150c78683d91dd92cf60338c75279a1bc437a86bb0d3228ec2a181ff123613fc4ef4a3b92f213fc59e45458d8e208450b8a131246286c2a28fb290434f3451d45e998161552200c39708024d0c2f4440187224d6c1cb437f884a0fe402c80d101a601d420082ab06fe048c87b8c37034618d40a7939e86ff088402c83f901a2034c4108401055650fc21280750b6a0d542a094190542064c08d837f21892c3654a81af23ea04b21bfc19304560b7c16694192a761fa49f590c3161a11541bf842127412c362da85bb17e64d6c90f94b1275217a45f048218442100415584252a7601d406980d107f216d402c94191042072414493bb27d520862a0882110cf0e5c58048218c0e12de86082e0880309d41fcc42506aa150402c80672756100415592c30b4a20848dd822d096e0b341fc8339024643dc87c82a1042e4fcc1cb92bb1a722d1a1fcc355084a4eac410822d096e0b3402c91bb1e8a100415585a525861504433828d050e085c9f9839717fa0fe46378b0d1a7228a2586c5431619219e11691a510060a84129848d229e087225bc05910420d5421293ab045a46ec7a292b308020aac65185a52586150417084b7050e336c66b833921ee0eec665869f1a72349c1f5886699af0b8466d82170376506a665c92f147a28541ce8a48896f08b41aa854100ce0874a3e80bd096e42fc87b8ced0a1a338c66b8b472576548c6654d2792e6349c5a0486790ce0ec4593896315420e7458e486791aa240448388671141208603a80d301a210941aa92b31e8a10041558ca30b4a150402c822128322084a04943d05c24d8ca1fc1c905122e529b1c07501a603442d282a1023645543c08c1b26c6125c861543da8fa50d614482bf03455026069840100ea03444024401884a0d547a293ab0a82016412b82a50b3610048dd822d05ba0b6c10e818d2a8250d43c04401884a54ec06980d104ae150416e827305b65024a1e81a308021e02a1ec193186650d66068c58a813150421282db05ba54eca04542d8c6a1e02a04c2730f024b245804779804604943bc9336a777008c9dd81a2989b31347b54e7387b639ca626c3db1ec52d1e19788bd141a28b45a38a290672289a212cc4d084a280ca0484410c1a187c110941901a603442a082b5186a09cc76f941b8fb61e02a04cc4d084a183430f82212832280c03a80d1056a0acc2a08c3504e63b7c656811b139201b48618f89a6c61e02212cc4d28360d5402c8077237646941168541056a095c1598c3505b60b74165942d17aa0a340f782171f120e441cb84411a02068c23784250f013e2625b9435096e0234a048bfd07e20fac7c45435811a491c5fe940989aa117440683c108de068c20f842314cd3136626822128114d6e1bc837126b53136a0d8355189a0ad41598059045a50b61338bff284a08740cd92cb229d509629c94b0989b0ad42a08059038e2f54a0c84d503de088410b8271234a30d416d82dd059612dc6308653189a054a834cf1f1959120683890691fe61204773541fa1d60e42a0dd41b08ee062c15a82b306aa099c11194191e3e0a8220ac13708290cee19d837301514a5e87b94bd252e0e42a0dc22328130ad4159826727fb0af459853f382e605b40d153ed8c1a2cc29f5c5a521394f86406842ea7bf18cc31285c094cf299ca0c53d78c5e33928edc48323b54f4e129948b0fb1475607491d4a79f10041ac4c4d901a0f0226bc52b09ad3116831825b202d0f7e62283df07f63132590c64b16414f2615a82ab0c963dce2d285c09e7b3dcc79e53c582b64a129e1cee11eb2096480b53bb854205349f353b997e60e0a8dec5fd0b313cae8de84911789219e09b886681db52bc2b580ed01d23cac127438997e60e229dad19305c1494ea5f9252a0f31424285846d15ad0fe6a0483f920f14ece00c8458a5a3171c69192d0a76316649d4d48b0f9d2fce2848bf2a743) (ReplayFast.packedGroup 6 0x188a0d2c16505561694013807f01a60344115952f072e069411e844719021eb41e98780834b0e5c65293f30246506a0b2c2dd004e0b6c67a807f2a76095c0b2928308be31620b2c02700fe54ec15282db19ea501ca938165034a150411ed2c90f0106962d181d728ba010c964416580fe034c068952f176a04bca518aed15560bd437a8699242625320a4ca190701049694592a2804f009c0b28125186a08ac04685bd0b6a16ec1ac8043096a01dc2aa91d122b615aca004125804e30d401381650b7a0d6425a85b5024a01d403980d301a209d41558537084a42740a491b10e09052601385bb0b6a04941fc8275055654ec29b807501a2034c2128073213a4eec8618bf3051205948d185bd06b212d411e93a92496146c1ac8023096a01d40608067021a166419682df0bd6528c4ea81a502920fbc13141a5965e2aac90686f10d7628e40d28543040249d40e581cd24ce38a412c8e5a834b06941ea848107de3a8a240c1f71d6a09647d0442584ea16ec03980d301a253f499d828d0bfa2e5416181a287f30884092c02702ca08b461a85bd0b6a0d6402184b500ee04942c4856b2655049603b8057234a02d40468498804f049415a887b004e469409282ab056a08b4212864b2a82062c96184f106ae50440b291a3011a169485f878105420fe41e74425804e08b409282b509024be42124481824a009c0b2822d257a0ad415591a304e202341ac84f109d616fc2a2907909024e1c5b58be9072e4a2c22383f90f96151ea4082e08a8b0e445804425a34a10921fcc057043207a4406933a824b059409283f923460aca214c3fd1f010fe60928257004e09c404681650b46075c395945d2ade08b402080430316066c9e7851904164af4aa082dd05b60874951926b085104961fc87b70aa60d5c09280270db246142a290f10316151c1598b43234a4baa3dbc3f9024a009c0b282b306b2010c03b805704e2023411b90688ef3155488e94a08db3088c1fc4547a34e03fc94443f9824a009c0b283f909b20d5c56b81a1045a4af42a388f515f62c0c9ea8a908a8f4694138928b234e4baa1fcc027045a049415991a504e202341fc804300ee08dc05a80570566151c116469187b60fd474e45e98bd2429c1ee8f188bd30f6c1fa8f0c8a8f099c92c4545824a2cc224cc66104390fe60b28358824b0b140928165004e0a942a2822d0932192c2db84eb257a09c4278931506ae13641058ccf04ae469c58183f90a8e156646783b1151d151e47693d515e91266aa0818d0c963d149598499043915160928b0089030e1c2429079068510a695d83f988524cc2092c2a5004e09c40468165024a5504325956b031a0b1411692bd07f21f8497c831d19e1049616e8267024910a69238480824b009c09282c5234a08b41cb92f9084b010c03b80b51e8a015c10e44019682241c1d88b2687ab42a47c381f71f9d049609282c589e64eaa092c165004e09cc046822d05960b6c0dd812500860e441ac8f4109e213ac2db842118e104968d2827100ee02d440e805702a6087420f812481ff01040b8816b1039009e0b280ff0556468c07f82b52a76009c5804149a1323f0c0fb8f7a804f08ac06880d300e601d401380ff056a0aac29b85a502ca0524162864319021e2c5f984f109d61f0c5f4846b29fa536c9f585770442008c8d893d2858b03440698075100a01cc1708b951102046c1c68f88829350d40a482c50492436a07fc16501fe0acc8d180ff160a09cc01380d301a20f545018441071a506a1eac0ff166105262f092b2824b18843178f2906ae1e0207fd53b05b60b741398257004e01d40688165024a168c0eb956f077603fc684844b1e520d5c0a48c1918b105268d894cb072e083421a806d0fba1fdc3db88330fd903fe09282db05ba088415280ff02ca55bc08980d301a2075c31a953b25de009c03a80730456019c4e28b0d00da0f540a483ef07ea543a0a4d079080103fe013822102ca0494ab7811303ae168ca9d82db05ba0b2c152825700ea338c1cb92f90fd251741bc94a300ce03fc559894114d610e48fc40ff80ce0bd4378868f01fe0fbc09640ff8de21a3c9778067025a0fd407f8b4b215653e47e84125854a09cc133807500e6034c0688165084a049468485310c5e18843148f2917d20d5c2bb877910890496a9d82db054a088416e8273004e08ac0a4812516010526317862129c23ca2092d53b084a4bbc013807500e6034c06881650852064c092948f0c6a052427884eb16d611b20a4c35925660e3421781488853068c0498429029e00a4236863506b20e340a4c9d51e1625a48e6950e804f03440b283ab004e0ad415585370b4a01d406980d1045608848618149190246143e1846d291640b229bc1c7039201b48ec414980ea01cc06980d121862e540d182e1029213fe6798028804f0b6c01344db8542187c9f6402782ca009c16e82b301a201d406991a31662183431d84db2186068c09782b323462abc17b86f50d3225b49098b3489b701b43fa402785b654ec068807509b6064c04a80270fd20832013c4db032654ec15280d101a62ed4013863516020e441c992f9063a3d14959850d086633c4321845889b70594ab780d101a6068c03980752a762c041c982dd08b2053c212c06d0fd5100627585bf17d214ec3eb43f98916468430543d58052)) (q (ReplayFast.packedGroup 6 0x16c429e825721623c343eec4a926d643f22d8cce50fb90ffe1ff8b05017e193c2a890f1031e0a64259820907fe16c479e818d075e11c41158441071a2b8453184e911f23e1c7d087ed1162153cab092e1019239ba7d0cdeb1b123e261f48de29f0f08ac046827b0ade02a428082570a7a25b49b68f0d8d223d724b6c2570fda25b44038da110b6377a696cda11bd6097c6c4496d84ae201ca7780c91e1a36822d8ca1916090ffe05f864f08e20a64259820921e2062c8b9855104560234203840b07fe16c422e841b19f916c63278551096643c40c5840b08e208ac04685b087ff43c40c78a1907fd16c61c68cfc87ff2134382801510250a6611182990a6e50641ad8ae0853302fc14c8a190bd614f469689c8853302fc32790f1031e062c23885511e7a0ffc3c090bf0fae2bdc14c85b10e1d0ffe05f864f21e2062c688847122e625b422e822b0aa2063c79e808d159a13bc1ad880d0e1e0ffc563496d817e193c2a890f1031e3cf4238844112da2b1c531c7d7079925b605f864f0aa243c40c78f3d12da1e0453184ef1375298e2a880bf0c9e43c40c787d703163444115808d09f602a41ad8a63072125b605f864f21e215440c78f3d12da44ba7a0cbfb158d3cf63e783809e1b2b9c6ef4ad1a01e3d3412d903c9067468c41940bf817e2b445644ba9ab3229646d94ad1817e2bac5688add2ade06741a6c4e709da15442a9822b011a0d347864ad18aa202fc1118ba910ce2bac78a941915a226da78ac4e7045602342d1805d10292b4629e912f1a5a17ac89d84e709da15442a9822b011a171438787cf183a203412b8021248e0f647aa486389522b440e9434daade067424884e70aa608ac04685a32ade51041a68bf30326218a5d4cf150aa6154405f8ba9044612cc86c8011126626dc25990d9002a139c115808d227653bca8b88071e7a36847a085450b8a4eb42d18cd31bc53d06254822b011a14f412b86190a024dac8f54f3d8192238a1a6c5a303ae510420e870e80bb0d340c0805d06e61ada78ac0bf15d52ea605f89b7017e2bac78a84e709da15442a982230456023489d85451aaa2ea278ac2230aa6154405f8aeb0722139c115808d0c32142c5d4c7cb03da44ec897846912d92e1eaa881808fbb13a4115808d09de1b247208c310fb923e68298de91cda412c82280c911f102fe05f852589e62c3a05fc4f3017e278a077c5050a4902fe5d484f304462cc429b8f1509e62cc418f835109d213bc2a885530452088c115808d0a7a44eca8b8f0d0922349c1c9837306ee0dec40388bf041a2e1c010801d01de42c405f81a303760554982867d103e1d84794c4a922053c561c684f316620d4427484ef0aa2154c115808d22763c34248850d19fa203498d4f0d81521ff43eb840497532ea427989e29753088c1ad94190a7a2ea42f58d2daa2e44bc28a84a722812ea6111835b28322ea429e9517100e44bca728c470dfe1d748818d279e623e4c0fa8dc0975313cc27785510aa644ec5d44839803a20e267ac27922f933c66f08cd782563b6a36cc2790db211a260dc56d2329100e2018c1a999710145824c71836e5452586d5a7161931b63278a2e8fef1fdc8094c59808a1f2260fccb30e59306625a8c5e97fb189c2cf8d4c97eb14145024065868201925cacb951ae92ee61c89389072d2e5673581fb1c6914ee1e0877b0a751fb63f683db1f5607d47aa4b6ba3a6307c3054b47875e02ec4994b419fd245ac7334b3d92da3b541fa903c964f12cc8df4b0da8660d1c8b484d1053d2bd629c80bd04392acea8489e294c70ffc5f94a3b81923682518c409166120e600d815310710c860088320942716b414d496f8942129c830496d87e20fcc7724927a8320d82491c4b109ed22268d187b6910339ac6ba81f91c8521e6a0c835a90cf0114ab44851a96604240718432908b0c7c0234833a842102a410d0511bc207ec7a947f7a0aa096c7a947f59bd61fb68998f5c8fc320e449947dd9266007453147b78b365084ab745458b7216cc2a246d98ace17ec60e45f9a46617de87b859b080a101c26994208a8b11ac3e78c1c8a6f1f7c0f5941903da0484ad244999bca17c46f44481a3aa094a213c6a90751109695e822c804f009c17782ab04ea009c17782b3084e030401382ef0556095c15993df25f21092213c63305e201fc690822c884b077c923842509563152212c1df248e2e5c5ba8c22862b0c5479e825904be3f821fcd0b307f20fbc42843f9a16621e42fc438fa5aa4ed2135cd2d17f908f609192c503460f4c20f8427071d05961cb8391084221ba013c165047a0acc013826b00864fe41fc426b82ca08f4159802704d60fe65ff8ae084d70594013807f0442034c068940728323c54a8f9135034634242458eeb159908f60b28ca8834b409c12c8f7c82cb059401392ff004e54bc03f80d101a605940d2953b044208f4155826b05560af458043d5a2aa0a82135c07f04d6088415e8579072e10d43039203155509ae03f8221057a0b3466d93e510cd08f613a8164834b09ac636943527cd0596013807f01a60344a9794072a4e05940d2882902d217da0d2c1650556009c03f822101a603440d290f70246490c06e943703450696013807f2a76059415585a5047a0694580423d80fe034c068952f280e549c021832b00524fe483b8487281e) (q (ReplayFast.packedGroup 6 0x122427c43e79d663f2c1f38fb68b0316048188f8f04b23c6a69fcd3f22b125d68e68974876f150c1db5331896a321242dcf591cd6418442d90488f3f120c3cf532b9b764c96404935d1b6131a610c8c68a643382c6d3825b1ba53e36919821d15ea52921c7c38f19dd3e2e256911a893f127c7c584a51f19127e251849f093a3e3a98dc9a906ce26625a9cb531ead14fe29f943a986306bc0d688d4980330c46004879a30a21e298ac55317e538ee6bc8e3b1c7142ce33d916c98bb468c62e48778672109a43ac8d510ee2ae2412d0b310e910b6412842c820f05a40834c0b8c5e2ffc150811f18150a0687c8280a1833904860932099cb33944f24c0987e60f64604531184ea16f48ee5301841a55ba976c52f29fd29ee16b87f894ef29dc53d52e58b122fa274ec3d91d394b2677f8c5f1a254b0e159805c988f1e941ad4c419882311a95fc62908614a8e32585c88c130874304883aa52f292421b8a3ca51342147028f7b0bb2426265ed30f19794636279836297fb0a9497245ab8c3a463219fc5ab067d215e3258bfc8fe7023411588568c23023411587f2840b184410244f58ad613d21e4c487079133f63178cfc997b169465e523ba47650ca8c6c6292319492e9138cc892cb0ec44b25227867a02da106c193033608328c4c089260a4624103521f9af207ec7405207a16e40f2901cf53248e40ca14ec3ff053947ee1f8950c879b52f41e683d317fe085c31a51f9891a16a4a4151d99eba4b9c81e4e418c3e3902620c039188145c68b8835ea3870d641b18059237545a60228362867f0cfc202514ba29e474c10e5141962a0ec457e45598ab22a5a7c1c64105f655f4378818326491a463488f8307ba3a92899c217054102ee1d69419017544a635486b69d0f3a1c20250fba1f600d401d8e38a1f73a6c01b8e26a1df04ac6ce4b0b88722c2a841ce031ef2420c2ec9096a1b7039c45f50d3857e0b82862c16f02d2188a861c61f28813ba60ca83af1dd143062b88404816f02dc1d7437f86fe3d8285ece7f1ef64a6480050b385da0932664c029016e3322161c2e105da0b0a0e8c55d04b60742631c4cd2621074663181d0a15700540209336a153191c8fd42ff85fe194a853c83922790b0e0d182c30781241e0649428830b06141274901920e10dc48050a5879a1e026adc7d71ab5427665682b2a11f0634aa0507b806600f46c0507782d60c82839c287267d02ee1d583a9017653fa834c82f021a08dc07282a09fab50641504e159c2a07d47ea4dbd83f607dc6de4d8383ee360a43bc3b115411d2e291874a816f02dc43b50459c163e1e0fa8fc892fb089c15a467f8a4614844be4171835a19fa0a5c14b049905ae0b8816b034520be009882e9b6b36d40fb8df29ab7008420e8d5b1f0d3f467b08fb503ea37ba106c09504193efe0fa8dc29bfb37f40fa8fbe9f9f12b463190fc9f6703245aa4fab897a15927d0c3b1154d3e1e3eb919a8f6b489c7c345ad8b5a1ed22a4c54924192dfe30f8b7e9f0f41cc83d83d921493cf613493c692eb25d421b89709e5b3dac6fb81f51f752dfe313862f16fd1db66d78f8d03f23cb22a4c76d0a913c568f880269e1b0aa40134973807238e2450c97311420ec44b14e418c4e18bc3198b7e8a274af42cd8af48a0f141c2894d13901a10ca672c43d122932464e5843d12192c466898b1098574afc8a580a8980f2f8c2f394bc91f323e45c24c0181ca1f625fec5a30b912ea600a8cd2947715ac724434990060c5a1a3c347069225b6245939491f316c45ae48b1a3322b1a3f6c22b011a14a42958c2a8c3308ac04691290e5916c628287dc8a17301c76a8c011dc9141e87d831a87ff066c86141499e9e3cc47a98f210a0e3d4205fd0391bb607ec7a6405d80ba052411183ff0a6e02fc57043ff8c9232cc8c387cb222d0d36111941884ab09545f18c908293017460f805d06c654244dd40bf86c601761ff80bf0292193c878818f031a11c42a884f309ce13b4115886721b2316c8588015071a110402e88130d6e0d3447c850b17fa4b4a285c4e709da08ac046853d0a8a546412b87dd1eaa0f7474a43ff8292139c05f864f04560234111855121e2062c1ff913d0d9200742d287cb04fe4b4c42f857304de094a1ffc0bf0c9e43c40c58223029213cc11583171752052405f864f21e211c40c7855104560234220834d14c61f4c3e784690d86142c1c8405d8c9e11c4220834d21e2063c2a884e709da13cc115808d00ba3c5430c854525a50d3632790f1031e06340c5855109da13cc115808d0b4631dc1a6829917e61adcab34149817e193c11582230aa243c42389173031606340c7814901020ffc2598209008a47b41d78109065a52cc50c801d080e3cf449988f904ae14f44b6951926da3d741ed8f5487ff02fc32791730292020412b82230a7a0ffc2d88537160916c64e4912f2a2e53bc40384a7248e28ec39443ff817e193c2a890f1031e286479e847108820ffc53187d287ff02fc327855121e2063c50c8f3d08e211040a485b1090e0ffa2d8c0bf0c9e43c40c58551031e286479e8471088208ac0a4808d053212441ffc0210fa50a6668880a90ffa481a0a4c551017e193c878818d053208241d784710966063c111822b011a0ffc2658537227a1b248e18011003a3904382832d19a61404248814911f2) (ReplayFast.packedGroup 6 0x22c44986750cf6195435580f6983b032472f4345a062351c6ec8e5f188e40bc60e8fe104163d2c8b582570689311e7a58d471bb230745cf86a3206243846238e5e9a8f406c60e8d0b843e009a652c6bd24b53076652902f1a1630748184d0ba036329481790311a16397a369c4a303f61b4c5cf4d0b9e963f842828281140a07ec6ec4cf389461b4ca114ca59cbe46146ec8345194a40c266ac2a504fd329612b8f4b23d640ac355867b230a37648b68fe0868b32941a2901a994b40c41058fe11fa640aa1a2c3451e9640c42548ca505fa08b47f0853d22064d1c8154ccb8cf6443a1a2c1c704420d144994ca581123f821a2c01d00220d140d9812b21ce3b4a337c0c922da19bcad84ca1a2a6002423d4c478416496c7f04c1d8a8640aa604c0c90cd12f2e97c901e89bf127426f924d22052ed687c8bfe975750cca0c8baa9123129c6204887844624ca42cd441214920a625987a08573122c242927905711ff658692c48a7700dc98b936e8a634c14932937e892746643da4105820a011a247c48f07e63a72247cf6307ba3a5a230c5430a0d0e0689192d5255d0c961a18324821f0e040874447910e2332211c41d2381101e115807e821f0ce4225810f075d100eab7818b2a810e0619c83798c4218bca184345804a20fa12acc4706c5009601283551e2a00941aa93a506660d1403e8041045654fc25892f91679009601280d304aa5504580802501a60954aa0840307022b2412a85b90b46342c0128d4706f1100e12a956f0226100c12b8c5d0b464be414080251a8e034caa084d900ce34fc3a8864d138a2b248ac939f152a01d417a945d0de2020c34786bb025a05e4100825f1051100e140802501a60954aa092f909b2019c06089c5044e4e7c54a82f50de21aec2038200870714d41d74255804a2c3c115825509ee06840688acf01a613f403a8ad7004a131c93e847307062c1410691b284ab08ac27e8075159e0094211825528ba2c1212ac02504562b5c1138027159e13f403a807301a612c421180d108062c3c239860d0c4234241c1861d000606840118cf3160a042422e91a304aa053c3f543838706106c66544238c3e18345874403804a2d5c58743818ad2075c580437980ea2fa45f99300823b51e414d856b015103b65f9853a81d73fa47338089091d009697c8391023a0de42118073004a01d423092f9045603ac07681a115ae0e2c011885908060e043c04407a48e101a201d24916610a0617e802681db03ac08e8379004a108c88a828101da034c068822b2a8213c4275840300460dec0498be90f1e4ecc0d18bb509e211643ed8c150f8615dc14484888807034c08e8379084601cc012807501da118497c80d1222621bc0148469285903ae08e83790846445414080ed01a6100caa080ea804b124c012838a81d713c4ab781d701d62f2c2d191a30456116460a82dd18ca1222211c22b19a9100e08e83790456068456b838b00460f4c2014407994240ea201c22b15ae2b3c23092f9080a1ff4258878086f34454201844706f2106c0eb840708461012223d2f90721100e97c8391044e100a211c22b09fa06845678530880708ac08e837701a60884a92911508820a0401380ed0846188c1bc8403088e11840688b3113aa11a403687eb23aa00a403a8adc8fd709ec3d1453180ea3b42201d11525f210841c84281844e1184076811d25f2034c068802705b63294115822105be0b341cb93f3183a0a0429884030f0114c6a2087db1db90a0669f81550182124494580830fd60a04298869f194114c64148c4107fa3882140c281217d1226691947681db118497c80d301a20bac31280270c1a03b416d848881db0bac01392f903be0bbc6148bef1f96491c07693568913342c59881df0c6635441cb8c0d1811118697c846105d618940138d0b0c1a2cc4244889088c3034c06884610a62010416d810899ab501c971838a99433d3473091631fc520a66208e6e8fd740ec1f890648a634be406980d10a621fac4148bdf82ea0e5a3f5c2ef05da4bd40ef92ab19aa30a4650825b248d14c697c8489a5420e5a08ed2f901a6034411592bd075e52b4a6591b1230a18bc3108637098a14c4244807500e61834764878d25a212c4a3b87eb023a20a497b8adb17bd1fae3f484c0823b18bc7cf802900da0e5c08e87ea9f3f18dc31a8edc9acb35947cf52d181a20ebc31780750c42183411592d1159e51745984ec9844e009a244cf1509112d9e7649332891303441d7822b291a12c4244804125f21eb4a978397295a2f145634489a5f203441d783970456523425887ad2a5e13f42448637236252b403e8055178a41dc5b38f15116133263548cc8a73f06bc54a4b678b462d9a58ccb192a7942ee85d903707b2415a73bcacb11ba0ec45624e73851e07b258dcb1b1ce639da9cac55d1f9d02ae56a80ab13ed33a630f8ce8a71b4f5c1505389809a56c2532ca6517fd486e266921aa6db36ac0958ea0899b1334a7646698a8619a29b5c5a319014d8e0d09272983b477460e85b927514d6e3e19578a6871164427845ea67f2e745c5878318a939ce58d8e72a66f171c6738598a3f730742fd8468989b47ec62651cd97fe4b2c1a7460587b637c224fc4a9093d0bfe30282fea2b3403c81e8f4d04b628aa7e5cbef07fa3352247d0531cce1ebc7a94489891e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc4257803f1df24af48c2831b221a3ada0c2d2f91de24e9477c84af007e0c6c37d87030dfe195c33e875d1e36061475b93f11e363bc42578f091c5a3b1488183b100e5061697c8ef1007e12bc18d86fb21c246141058ec524b638b20a5c45f08b20e3489181852482052a609c0c9282d30460c790f119d52fae06490d09797304c7c24ba5a4662bd4aad8f8c96f307149a54b63a3a60a6a5afd0531d963fb21f2c3e5240e417a1f2cb5f20ae0f9481b4b5fa16e0f8481a4a13a37e2b5c5094b538c92171259fcc931ab9202e20794bc8f9331741e847b9886a3c5c4ee4107a20a022c98340e381c6041a3d9cdeb04b637422dec26d0b790ede7df8f9480073b240014075829e0f4a039c0372671000e001802500e63ec4736906105623d6a039c0750a8201cc00180250f920edc80990171f3a40443ea8f3e876f1f2406087b9038a030442d830b101602241db8faf1e42150c24e84bb0f6600dc075823526b90ede044830b00a20edc7ac80370f5e2214119935c876f0edc003485ba0863e9c7a78543093a12f40fb93352a79202e7c98feb1e621f560fb93908f733ea48289041093a01447a995370f7200dca148fab2a7a022caa393268f93399c7318e6b093a150c72183b72206393a1dbc7d50eb101d6001802500ea39ac7338e6d1c8639842a187c881d714148859102810747847ac40758006009406080750fd6202c1db4075818202247f48feb1fc63fb425085430e5101ce00180d301a201cc03a802501820724075854110b6020c01491d5174a022463f485b876e202c3f58e6b1cce150c736480ba06640ec2a190388fd725bc94943b7995e0edc7358e431cc21f2678e8e34876f4a4c7bb83b68f733d4ca9b84ff806e4c34a9e43b7a0723d34a698fe2856300dc0fb916081d7000c01280c101d63d4ca9b8e6720a2534c7f440eb8392000c06980d100e601d401280c101d6095c15883b70b263d7c8ea8029010613fc33c8feb1f5e410c7ac90610386141418584c3039a072c5bc809d056e19d494682528cf3150c40544ff84ae08ac62e8b02876f08ac06089c7076e150c33c8e6d006e13fa158c02500ea01cc06880d3000603ac12b80c106b2438c15883b70f72398c7278b5f1cd91ee633c819109fd19e67988f5b16be3d3a27fc4a328523fb49b48fe4876f3fac7358f5929ba4182158d0e318ba072406085931ebe47540c8802901060ac404e80950cea19f41c686570ec211cc1db8faf223e410a1dbc22b076e07dc61c8fb0876f3cc40038f5a85630724a4f80932856121c15840eb818200940018075039201cc06880d309fe47540148083076e03ac136810c89ff2e746148ccd174a54d463f43b7a0c239b43d98f5a81d703ac73587af1eb103ae2a183b701d6398a1dbc1910f660274798867d0ec2001a075cf5f1c6a33cc710400381a603440398075004a0304978822125de44d4a0c84d30006095c33c808309fe213c42d80eb183a1ecc7318e4f1cda0edc73244ff80060b6c06980d125e201d427f902504f513fe00182dd044244d43dc8efe8007034c110913509a61234245941925de1ee403994fd25e2071c068807509fe0a74774800323b617f43018c1a8007034c11092ef226a122c03a807301a24bc424684ff283253f40e384d3053a3ba459f8b53044e034c068860d000618743e487ea96a7034c11092ef226a01d403980d125e2123427f90ff0f722cc259fc0d304424bbc89a84d300ea01cc06892f1091a13fca7e87b9004a0b7c60a87c9215208ac2a78b3f17d64f0c2a187f689ff071c8ea884f09fe1202427c1c723aa0a4c5b180288f7301d411091350906071c03980d301a24bbc3dc8029010638bc2d294191796304401280c119ce4cdc1a182db109e4d0c4ba8b529c5f12341109134983b3d6c71a8f4f1ea2150c7174bcb84424bbc89a8483091a169412b8025266d2ea60d3948696ff090c8fc420780120124103820b2279189e313861f0ada39ca412c61f0516209241fcfd703ea3e3a1b7d18719664cea050d1eb0d5619ec35190e5006e140c045836f244a028420793e28eaf2ea4382466b96fe10122dec0e5039220fc0b7871685630ffc9eb829e83c73cdc60e8dc503c63e5c2de866b1fce078c7cb81fb056119ae0278031018201c433987570cd63fec25193988cd73f9c0f18bcb1f2d16f66078ff685632f2c7fd41e383c600947fd81f71ca653047f841e39b8a07d40268e9d1ff63f9c1588fff0b7a078a158c0c11f15078e018804d018207d4038866b0d5e08ac89b84b903c609f4158825729513a760fa8031009a030425e84a300e219cc3ab84e09ca700947fd81f71ff215047fb8e5327223ff260ecec91fcd2f2e11584cb226e3ffc11086c904fa0a1c7ed80251b8a3cdc729855d01822f2c60e86a30d561b3c33d80050475397e02e84fc9bb3096c9ca4bcb84be2f2a60ec4ad006243f49cb8bcb84b63af47ed82fd1e790d167a58c1d068a3e8c5e5902f097a3d2c0fb84a3205640c42a19164983b00dc72f475581921d525e5c3451f462f2c6ec804d1e9607d40188c1d00e2172c35290312a7a397a60ecbcb1bb230748154d4789660d446424bcb9796351c02083451f463d2c95486fb0cae01e488f902280f300941aa80789a8f3b4c6a38dd925f20fcc80f4d4782563b4a623c35500fd03de186803b037e) (ReplayFast.packedGroup 6 0xe345e68d2f2446345a177c2eb004e065c1778b490b262d3c12f82f08b27214c5b0825b05e32dc45c280370a8623e2177c197173a12f407b82ef05d64f7c8ce8742832f21945cb8c5501ee312c5ce8b55189e30f40168196831f063c07b8f2685a303dc2519328839f03dc5ce81f703ea2e020cbc54317d5063e0ef804326b103de37191470dc6077c33782f1116a063c07b8b49170a065c1c68b6f0b262b9a0cbc1df033a316a07bc18f033a077c3aa80f703be12cc0ce8637033e1adc0cb8ea91761065e0cf863705e21adc07b8bb70cde2e740fa819d05a103de33780f709522e740fa804d05e2032488d40f797a22e7433781f5009a063c45a82f103be03240cb838d182e03dc68d4197833a23720c7d373031e189423a86e3033a065c89d89b6832f19bc178853d031e22d40cb81770c4a11d437190b1173a18b431b82ef0c660bac43691191092095c47c81f5039e33943558bc92166323a178c66f05e20bac69a822d0a7a22d45ce86e316e207d45de953d0d4e1d7401884a9033a077c4638c5b03be0e348828d0c918f2ef4a9e86ab0cf634a464448b5833a219c0ef4755871a316a337c66f18791b8e97c81de8cdf077c0ce8b9d05de0bc497c8b971da22d5402688b5118e076c3378c228b272d3c12f8b650f3a2e2a0cec1df0c6e18940ce835106a64d7a0cec7550b260674319840b06c21b8c9ac475583be0d5c793800326e5164e312818f21e112ae1c68cf283bf12ac3aa81df17020bac0138ccc83bf2e743aa82eb0b26009c5aa81f725ce077a2c9cc290956164ca6081de8eab077c01984ab173a1d545e18cfb172e2f345eb8ba104b653e23aac1df09561d545ce81f9097a2f923aacb9d18961d54697486585d6009a255c1df095621945c88be717de44ec9734bef85e20bac012822c97cf0bbc5c34b9183be12ac2578865173a08ac5c88bd11a6a325c044875518822e14923815504ae479a5c8c86509564ddc0ef82ef1722141463e924704b631fc4368c9a9723077c29e84ab007e141a5c3c27318c912ae25581df172e00e417882eb004a08b429e8c028957077c5cb8b5518462e1c04484ab0f3630f25c3c2ef18aa21b4614486583be0bbc5c88b8717ce21b472b93730a7a3b4c6688c7f095e141488187dd0ebe19ec5f7810310c93b4e0ef8c0398463b946274be7980600949b9853d03be2e1c7698be71dcb14142834be797ce0ff464d4ed39ace0ff460b4ed19f6630f2601cb9103be3b4c76892f504ae491c7d98c029da701749ac4ed19a7e077c1f8933e9caf00948a347e1a6461f82394c25704be096c71093bd1cad19e60128f772a6e3d7c76884a1018219e43944ed1804a3d7c0608f5909363ddc5ba8fea9d9750649be4ec584da50aa75ec05727f6000c8dd4eb78c9228ba752c56b179d3a7672091b49ce733bc1c94e6582b63842729c2290569393e22c83929c5f2bdc3c04077800601da3cac30b0f2936662a985bf034133aea0c893306b900be6758e9b005e369a6b2c52304291e260ed81fe8ed703ec13241598112129c3cd83090a0a05640ab802d0f12141c3b9847b0c7a1bec06190e124b6148c2a6876b030e0364025860e99e749143828013002a3caa5bcc26f27cd0f2624883c88fd70c3c5bc45a98b5252da00fc01f0fd50dde9c0837696d3000c5b440d18c8e0342412c62f10492dde02d8b76970f0c646b24b0d8006459a2d5c62d0b5527b6001920090b7009403f4125a50e04922a2c4b10a8913d625884f4879b0bbc1e6429da8f20a723fec65d20d1141e25385068793125c1e447eb8022489a0e8c4ad03a11b662648b8686ef1b6467a423d9c6a4b9c7304211803255e20bdc0a906ee353206ec64b0f9503462ed94ba810f0114863408580062b246cc8f1501a60344110952f010a0bbc0919433161a1ff49fc80dd008608f2042ce4f04424bbc001822b044e2a1c7179527280e3c546cc8025018233cc37886ed0dba45240428043045651742ce8ae913ee44b452d4085950e33cc37691490dea06bc171817b1ebe3ddc01c88110fd6216c8b78085010e022437d81870cae046488f821113d9393e001952f1e2a2b242a08059069601f42468041072e0e445e28edc9c5f000c4db4e2d99fe43626ccc00315b933ce8fe8ae882f306bc8fa817899d700c401d8d8e966f0aa41164b15962a3df42508f60962b128c257906c92032404320863f1629240654b863d15351c1e12f907e886f17c42984207880210dc4808b1d07622cda0c2cf091d4a06146cc8cf3040e3c620c2cf1b0e0e3bc425381851e323a9401f8ceb08c1081e1038ee499e71c1c77881fb25cd32862508ca08e0f3b94103870699cf4cbc87a80728e0f38b478d8f091e32339c6cc8ea5008633cc0fb8eb700ae01f41a987071df133ce78c8f090a863a945028ceb8a0a3b12673cf1b1e3238b475281fb173e1a9432d8c1d1e11324e1148026840f339c78d81851b323a947168ec50952324c78480c922da50a4103867499cf3b1478d820b030a36647168fd31e11324e0c28c931b31081e87082b7011206146cc802d0a0a07d43d78eb704ae132c83983452832081c1198ef90616183a649d18b1e11311e98a90788e0f0cbc26c87d506c23adc001804323590cc625d8707066130e612b82b4983b128c2a18399a1d228120c2cea5004a311c0c2839925f2)) (q (ReplayFast.packedGroup 6 0x181c08586030bfa07243e582b923de0e5458243f98ad609bc30386030bfa07243a0858b0e9a1f2c2c286610efe0b3c6a98253002a43641fc477f81e243e43e4921b07a51d06137874115c209bc87b82cf21f11d361378741859e4c2239fc56b04de165a398c26f0c0e15ac0e484b5059e094c127810b002a008c2cb90cd0e620e4a39ec4b10ef613e22b6c56d22791cc630185fd0f961d8c9c34295852a134c0f88715803a1f92388c22b011a1612385d0cd002a4d4a0c7c20b08a21982043c087031d056604381588a7f021c29f42e7810e0b9a0c3c087030d199e04386668d3b021c34e4709810e1d32372c6030bfa0f02232d05f1eae096c80a4463a09e41742a1905a888b2bb421e894c887f0a1c88b43e389621f3c05443c380621b9206fc5052311021e0438d37094e0f8c1e18c05177e00e460e916f0e221bec6878731088a32ac06f843e888b34dc5df8087007245bc37d90e10786301460e8d53056e4c0c645443fa71634921f1cd2b07d6021a1e1c3f3010d05de222814701f306d40bb4087810e2efc66e8c05078603e45df8d2b02b60f8c21f4453821e255221fc43f18390f8e60e84b508ca118c229831f07c6258c3e6897112d20dc45fc929487c734ac60e84b52ad6286462f83e31a49114e23284631292253465a894a81f3301401a8c1d08ca114c1c68d0f1a6e0c340458c570e3219f4356870925fe30fc5b981bf23d654f463c957f01f201ac0074709871a343c62b87190d5a34dc60284650e121c2c4b1810323d630fa385c38d183a12d43859219067202cc1d4949d011a15a4354470b8efe3012384c46308821c2408780fd12cd1c26232846301fa2582229cc1d180a10fe866804308a50f0e16d8c05078634ac21f845382562dca21fcc1d096a11942318043263e4334918844908a62c745948b8915b50f0e0aa843f16e64be469887090e7a0f0a384cc1d0cae352c5a88cf8887f04ac6024087977e30740438cdd266246ac1a88b731a6210fc6958c3f0e1202040aa83c32b5e1d02384cc1d04ee331221fcc1d008a12d41968d371a1e2e3438c86ad173e30fa043ccf9183a33748f4843f1a62021c6a5443f983a47a497c8b7317b2021e38587090e7e1c5462b8d0f071a34ac13c83c302aa021c1eb8d2487873074231843f07ae17ac5c48d2481bf158c06f83c297b311945ec4c1d977e34f460e83ed1a55307669e8d37183a0fc466e4c1d87b634942558d0f187e11949ce87190d5a19f41ed8d25006e4e5c8f58c79180a095c0aa80869837192c3a84c179482025260ac2d7045930468af91730c9e08b2601c0890116078a337d3110c0619ba600d0b5043211b25f9cddb25ce3682178c2f10b292fbe30f885896a71eb42cf8b5297d713cc94f910897cf000c4224be580520f1c5ad4be18782176c5a34bdda6c61544178d3630c8a0bc25ebc4a92442074a141d2911e16061212ec25d050606145e8c25906890a0e12d8282978712a45e14bcd8eb21d8487086ad24b63fac6e08b9f1e612f266cb8e651af92f0e2528f5c8e5339bc3948e34977b341ca0985d91a292ede143919e976322744a983b112b12e8670d8e1903ee38a207bc0f72049213e07b884e973b03dc6234b9781ee43123abc0f70ead108e07b84228cd703dc335436f81ee0dba076c0f701d92e4607b8c58971703dc8fd4b8581ee31a25c0c0f723292dee07b8c0096e303dc8534b6f81ee41da5b2c0f71ab505ae07b816a853303dc14c4a6381ee298a5b0c0f71835151607b854496bb03dc669448181ee120207fc0f701fd20e607b8838871303dc1c44b5581ee4fca5a7c0f720f12d2607b8bf2968f03dc9dc4b3f81ee4cea47cc0f72351231e07b8c14916b03dc63040a381ee028a436c0f718d5219607b8be090a703dc663400181ee000240ec0f71039206e07b881a902f03dc40b481381ee204a402c0f710091f9607b87e48fb703dc3ed47d981ee1f623ebc0f70fad1f3e07b87ce8f0b03dc3c2477b81ee1dea387c0f70e1d15be07b856e8c7303dc31c463581ee18d2311c0f70c4511b607b846c88d703dc235446981ee11a21e0c0f70781068e07b81a290970864a8f4849a33203dca4587d68eab010438b474b80de26823a1ce3f1afe07d472546e3860a0ad2337c0f71a9217f4988466981ee4ec231bc33b225118ce1f883f3030918b629692bd168d18962f881848b27307492e953c8a63129c9a687708657129c6b142f181ee45da177c4b309920d4427c42ed89661c12175c21912650b461cd8ce683bf14b436c8d18839f00dc2548530833f01141cb419d800653220c7c2e90e9503de312863701ee4d7c0ce81df0656120c0cf8637039e4a0c1c686b72746063c31980f70c4a172460841cf81ee063c31286330b92067457586251095063e0ce81df031e073c97f8c4f172e077c0ce933116aa2f7407b8c4b093a2d545ce8c3d1da219a20e7c2d1031e4de40ef819d266203dc97f81cf17024d545a78b611692128c12c81d50d5619ec5ae81df033a4cc45a782ed05d64c140aa815b16f6181c13a82e085a3019c07b9360832f00c40fa9160831f065c0c782eb05a2009c5c542d19ace03dc6b08b9f0d4a196c5ce81f7097a465c69d418f832e0b440c780f705de21940e78b810062357459f81d305a206740ef83270d4e1d74355867b01ee077c28b85f11a9e) (q (ReplayFast.packedGroup 6 0xb5c2294be580862fc2385cb8923721c2a5eccbd9177f2efc8f484b507960d0c6784bd9977e47a45d94bbf977e011417685c6977f171c5d9c32919e10f2e62d83cb0b8d0d0e2a08342976312b425490a2974f0fcc0194b8d82563742302c6051bed180e2fe860310da2e142b64b79887a4a6a5b9c31d06b12d8e274919096a331bc77783f521010f8e2a883e292e725cc01f80371ce1135e2d084e709ad25ce4b98f60963b464c1908b5a874f02cc1d3808d0f9e11ac2cc489d913a4d046d1802d1c6d2c0e04082df17312bee241848d0b424cda4aec95d032300cc0c8803b1c692b1e684808492e312d42b5871092bb0a04858495b8a5e14ac296920929412566001915c92af09643d48dd092a724cca7f8554928f52f463b493b83620c8a49bd2d70126068a490c01510250c8e31f83231e2d241e2468487227a35a2448d4192a360eba271c4e30eb5221e9eb829c910b010c03b480b80ae01da3f2d15f004d1f5607e88a0884f0dcc21347b38fca01da3d4c26f044b15ac074859880fb07b411282ac80ef01dc03e474781020ed64b08032872b020466f803285e31654a298184852f00b424e8c0882370074acd40a380be566c08d8123052e0bc405183950a322c9c0d088b085e3017c443429781460e5402f8519099607c414b829325a609ec265805f03e2048c1788a388147028c258805f0316132c0e387b105d624cc0f885b9121a088c414954102462e9c1ff40a380be028c091959a8147017cacd805f05d60a5c258805f0336062c26581c7076a1d1c05143b58962017c1da87478b721ec21dac2970996071c1f18b49076a00ac1ff43b5852609f4178805f0a3224cc105879b076a3d6c2538f4c872b132c02f81f112660864178818b038e088c3a389230b7224341ff804506ee09e41ca887f14551d1e02f84cb1266088c0c5819b0a3207c414982970e8e06842e28ce90f52011435a82db01ed1ea602f89330a32082c178879b1eba0fc47a6479ba48e3f8c81d916b1cc11d1e02f84cb0a3207c4149812304fa3af417887471a7e1e6c8cd83b48f3722749a08f4c8e8f132c02f8933044608640708519038e12cc0228b27015200a46aa850d06f647b21dac7471e9a3d5479f83b506351d1e87e92470d46403c3d490348e131ecc6d042f18996017c0f882931266095c28c819b03160864178825d23ca2014232804507d62b42178c4cb038e151417846e182d205bc0d14615807e41ea01ec03d00764fd2307d17b0ef517be11582ee8bdb382c8458f810bb24282160c3c105821f622becdb927fe41d2298c26d2779142e9a882b4897f3eb482e8f570cda3792184cb0315f60ec447a4233814a033c8f99260827f0e4422941399cce3fa482990330112224206bc615220500ce76d8e211d2a04e477080d71b123b8c0198ed50086150476b87d51d56015c119807c8273035c6c4803325f23b5206bcee31d2a12a406b8ee1019200b403380331daa3aec9ae808922da3f4ca1482b70f5e19f410581f50ec23aac88189330d9214f400e805f164e09fc5bc813881af035c77140339dc60c6409f8d8900663a5209fce950612150c770853d248e12fc7558ebb1d2a4aa437f875d0df6195c12b81bf0612150c7708025011a129c29e83190a0a04fc93684b10bd654fc8ee8ed70b6616e468f87951db2155c5a48be900fd12fe74a9247007e009404683191096132c8c2820b1d7614c409f8ed9124611ee2dc890c8613388477180390a0e141475d42339dc608cc6c480d71c4108ce771804300060d4c76b91ad1c423aac3ea8e9481af3a54035c1fb0b2500ce76a80331d7612fc77140339daa12bc01983091c423aec771808925ce45bc923847b0df601ac870860f2606035c15b823316f23b1a25fc13f248d0aee25483c2827f3a540c284ad04ba2b1c285813f17f63b6209fc583158e202c09f4139830a12b41178d89120e02240c284ad1b121e6c76a80c9006e06fc5f681f503f63aac77089211dae0c2c0278ee30a0a443c8c59267110a19d433e857d0bda17bc09c87610e8e0aec881851f097e1b843844921869a0bba30bc2570b2a558404081848ac3160c0c242858dca476a0edc1db0ac2185c14246618b6a1b942c3858b0cc124362d98b4907c5227601c8033007e35ba300c0c909524dbc88d86ab0012332a268d0ff069e13445b145fb8bf618041e047c780de069c37886f50d1e1a1c0c38bb3251d114e4ad895708a6251c4868477037224ec0c584f3045622740d6864b0f8e4c2c4a982231242149c5f5895d0c7e0bec37691492b22158449b81d90b4a0a845908f73054a009c752918c88a7256c4ab915f12762434a9d889d00de251c229889d12b219044a98bb1106125a6a0a910692cf54cc83149639f3a07dc80b495592aa0f741f98df092c303f4080892492ab362c1ec8d9089870f3c9df8a63003a046ca7f82a083cb130c0f2494ba3a6018c5f247e580a601545b747cd8182300c04e477f83ae15a4a2045c38b862f042d291168e9b1b942ca474185fa099c96f47318a6e5422337c22b011a51b48da837507f351b4204819b1ab10e261e0880d07110ae624890c0849f00c4a74410ba2921b7c9568d6481d31cc42b5826f059e094c074801d049e0fe40e4810b0c5e53f414f828106c649cc40b866e821715ac13782cf04a6008c12790f921ee) (ReplayFast.packedGroup 6 0x20d436a9102903b02047a38032833f067c97d47ff815a305a3dcc22d126653fc41b478984ea1b9417046b99d62369a323ce9b1c4e3c14a698ebe8c370c140dd42f18bd60bc21f1c55307c518660408b830065185e1be845c8bc7193c27986190aaa0a948ad45d7876244022e7c9b3114a0ec44dc443383d6016c4484385a47643da19ec64d06790ca6326800c81ff0b2c3d14079804a09c442d835500f2457c012822d257a019c26c80ff013626fc4539127134103fe219885b06aa01e48af8025045a4af42eb81d90996015c425807701fe0e1c1c28ad70bc6192c59f40ff90b60d5403c915f004a08b495e832900ce136407f813f034e173c2ac8b5903fd03fe42d807906aa0ca40128ccf22e6292c43880ff0342248c5f745d790b60d5403c86170bae114c667917310e206848618b048c2f216c1aa807922be009411692bd24d60e1c10e908f15ad175e219885b00f2457c012822d06aa0ca40aa820b0bae095c29a45d78f360522219c7e500f3009403c92bb15920d5495e806709b227142198a61023223c42eb89fd0f121ae48a486db03b5175e4fd80a50ffd10ce564835523462c0203cc5d700ee015403c8433161d18460ca818d1039175e14085cf80820ca45d390328373428c7428f811116425204dc1ab0bae18444c481b91356026c30b89168137160c08092c10de21b5c13286ef0ede1bd434c863f087a026ca2885cf0c35185e4f0864b0bae18444c481b913564b04377876f0b064b3c90587b8837327840dc82d7122d18462eb82d305b60b2c4d5891705f2266a2ebc9e705ba185c4f382df0102245c07e8033056a0aac4f086470c220b3c4dc89d70bae561c5c292428c2f0b644f345cf8b9e28120dcc2d905a6185c4c480fb058e266c4f381b9138e22bc0d4887f086a52d4a39898f045e0a9c2d28b23043e0a6c26594828c2f262407d81550c2d271e4e382271355271e4f081ab036e192c23a89c7243a49c4220891713ce1c2c4ee4bb3aa7a2e7c84f45778b3e15da3c6c0110036079c3c64b979d7a54da5c6d4190c59217e115808d0b6e217a5c5c44108e118d60208077172e439a03ac1a30c6a01d25bdc28120c92d0e2e381aa964b12a48564b0daac64762585c31f0792530a509c6e121cd20e612e854e8e6b039495c46378c6e49f2346c4412ad517a6143919f180117267818f0726e23afa2b6cf7f248e41ba26dce150ed90cf63c785c8848320e42b64225860e009a0e4d3330e6a48ba0cec19d044208940e482bd09b507260ce8003044e08945a18a13056a0d8c18f831d06c207241208b0b067a3322112c19d00060d8c18e8a13054a169415085e9044a3dca2f4c19d0b4a0a840018363063e284c15287fd2a760c742dd8b0d0bd21a32586c6210c3a43dc676886b29791a360ce8c3700060d8c18f868d161a190c50985a5054a1ff4858953b044e030417082b7265627522f4cce101e208ac4ea8b2f1f3636ec2a185e89617284c61a819d0006089c5a183630442290418f831d06c22c2c15e82a1239a00743c2810923320a0c19693d69617089c6548a12959f303c1b04a1380060d84607950929920c5c0d549e985c2545c69382b726b916b656b85ac917709a407288251175272610b94188c0b53ac30249ad8046436a4cec6b704a915761c992bb29de44dc7cd4139a57604e20e0c55d03811e5637c8080852b179428641218c3e0a52032c12100c907060e087948847187421143c98b4e0f224c1c4f310b5093e01f824e923312d4a2c401f803a007a0bdd24f02f503ae0e180ea917707245bd488382aa494a250cacf1425118625084608dfb1bf49644831835e3e0a211c6290845207e5c592728ca3010c85540bb86e202ea311c0831eb512060c5819b090106ae0d586231062040430b89c913c619440d5c9e31392286440f81aa8c27184ca674831939228644f1481f85b6278c2a782b5020200cc8f28a4a8c470b4c2a741ab93d226b448c93330dea1a644f489ad123206ac07e843d0c2e4724311854e8e1704dc2ce4623859626722f9c8bb13051736229843d1615167644193328b0b188c03b453f8af218f426c853f0b3a170229ac45301022fc2122c24519ed10962d1872b0c92175c94f858b0b0a0f021e5c5cd0be50dbe037883081ef011407b432586de0c94327917317f10dbe78f836f002e0c9432790f10316102c582436f8456340c00b8209069a54244e44343825600ca192cb0f002f0f2c1a1832509660ca41a8836f05da47b400b8bb309e61094a648433aade2c02212d2bb0a6a10921b7c3cb06860c9416e84eb06a255aca9d864b2a82333c0468189031655bc98c84b305da117400a880d086618bc691935306de4b72219c4690f960f042cf9446864b0d0c385956b2a764a8c32588572a82333c2e39187196633fc592832508ba02343c7875703124334219801106fa3122385cbbf07960d0c12b8cb319fe2c94192872d06a61c2c06082db181e117c58884be8e1732cc95d8425ab0a2c021b7c48b1692344a1a1c4250796171c25a8343084a171c8f483cb06c21c2c40f950900c617dc1b7864b1601207e4e28ccf196e00ca212c329084a54ec25991ed006604ac515881f006609646968b8d01d23a92212cbed079613cc1a88bd9084a333c5fcd31908a62fc607e8032884b109495d4beda2be28ac98c803301f6)))) (q (q (ReplayFast.packedGroup 6 0x421a1a2c1bf005e428c705900721163a141a28d3901120c2c027943923d51776a0c802f0bba33c49cb86a30d561a9c367867b0eba0dfc41a827d0d9207ac0f6801109060d8486c437fa0523f7472c8f29267214f41bf45dd99e2176617e8267278d15ce2b982bb8576363a2b9cf9b023a04ac1e1c3f51c150dfe060868485773a6c0fa8eae84d31cb44b893aa84a7010c40541e1808201da026cff320de094c6f781e1009a3d84738930321c21a8c8f582570c69094e7388f6103c20134254930321c21a8c5cf83c323d641b47da8257023a132c819837f01ca0a1c2d581ed05fa30020f0cee704d241b41298def1ec22e7c02681e084d301347b0811d20e207849cb4253850240ca0f0c6a321c24c0c738404d9ce240cc0269071023a41b47b081e10416496c87086a3173e0a046f741e1a0e20bf408e906d1ec2009c6f781e1032e3ed20f0d071023a41b47b094190bb2419a026c2b71ec212a42ee8ee70c124074072903304d2209412992ab0ae609f41438fb505fa009c6f78fd1009a0aec0f086a304161abc95a906d0e1e1a14060911a8c1317747738f61006e12a412d90fd0d4e1d749b8906b281a40ca2eec0fd1ec24e5c01b95548b7318cc74b83f51ed509365f18cc1049916ce1368c948ac300cc1ee83f520b1157608085608a8b010419080768a670f04266843089eb18cc83883f51dcd1326319869e8963093c87e429b8fb60a0a0a2c16f100904760a2811d1dfe0a6c08e8922892f006c009807688d30d6c27e43e384f218d214dc5530aa21f3c08e84b10b22051608e82dd17b9047608e84f310b60514998855c829b333c04041458f3a051209cc0fd020224ba08ec79d023a053416b822702721b242d985b909620b641698b2b0b3219a404084f90ad2457ca3d861900663b744ea83dd06ae201ca7780c91bc5053608e85b9096208b40a6829b05be0b6c0d989590cd10a765a4839085370a6c13c811d045a009438c429b823a08b4012879d001e02041a141c593d2201a0a6c11d045a12c443984f90b661b94012879d165609e40a2c343038904e63ce85b3023a04e427584b10f52520a09cc79d09621e84724826f0f3a12c43d084f91c9216e439e84f50bba2caa08ec5b30f3a12c409c8145023a1e84401829e828b063c10c8a3a823b04e4275811d0f3a16cc3c6814500f2053414e829b21fe2ddc10c899c853b12c43d4414d8f3a04e400b814589d604742d9879d0962051418f87a9053905162758391023b082c22885b30b721e74258890d1692086408e413984161144258879f02721784234821b031e0864299853907c6460c0a2814d01021c6497c8eeb00f104e63cf82210b6616e4258813904e24be4a9f8079236e4af410f8165072211a45a4821b25163bac24b41398b7204e410c87cf2b36007400884b1267a1c6223dcd811ada36345738d9687c7082c228860b25c904e63cf879d043e12c42d9820b08a213ac23d822115ea0f8c30592e505c2055438c91e50c724b3c95c839702710f8e25887a915ea1e7c2d9820b08a213ac23d82210b7206340cd821b08d224342a2880d04f20b6c1f1877f08120d441c8954122fe13221f1c20b08a213ac2588469101a16cc23d95530c12011c18f954108b60f8a3cfc5b90f3a12c442d88730f421cf43d682210bfa087457a818d0b3209e4aa092e919e11c663ce80330256003a2cbc55128ed15763ce805c89932bd42ae89c4892f16cc27984eb011a12c4116847b043a12c4314818f0ad616243d1447b8b0e063c23543e396124aec781812b1c0900c601887dc87b312441b9887687af12c49b1879f0b2e49e424b83e286ef029c2909145246900f601e8e96865707d475a400f838a003c258832b064a005c1a884f70342131c1bb833f2366317c0c58b0f107a51021bbc01716090cae6ed803f9aea3684923803f1bd20cac381867d0df6438437f84a71b821d7499c930522064dfc98181a9101d0cae58f8d74838b003c566800f002e16e42d98ddb07d62e9c1ec8de51bc64bdc20e870f0e79003e007832b266200cc45781c48657003c40f8396801f37a400784c906a2376c1c88d7506ee17ac58f86ff0eba129c6d08bf31b82491c036832b2206095c105853d23ba133423d4377963e1bfc3ae84a726fe3702007c9171bb6003c6f28377006609e435a83d71bc50dde00781c587de3792007c9171bb60c7c6ee830b1bd23784258838d1bbe35d4045839b0f7e4e746d98719038e132c05187a91ba207141bb8033006a036c0078049110e07c21bbc4b10f5233d41bb817504f216e413f862921ce21b248bc31906b523c601b8b38903f376c2588da1248e095c72f88730b721f3c40f48af9bc235d425988af266237a462d8033071a36846ef895715cd22be2598de11aea316c1c68de91bbe32146d08d2d15cd1ed66f487831f611e6e3cd8933003a1b2416e82cf0966121c16f90e724864baa3cdc2dd0f360b642438485038e22bc5f482b48927124c3da80e704d522be457822304321e6c27e8643051e231c259847111630e5c56448af85ba1e6c16c82aa8f370b749ee82dd059e12cc019879b116209723cdc8af04161e6a458d0f929e51e6e25980330f36478a457c48705ba0b3c25982df12661b245d5801d21ce22c23cbc22b011a1e5c23448a5818604b20aec0c302b92246291958e9117) (ReplayFast.packedGroup 6 0xc408889b70062002c11380c1036e42a423a864b137a0ad42f8825704ea3a147c09299200d0aee38c909e82230c6401a805f19ad01467408b75200500d615d8031018204446bc80351b4e534c6e34035857600c41158111013635e4005805f1b1e0884113804d0182381c414811d05de12cc9ba952d1b6e382c6fc84b91a12014433f8da7006a12b42b289032852509caa391ff13450446250802505760134018805f018204447418f7f213e3c1c94284a302b6240c84d838d2125044625080250576013401880c102220e343238e811efa2c6484846478016191c0058773057600c402f804d21f6500c355867b094204441c687cc8223009415d803100be030438c81111cfe3deca6990008223002c08886479e2a3d4a088c2bb00be00c401280c10c8e0aec02f8031004a1c64018800b00be43eca0186ab0cf6030408887739e2a399a38cc0c11d023df484c8b3b1e09128615d804d00164a0a15dc2bb004a0c640058f15162a03047338b751fd10aee6bc8da70182371c2578b74809f4224a0c8fc68017000c060822109420aec18c80310e32002c7838d8f09521e0c88d8eaf009e5064779400b8256000c110800b28320aec11582ef0e320c6401884a1005e381c8b08db680171c6415d83190062000c250802f044203040058e091af254f4355867b0cb204446fd8e050956380c1f487731c15002e060877f1762074c88d86a3001601240278fbd0d9e410484581eb050e097c13e8c2720411dfe0018773823a0d8239ec1d317662df238cc4a11d36000c1a242bb8006128401780c1009a0e2c18d87030cfa0aec5b68e9a8577000c11084a1009a4b9c38c941905763e6c1fe811d20891c66001835a8943128412b87190716013406092470e6b38e45ba8f388943000c38c838b12e60134110822729922904115873519d60c6c381867d0e7a53bc7cd82b50b7e16dc1ad84a101ca0b0426687cd1c751cf600180c125ce369ca0b8f248e6b1e1487347198632017a38bd43304ce2ffa38ac7b51eb51b960d186e121a60a8234fc48d09964f62331c081027200ca32ec0fd08a518e658f87731ae918d671e81fb1d1118267e28a608bbb03ec229456393aa55bc4f144fb96621cc44f143a58b461dfa1c5cd3f023a32ba158cb210b4a047496940a19082276202fc04d0062017c050405780ae018c1b0427984da438a107c4b309f5017e02f804504e6071ca05810d041e18e44e489ad13a9017e75e805f0355083e0ba8a4a80bf071c02f9331023a0d848c382790d6a47a4022808125422c0c95c8b1d105e0e4c31c83a50715017e02285c71a463554265956906a22224107805f00b61b84190420f967e192c4ea40a18062013405085631686083c2b18fc904e61ad41ed8fc0841f158c050820f04e62d0a107c6b50562083c1ed8f78841f083c15881970d6a158c2ee82fd004e0f6c70145dd81422d0a158c563041e3e041588e848b9309b402287c4841f028484f856321423df425680f520063a0428280372a7a1a8c35586a721c219ec3ae930324b64dc4107910300e62f5c98290cf03524b1c8e44573893a3dfa2b1c2790d6a12d4022808125422c0c32e882f14963a744ea43e184da1cd20eac5051fd10286050825704e609e497c90551a8e37848658f531f5212b40ea86a30cae447c82040a181421ad48f2811d209a41541f0904e8143158c2db90de8063013401880a089430aaca6482a086ff16dc17e90dd102e0b82018c03106fe128486f85b704e6158e02287fd18c912861bf80310a32132c1398b77079d0f0e2b8870e86ff00c4140803104e631940188f9b051a00c47cd83c3283209cc35a9083281605d437082df25122ddc59583e106fd0f0e0188f9b04e6085c1e1828d079f1b8404043c3970e00c21bfcf81214207ec705403180622e5c4104031a5f253bc2658b77023a0114018820b1ea6028c1e186e104ae1c5c3fb4031a5f253bc82984b3023a24cc364805f06fe1fdc13f8d6b0942140429e92f91ea600c46f0437f9266017c2658b770dc216ca050c04d06fe010c405804d01420dfc97c8d0b2a6d0dfe050820b06fe208408e92e11ea60f0e5a0905286ff1ae4050804d06fe0f3c7cd821904160f0a1e7cd8f03f63c121e1c60308a23e6c1e783c31c1612d46a2825704b2158c6e943c388a23e6c0fd90a1096a0f0c12b8259204e158e143873f233e2192228d22b213d0f3e12f83c3a2d6487a1bfc0a10416013408e837f057644e47cc83c303ea382c12f8d4487873f2412f916b1c8d0dfe26582190966082c2288223237e1e842df846d0bc20dfc08e8d39079e0f0c69c812b079f3afc783916b1c4d0dfe14387152735036e8148f291fb9028602680a125f2094c14095368143013401785732832036c6c78e9b1d7e3bcc0fd804f00663c142ec811d096624cc3648f071c4e3b3415e8d39030a004400e91eb01121a8c35387eb0eba3c042e48705065a0f3c22080a11df5036e06d83458256369a06dc5dd068a176406d43459042047482a40db8bba50640178345023a036c12c8dd303f6409a06dc11d0c06487ca0c86090d561a9c33d875d06fe036c2b14609a3d64fdc84f4563811204743048e071c124fdc2b186a28c07400c0fd8dc68ac7022413a811d037e18247038df9061612ec20886630ac601247018603171118260df81fb18e6)) (q (ReplayFast.packedGroup 6 0x14a411582710116030c8b991c300664a1c32e40c38c9e08ac1929205080e0d4c1ab95c11e3e1554951838d10960de48d389d900660644408853d029254643ee825704be45f44b3408b8c9e44741aa8477031a4482027c04f07223d041cb404f84f620e2025c04f0a7a012c21184bd023a030c7bf8f7b1b4e3e048658ba30ebe19ec1fb808b02b64c1479c40c3809e047421180db006e2ec4018936f0d5619ec061808b02b64c141fd90068187108c06d8031009e04745d8936f0d4e1d74025853d2136440c800408b809e013497c805f005e00c4025853d1e063a6c78388630309012e045804b009e14f4211811d01b600dc5d8804d0062017c0e98f07030a1a9c3ae91051df612ac1ed8f00811712f40258e9b00be369c13b8f7e809712f421a804f0846047485781d501b234cc7048f7f214606fc06d8bb1272e013401886a30d560e3487090e50cf6424c449830d0a76022c06380c302ae012c34e90050e76460497983e928bd03660ea804f023a108c21a853d068a0134018838d0372036450285030a0a3fe206cc4a5215e108c29e8c3b1b4e3dd41868503238e4414083808b018e030c3ac815721c24394ad98f390386463c2ea804b0d3a1cec1f484168097012c06c8654868b013c08e834483ab013c08e843507320754018834581b610a20eac345009e0474211853d01b628140268503025607521ccc229009e04742118e091efe428c80280db04be00c494c89851342031c16e82cb139620044c941d59c1637ec25583e91c05013e027853d213e3df48018505097a036c70380311af5013e0ea842301b600c426f936f0d4a196c027853d073107561fe80310446013c26f853d03aa13fc3a943fd897a369c02782778a7a355c79c41d5a6ce28047b694191e49013e7bf80db0062128c29e8423044612f401b8e0928061b4c02786a481b7108c01b84bd0a7a036c973856508a1036e0ea80db0a7a108c13b80370a0e0ff42828ebe84ef0ff478341d5823a12f425040db897a036c0ea811d0941075618c84bd00ba036c25e8223084612bc29e81d525ce17b422882770986180a06dc319097a017406d90de8acb141c282860283ab50647cd92e6809f314402740db8af24eac0ea84af084600dc25e82230a7a0c6c97392470dfe096c3ae85650d920a1c06d4565a272440c7cc41d58632075225ec573097a159497c9247009915ce25e92f9009a04748ab897306361bfc3ae853d0ae6428c88190068ae712f497c804d023a455c4b9831b0dfe1d742b985650a7a097c12d80db0b0a010462945858a7a3c1c8818ebe8ae712f497c81d592e6013429e905303aa141a2b2c4bd25f2013408e91570a7a108c7bf8b1f0dfe13fe3ae91031e7112f664984bc89bf128c2b944bd844614f421184df006e00e47be8f39006212f226fc4ff0062137c79c90052006128ca018c9d1409137e25e8f7d17ea427a25ec5651efe137c25c84bd226a3c922b2c4a326de1a9c352875d0cb6440c9b38a01009d13fea81831b0dfe1d747f4910320a5135632482b4898700e49f780d6894314f48518e0b1aae401a237d25b1e7111a602087b2884711a47428e670f3a0a0471c921f25ce108a234c3f1084739c4018805f1c4e11a47428e39095a2d34352865b0256399c6bc92f908463a049cc8e7888d339c425a805f1c4e0f741f78e7d1cfe15a4303859904ea399a211cec91a05107e1049508875348fc1d443bf9136233447481c911c10eaea968f44860f16d42dd84b50bf61f3c5cc8b2b01510c1687e82ff895a2c920d2c1a51e090bae011801310750aee09a8186838f044477a83f5211904461ee83db030901f64638b5508b1018e14080510b72477c23a81fb0222018c03e86c92b36086400e81c70b6e088c23441c789961e0441982bb1b32466203ec07d04d60a3c8d182a51c5e1c3c234407d89962ddc3c0826b00fa071c17f828f23460aec10c82eb0986007420d83ab10910bfe0e387810d92566c10c801d0576320c5ae407d8996154c2a882bb051e16dc03e4063869a13549ff859b283216e423a81fb02221e041358b7700c616fc0d082ff08de068c20f83cc838f16fc18382b480c713545bb81ef00c62f542cd914d283216e423a81fb0222071c3c0826b078210742118813002a008c18283c117fa231c8df82cb22f10c1618284c9056a12841df84f4894308842f944758c66383c6fb43bfa5661e041358af70f860ce42f082e1036606d451a42bb8f0209ac3eb83c1083a2162088c633185901462dc8633167a07640fa828100a101c61b2839080a3383c796403580861612005c22b001600d427e84d90442089ca9d807100a2148c4fb407184562ba2028c7fb150d00d6038804d006a0304028811125ce01346508e38822301c4026803500a22c5406081fb0e6901460388b15009a03040284071806a002c060811100e20c6402f8f7d1d02019c01780310e7a1aac33d8659212212ac1c683bf212d01c601a80711efe128c095831900be00d40608e9b17263bcc60787831d5d01c601a80670632017c017803101820aec74d80711c4d0aee095803480e32e7c27f86ab001219c40384111806a0c64018805f044e030408882bb08ea39fc7bd8bb317261a8c84286af181e3f0c95a827d0556095c85e44758632017c01882bb018211d47418f7f278a3c1a23ac00b0632) (q (ReplayFast.packedGroup 6 0x9400194c914820884020805b0a6a31ec5158101006606cc06a80ad138a1e14166809f02921e4421686b500ed052683a811d08c9027e00185bd21f2354c02283e48083009402d86630216000c020831d063e088452094c902aa1e1404f8c0f12660d8204fc0030182071404f86770cfa19ec2e587610d5608f469395092a2e0be42828351094a145c2c18148847b000c060823d2a7a37a49c48fb0847b000c0608da127123c820e2c003018235d47368e3529ae390a020c00304422904a64810b00821e1403bcceb00ee201c11e40418216000c0208c0f06b50106001802504fe03041c5889d038a010206ecf4d04be40f2012c22b004a016c06e8a95035e095c13f810b0006088448082fb0dda452414c830d06c50a6602d89c5002e2cc457c89fb0fbe182206ec2570216000c14c831306ba303c06e431382160a641108257061b21e406e429980b609fc00194c902160c74186822b023a12241a8856300da0a6418f822104ae0b6c18942998456194c56b829916610c4e02d94a3000653241a8856309b208acab78b2f15562ccc320814903b224cc43483210685052600180c11a4e201c17c9517011217c43d784bf065a0522186c10b04fe0c340018361181e0c7ca64805b04560b6ca84809b13aa33941a08c3308c612ac22c87ff078e1fbc014430d8006088402d84fa83f341242a1904a81bb000c060807701b90096085827f004a016c5b48b30804b009400194c906d2016c5804025804a016c3f4830c804b009418980b300b6088421981f922a20c742e385890fd218da189c00318f507e602d800304562c4422f8de51f5a118c82d81f9013500969878313062e00949bd8d090b1e209a186c00300b602cc63d830d22a10c5e987831309e200949bd431384422dfa186c351070509fe16f82dd00b6198a085c22b00b62ba4001822102160b7c63d8aed150e26dc16d863d035e0bec51086ed0b06452417c89f706262b52085c22100b6042c598822b09fa000c39889ba8217000c0858c0f00b608ac4db9509100e0bbc03b410b80b6042c56e4077800603041c5834500ee349c5ba912e8217042c00182212992016c06085a3081a1d1c12b82dd136e111413f80dd2a2e349c25f808919c61ebc0a4427f80b6000c0f586c903da004483a848321b23032085c0030442532408582dd0e8d08fe3d0811d0f35042e13f822f062e042c11f87468217016ca518a8703b208ac02d8ae90c820bec3768aed14de1b7c2e992cd0216247a0dbc4a70c71016e1868003036e088452087e1181e0d8402d41f3889e1d1a02dc30d0442016c29b8ae080b70c340db80030c96088486494c91482016c5bb88530fc207cc241848b0f5235aa020c04100ef002c0018bf3047a180403b430daa760c340d543458006030438a430d8006542411581b72a8213f4a8b822716ae280c060830d1f9a432405782550f4a201c6938089160a48c41c68149006e1ebc12b89e8861b183430f81b72a82000c17c95092a2e129406094c9100e349c2058b75041244ba15dc2e505750be6a84811d0fe9074e0e98c1a857f099c5db843e84ef20fc70b407f800601fa027c039009d09c608e8f1e83ab419412d9018838719248b941bf83862ba45778165037e20720e9c11d10ad070e5748aef05a62a240df81c3129d05965748aef037e253c0b28a89044e0aa416c82c7054e2394511896115e229c4a5c8a5c82cb2bbc0df894f02ca070e16e82cb15e20be4538416595de06fc4a7864b0fe6288c1188ae515be168c0b28af101a2110c2ed883d0b1619840c4818b0a6620b20dfc11705ae0b3416d8af1151229c451185d30b064f3421a92ce83730dc495f87d0832310f4a284165929e05943858ae482cb2ba456584412ad62bba0accda11bd2491c2a18ae71bb6379c6ef838d263103766ba8e351c8619b47364085985e0212069c6351af90216433816480ef3c846098f4c8083010481d40598e7e0c5ca57404f8a0a1182020c003018237a4a0b8fb0806b4d9432c40258006303c4464003806a000c8f88ec902b20094033822b0322026c4cf8641035e0bec378868f0082262c08c812d01ea171c0278acc8083021401a80031d92056401281b901ba016460780772866010463180d3009d06460c881b9804a000c0ac8ec90b8e2b320c8cec9006a06e411080dd25de19e206ec0350442000c7648159004a037431788272a3e1e1c020804e81bb021401a8ec902b2009468480d3009e3af4a19819081a72f0406e40858442002c0428ecb006a000c7648159004a171c0df40359d92034c0ac800b004a150401a819303862b1c317882729a1070e0e181d3071a280a0e9c1c301a600d40018ec9008601dca97849702b2002c5c78393010a113c220854502a60afc13d83b48387000c94141b9981e19e20acc00b000605640428b572a76280c306861f2a5e064456684411dfe32eca36419180160214a9d800315c105660c88ec904423b2c0ac80030cf226c20acc0032a5e06440dc8f3b02b106e60c88ec90372010476e41bf8cf226ea0dcc0d3004a01dc02c8adb1a12188465990f11661064600192fe82b34bfc1c841578112129c0ac8c4081b7101c16d808b04560b7c06194110b2a46941118b310a9e1f7c57f825c818713cc60f408b880e022c32791730456030c8d380d9823a2cf2045c64f0aaa) (ReplayFast.packedGroup 6 0x3b600188d081ab000c46a40c180062362059c003113d02c600188ce815b000c47f409f8006236a046c00311ed01de00188c080db000c45540358006234a012c00311dd002e0468003815a01dc012809f12fa00d4005800318f606cc4f68025045601b49458391169e0402057c5a50ff901b601a831f004a01b4005809f0006459c0588a4103660b7c1668c650b4a490c05787e10ffa027c51c855d166502be001800b22ce02c41b094190339027e16d800a80db000c0059167016231ec012822b0f3a0b7c2dd8101063a09d43344035801606cc012800301aa02c417e82cd05b60aac9218b00801700940368267044e02b4110800b006a4ff4159400b815a002c4e24035804a02bc2db85bf044200d4056822b013e02cc1c8839701da108422c40b38006002c05794c9015a17bc2b1409f80ee000ca6480b3242202b400589d480db089c01a82e100ee000c5208025015e002c1138245056a53241558c37015a06e42f08be908da14241c889c48017000c113800b004a02bc3ce809f04ae099c139806d054a088408586c90bde0304a8587428183000c0b290b10182052487e86ab0cf6071499c8dce838b000c060933903830fd46c24165800605946d684a51b5d059600184a9095a385a0a4c0031b5a36746d78d9f1b3636042ad8da480db01b41138025013e09cc057879d02ca12cc031409f80ee0094001806d044e0ad400580ad294600d411581b906b608840a484cd072204fc54a8a2b05ea05e437a817d0d322c44958400b80ee01b404f800b0373000c01280af04421e7415585ef299212cc0b2956f09d616fc01a8a41015a08ac17085e1048a309423682490d5217642d9913f29561ffc0148be708be2124141400b815e01b404f84b302ca0094152879d0bde088436481b902560094139826704ae002c0608185094a071428281e3011245b43d786751d263a3c0e08e9883c7386c0fa8e18838b3a9c0fa8e9083730094057806d013e12cc0b282a504421b24139812b06563a8a0b2c0250006532411582b50566099c2d6410b804a02bc3ce810a829301dc057806d004a1e7401a846d0bc20b84085c27300c5027e01280af0f3a027c03140af8006009417e80af04ea00d41708101148209145e7410180060402057c0032992009405782670216335413990b104ae002c060822100ee4a040a48dbb101236c404493390f5e19f43b68761000e0fd47504149804a02bc165810b05fa00d40568ce513aa168c48a85c101fa18ec98d410b8006042c5678076821701dc01280af0e820bf415980ad033a2c02080c36300ed02be012803505fa0b8415b8c65015e04042ec810b015a01dc0ce89c48217000c0a48dba820300d4001802505fa29043d192b3056902be0018025281642c201ac003299202b4012822102020b746328035015e042c0dc800302025324110810b2af2176c64385a5186e190c167822b0f8617bc11f8d0915920a841c987d9004621ba085c5a501d23f5408540af806a000c080802505ba31942d282cf044253240b280af28320a8407490f901020f7a0b2c0030202532461b80250f3a4d6c03b40358006040401282dd18ca1694a648c370c860b3c11085eb148202b411586070bfe231c0e281e3006a08f40b28076847b078c0128003001608ac06091e52a5a0d44259823d04fe3b0c7518ef71b2e282416887831dfa3ad407684ab057d09fe262827f000604ac6d6427f800609fc0958e1684ff08ac12f93971f9e1aac2ab867b0d5244fc3e6423d800638ac0958d7c83c70094001940d216100d601a807700060b3c16e802518ca088408081c50b4a231c52094c9015a08ac0b2c87902ca0d6a01ac2dd0c0e07140018101004a31942d288c7047a17fca648c370442190c2f5822b01824794259827f030a0c3493380351d2236140f1878301da12ac75382bf857e4a92186c0250006030470c8d6d0f06386c15f8dd91c3d09fe2f5800305ba181c11e91e5061a0c4c13f8505062e48849cb4317825635fa189c5eb0182499c01a81e3071a49ba186c00301820a6493390ee853304ac6b7427f800638740958d72847b000c25484a51b5e47940958184838b181c0dcc101004a0b7463285a51901059626682a1072243e45e3410b804a000c3ce836100ed040601282dd12f902be001835d00ed02b611380ac80ef0094115807702c902b6085953b015a009413382b30006432405794c918e23f34a9d822b0c1a0af430f825502020a82085c0770215052600180c12649042e012822b02ca08aca9d80ad01360094a9d8003056609d413994c918e208ac30680630c3e32b4080cb27124d02b615a8024815703f4791409fa816009203bc0772a760884012822705660ad413382bd15c101de1138077150e06bc90686ed0dbe452437886d715aa14844db8221015627dc7e2821514b6076404f8aed15ba1c5c5ff8a21045e1e4a04fc003159229041678a6f15ba1c5c5ff822f21f244ac66c8ae280ef000c63d894d044e528c543920d0de22b7437691490dea1a6436b8a41044227dc2918077129a03f41138a8705960b745378445239501de4db89f701fa00941138a8714420aac1188ae300ee4ac40bf817d057a08540bc822f03ea098203bc43503722b2202dcc5d107101067ae81fb20c5009611380250082016c29a8a2b020200cc0ba810b04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3eda1b7c3630f3a1e02058ca9114fe2a640588a9506de114c0d381230b5e03f41ca8d0519aa0a94534822f1aa251d454d436f952a333c54c40d1805a01a49e840b1952a139454c8a7f0b4602c496d885725a601e400740b1952a29fc0878a8f1532294408c80b1035a13944d080270556178c54b853b0bae2d140688683065e1364347835f03324a3c1d291e901fa05dc2294101864a0172068c0b1014e268432f810115321a044808019152a1a5453f82df08a60f940688435242a2a4a080c10101621394aba8a968203498c080836f01350f96abc83fd269d0f7e0138362872b2a441ca80c3084a1cac63b8b89004e46321cac3df23460aac1ca43df821e14ec54b8a8f0162114c0d4832f09ca2d121a2c42d068a0f9450b8403065e326439186890762029c1ef44038a9e28542018a108b0f0cbc5a2442d941e282c50a810f14210f9650a8a0b141a481450c808119be286c17082f108ee13cc21681890186009c8c682690f450f7e32f898085330064321941c832f0a6470c413980de067200cc11d05b2006405ec60708fd006605e85e50c8617f41ef881b003204e48dc8b6b045904e632185fd07be206c00c80bd0bfe17941f286070b6a17cca0c8b490726130c09c819687bf02f42ff85e507ca0d841c58cf10be612120cbce9b1e0a363c0cb8eae817b0f7c2f283e50b0e162c32185fd10ca46e405e836315b902f656e822d017a17548668011167e2bd209cc58d05be04e21f2c3e50502185a1f2c11d07ca17f443243e5906e162c2c386072372163499b83e50b4a2bec8c385fb2176468402186110c160b6411645fb87ca330c9a99553002a54bc2fd837d219a4e4a30bc11d196517fe2c693dc8bf7168c59683e48bcb161c2c587110f2e20da212c4f30849077e1aa81de890b012c116400f8f3a003a213c485084d048631781208b7b2dec70b45a7a8fe03520bdc40702f5159e24885fa8a672d4c61044e58e9602c2135ce2f04d5109e2488426898315a41e6430d94ee0c320f4c1e9045912b6289838a8943168c1da44058ace46f21e1c34109422eec014437b8ace179405442ed8e7211b215cc529088909c608e828125f248a2027c05b25b6012c272827104ae491c7ad8e351eb2013c79842718b2a2c341f8896683c3036402d92db069a0d742a28223226a3bfc59e40d981b6017202dc0d900ba016c18f832480b7078406c805d25b613bc1388c5f041213a4176805b04461f7c2a98551057209ec603817b29790bb6176805c84e34b6c02e8209080a09c42b040d983c24be406c41e189de13a496d837b03c2036c190437b80ba011410483c30b7a130420284ad06f64c621e1c05d008a0bb4a5985330042169c1e144e58a7a40ec7f18f771e9a2fd473043d99742386c2728e2486ab0d5498595bb0c710d561aa930b04520ad416e84ef0a5a007c1ec95c106d611dc0c5818d1ab217fc3d88bae8bff17fc31b86168897117c135435586aa57041ecc4ef261614b4598885508961f5c2ff83d9161d0d5698583550412448468c818d095611dc56d8b3086ab14b498584ef00ba0d5468c85530116128c5988adb05722f12323c53d1c2236a42d88dc88c770d3414f46399ece2cc231bc4ef261617fc213837304120e4231ac9bd00de091230ac391126e3baa1f3c2190459093e24783e712a900f630a824f00790f9e0fd81f507cd111e0cd82171959000e0018446877f000c1df430780061f52005c00b060d188600593e087b3002c1ec437f80160dfa308c0030c210cf6005833c8653002c19445e38016178a30dc0030d09173e00185ce8c33000c30d460d80061862304c0030f71180e0058b0a80eb002c03a4425801610922ffc00b16c5109e00584268bf7002c483400d80160032184c00306110ae600582b88be7002c330438980160e222f7c00b129517b60058bea8bc3000c60845db800630522eac00b0c6d084600582108b97000c73b42078006081a2e0c003166d16f6005866a8b67002c9c645ad800630c22c2c00310e90836005820c8ae7002c925456580162d6a2adc0032385156600188fa8a77000c2ac40b7801602da29ac00b1c8114ce0058c2a8677002c19d45178016344a284c0032b3113fe00191ae89bf000c92f440180061002262c0031105130e00192ba8983002c45f44bf800628d225ec00b197d12be00188a0895b002c67e44a7801623e2251c0032349128600591b488d7002c9eb43ff80160ffa231c00b21b9118600585e088a3000c45a44458016329a221c003105510ce0018b82885b002c43e442980161302210c0032221105e00591d08033002c00c440d80162052203c00b1019053e005814e8283002c0a043fd80161f0a1f2c00b0f1d0f7e005876287b7002c36143c7800652fa1dac00b28b90e660018f428717000c97443838006239a1bcc00312090d5e005846a846f002c11b422d800608b20ddc00303750d4e00188c4868b000c45c432d8006230a014c00b00510cae00188a6862f000c44a43138006228a186c00311950b4600188c88153002c05442bf800622da13fc0031151092600188cc848b000c474423f8006237211ec00311c508ae00188de844f000c47e42218006235a0f1c00311d5071600188f48373000c45641b3800623b20cec0031179059600188968293000c459410b80062262080c00311e5) (ReplayFast.packedGroup 6 0x2b22065c0591ca60164139852518b601643ce80631389016602c81010116032c96d8b0e819704040458b008027004c065835500fe0d2a028c1950f45004e00980cb06aa56f2009c2290196004c327852d00a202de253846d09ce13b40e18471080e1172028c0b1035e032c1aa850904462e343ce84d90a5a0ad486f826705ea045437884c70d7606ac107805103fd004e0658223171a154c00982db05ba117c0754013819614b41aa82b5055607e427385b709da073c1c480130036008c97e80b681d7032c1aa8223171a154c3ce852d04ce09cc0758b49078204541ed8571050504563158edf195a43ccac040eb844616dc9fe862a819703ac0d980cb022a154c2388b16822b04540d980cb01d605ec114824f061e09d478f8af9058a495493d862a822b088c0e28387003624cc08a41c584460c3c3138b9d02290246048809308a106ce0bd830f049e09d439587410c560d348d140cb81d608a412782db061e009c139827504460b74165825706ca032a08ac17b061e08a4013834d06c1032e85883c70162114c63a86f50dda1a1c8a482530366029c03780cb0c8e2f24583815b0c4903ae0bd80eb09e606ac07585510aa62f4c0bd84ef061e13cc31584bd0a021c3c2d7824f09b210d41398229004e42c416d82dd059614f41e380b118ea071437886bb04ae01bc10087dd160e200453a40eb886a05ec187824f04e608a401390b104ea099c11182dd05960b6c12b83650a7a02c422982e318ea1bd437686ef0d321c848a486df0ede094c0ee80eb10ba078c57e8a73014a1f1c5b3925723ae080c08a41dd93de27fc2e99257256e319c31f87ba81d70d9429e91c5042649841d081d903ba0cbc18588091b760d7424f80ef0956375407542538e42264c4bd89bf175247142af83a082f72b24327830f049e08a40bd82a504a63c7c2aa895b285e32b2129c223061e093c133817b054a2b24327827304ea316cad18c21070e006c011895317fe4baa0bdcac9061e093c13a862b02f6066427382ec82f7088c129830f0c562b24327824f04e608a401390b104ae14f41a384d705da1de4009832702f626c2176c30f0aa213b417643259b7645ac6d8430f864a017424b83870a02019c12782570a7a00dc01c8507248e3d6a127c24f061e016603f810080ab14f402c938f00a90db629e8e631cd61b4c71a430f849e04041b6824f0116088c4e28067008600e4187853d0a02122c283913510210db612784f306da022c587436d849e04021a5c509001d0cc615a8649253a0ad2127c229056a0aac32485a516920e1c4178229056a192415585a516920e1c0118b470662093c3e58be1224a0b045e983d505c1093e11482b50c920aac2d28b49070e006c0098b4704fa009c19885510a56012c1b690cd06c62b241a5847102ee258420d824f091e2554363860107b10db62a88229056a19247b982aa866308a41118627066213545a4433184460e1c00d893312b61cb486b430f892e0e1a129c1ed12da07aa120cba7006d08d6902864f24aa110412041f9856a0aac276885f29021c420e7cbb521ed05ee6dd8db10a0a141c2d894f082b32bac02d8b3081e306ec42740dd80320f9203cc17b07a501d6078857528d200a43888cb900e9016681c92e71eb101567ad8039173611f4283405380fe003a01cc0391f4900de007803b00860474029853d01b600da029c079072e11a459e40379cc240ec7a6811d00a600dc2d88fe280a7095c56880dd0eaa00ca021c00f007640ec0218f771cc23f8c7a6804d2072150c24d8f290eb21d6c870865b24b6082c89a84b909b9010e81c903b1e9a01342c98e60807f14d41da403b801e00fc01d803f001e4be40298541008607e47a89049207e12a425d84dd0ea61d748818fe68087015497c8f1f276e022c2a08043092e0ed459840558a82010c97c805504a6221424b84a300b205641bc84a10ab24f2c5974159871a48c40ac8321035600cc1f7953080b3130ca50883b22be08b202ac541257a08b48af92f900fe221424b805900aa007c1b9860319662cc20acc5c7270a55aa02cd2f917ca2c3a029d2f90a06014c3118f59093a15041b28eb91e9e12ec19884dd0e261d3c1b6865700121b42029c1cf09524be4129888509464b6402a805315ce00dc98e8257142600cc9cb825902b2258c25a8058839f4be40e78e6b095223c20e7c54309c6441a01dc03100be4be48288f53006600eca0186a50cb612749cc85412081056697c906312d2150482340a184be00ca01fc00f007e412c02192f90a82094c442881100aa2d0c9c285632ad6028201fc00f0a820d941298b5e801f37846ba8de91b4212a46e081591bca00dc01f803302b6073c06b84990a8637ac0078de6807f05646f2803f001e0fb46f5403f9b4200dc01f8ddb1bd237042828de70a86001c3ee8a050eb22f3412b92a721c2082c35a9419231e378c6ee82b7061e12ec2088557046a43b46e84159885a00cc01f8ddb02b2377c25583dd1bc5056601f8ddb02b212d43d48dd1085a00cc6ba8de91b420964573442da5420566216803f1bb601140ac825721c61c220accda11aea00fc6ed842d1bd22b9c0ac8ddf071a0c9400b8b12885b35d40198deb007e376c6f48da11a5a2b9c6ef84ab1f11109613680808807496c8b590e10eb2160c93643a584ae43b4384439583f6)) (q (ReplayFast.packedGroup 6 0x18600880272a9601841b0407980220b6c43d82b480c30cc4155897103de302a02cc01109e629ea00ac2290022005406c84f30ff10056008836301b2004c1cb8449092e0894a0f4011802a0044575402380ba0c6401b853d2a2e201c08e8bc3009603bc693401584520054011872c80571db46de84da8047008c00a852b0a52192465e8444804718a400a86490056016401182b7059a1e8c03f8011009626dc29e8061101236ec6d88505231e462c87087591e524c4c6d540618022012c4db852f0c5210fc5ca800f019208f2011c011150e288402c8aed136e18fc17b86ef0ede00ac3148015002614f4170815500fe01841cb802323261ad487c8b8912ba341c2c09413062a127c0fd80d700f5008e02c8015002226dc5438aed05c201fc009802b0c7e0bdc377876f00c20e4c1cb81550dda1b7c317864915c643ac00d802325da2024a848dbb1b620aac95c895d22aa2fdca4b82a080c301fc0aa8011150e18fc4db852f0c52005432480130a7a10d40ba8173089225745b08ae3101236ec6d885d121aa035a02cc62f002a0064640402b8a5e14a42958629002a00ac00981890326065430a805905be1fb4167821105320aac6808b712aae40b202cc02b0a52004c008805905c205446778e4e80b306540c98013028e2d5473940158aa200ac00a84e7111e004456e4015802a19243eb83db1306004c02e85b70539005632487d709da139c0099569002a01e2015c6490a5a447427384ed005611b4203806100b201f401580610c9244742db84e70a5a02141fc86d8810b1924009911d023a0e34433828280fb00ac03086490026447427384ed0a5a11b420384a708c616dc08e8d19075e109c316838d03360f6c5ed82a105561f5c139828280c31924009911d09ce13b4296802b08da101c25384630b6e00441c8839706e62f6c03083af0c5a066c1508799055501862968649002644741c8837307b61f5c01584a708c6139c276846d080e2f6c1cb85b7130600442fc8cb115ea0214030866f055604148a8406180224bf4030807c810b43dc879402b8c92004c88e811d09da1d44006837303bd0046009864f002200ac296911d037a0dcc1ed87d718ee047490295c121e20e340c68085224100ae11480b700fe193c0098011223a047490295c121e200ac0c681df22420e34042c08525f902de05b807f0c9e004c008911d1842047465a852d009614f401094bd10260054ab48b5108ea42c426485b9019216c43198e50816f193c0098011223a32d42969205143202dc40980152ad20e441b283be816f08ac008807f0c9e4474015cadb041200aa042c3210f01016649095688023004c9028a1922be57042208011133e242c4de870b1369004603f915f00222b8402c808521ee17dc74382b3083d0216008801315c201648af95c10882481450c94bd183235c41598747175a09ea02cc01322be570403f839100562fec6b892c2805743dc961401180265704220807f22be012c9028a190c9e02dc02c80eb14c60474008850100560e443028b1b06ca03241df402b816e219c08e8561002602dc433811d0d220444ab4802b00fe481429e837f04ae0a9411187dd0d9209dc1fa8f0e802302dc009811d00b24814206870f010a09ac05b80132ad20044ae0838d240a193c075840d0e1e0214276811d001a457c50c844100b2298c0c084e700fe012c3488111038e0dfc15281f11bfa0e6c56c8ad315020e744a440eb8aa202de009864f21e2062403f915f240a286429e954b1e3e15549d593b70a5614a4214814d12c20b8407f82690bb236ec4ae8db11dca547202cc0130c9e43c40c595c1088255bc63b93af2ace004400d9569250d004e0758b0f01d62b240098059054a3c341548649016e552c1b0855510360ae2075c013016e0164add80eb02020aa415280b104462b1411f89f514b2149c7674101959a03ae00980b700b2457c23b85e3004e062c1598f1f06c20d3465640138452016415a80b71d6e04040098059056a19240138ac9029a45cc28489b112c203ac6c041018202004e02c82ab056a1694324810708ce02dc7b98019004e004c5c492410272006422a8b8921ee275459587910afa045209cd5c106d61172083c1071592016415a8649016e0aac7b980190bc20b82083c059016e009c1b18059056a192405b82ab1ee60064170836b002612d45c48107080a4e9a083c059056a192405b82ab1ee60064170810723d245545cc8115896a02a42b587050022159a083c059056a192405b82ab1ee600642468bce8203016405b83de81d7227405880b7195e004c29e80eb1be637b46bb8df503ee041c88281a70eb2439417a939d0dda45246e191c5078903ae95486ff0eba03ac0fb87030cfa1bec87290e1016202dc009810101a6380463c81a705ea1bb48a48dcd0ee247149974101802614f477291051b8903ae05b80130a7a384c8828dfe819704e44c240b7816e13bc065805908ee062400984e901d657042a8855309e6457c159820923461d5c28b82b506d60b7422e40eb81d6016405b84f30196457c15a825706d61f94025879d002604fc0318b510b7211d407e93450c02388a075c0cb00b202dc23b818d031613cc8af82b32b82154c3f284e909de0d542a88013263222ec1ad8b6f16ca299c8e640b7959a032c2a98551016e0162065c0cb09e6) (q (ReplayFast.packedGroup 6 0x1342b6924708dd07c63838eec83df4af424241e9889a197208dc11b04a105e6105801480a72bcc31a805303de0a945128aed0c9609140df81e9151a1e9c37a869922e655ac4a8843502f205f495841ef848a06fc0f48a8d0f4e1bd434381ad0c6a175c56c89bd0dda452437886dd14be04640ed851313f107a68af8aec80a718d4029415d8d3204d40ae82ba83c7008c7d0809e83c3036c21e810483bf36ac2a18dac800b001418641dd800a0f9a0e3c00503d1071600284ac8007001400141bf800a06fa0e1c005075506f60028306836700141bc41a7800a173a04dc005013506860028f46832700141844181800a176a0bdc00505dd056600285ca82a7001453b414f800a081a0a6c0050b81052e0028488828f0014414413f800a161209cc0052281045600284cc820f001426f4105800a1002080c0050f5903fe00292e281ef001426140eb800a12fa06dc005095d036600281a081af001422140c7800a2cba061c005071502de0028382812b00148df4091800a13da045c00509f9021600284f880fb00144984079800a29f203ac00515450196002822080c300144a1405d800a295a02dc005157d01660028a4480af001455c4055800a2ad2027c0051499012e0028aac809300144b54043800a25e201cc00512ed00b60028a2c80470014560401d800a28fa00ac0050459004e28d88c680232c7c37f875d0e0619f437d90e1094a0fdc5ba9303260a4dfc06394728013186c002c011000a17b4004800504520b7415a4009803a004400282290c8a28bc00480570c11002600e8005001220dc3f695090355002600e8c93000a019c021896f063220dc7a485eb0a7a00e418d87030dfe1ab43ae80550a2a2042002c22900260074aa58015009614f40118c6d000a022c02e83190092010c0278009005a03240c5860d07720b2c92a82350e5e1c9c1c6867d0eb62d7ca8c933926263faa027c01d06d900260098011003a008c32785550a5614a40028c6d0116017418e80a92a960054025853d005a032430683b928ce1cbc88b86730cfa027400495072b610126002801d004631b4045805d06323c7c951804b2832010c02489d9044e032444040498046004423b818d031606240098005003a022c02e95c1071a193c2aa8529012a180a002c011003a009c1b1801100460124159827d056a095c3278013004e00742aa85290a56552c00a804b0a7a0c7c18e80a90aae090c02785a9296642c402d806101920ee4392872f0d9e19f435680052672016411d8f2e80c3007429e8b7d00c238fc70c8e311c7a222c71940618a7a016435186a70d9e1d74030806522063a3441a8e5c80cb393441a8e5480c314f471585b11c39016e858801d0a7a016c17f80590d461a9c367875d00c236142d88d9680c314f403091030b7a20d46eb40619b9e20d46df405b803a012c6c08daf1b5636b46cf8d9d106a1b540034059803a0c12027c023186a01263278011004e00742aa85e31e8a01848c64023803a004401183df004600440248b3103c2013a024c0c30021008e0098011063a016c00a802308b20e3402486fd0326317c00e8f1f14610126024805900b60acc032834d294d019602d82b317fe2cc202cc0150026004400e8023009212dc22c838d063e552c428827a80930194133805b04460c6401d806700b20122032c0150022004c0118459071a0c7418f801d2a96052c17083ff2482092c6a691b307a1016e00e801100b6004c00888610046005418e84170b1225c425b40238026004418e801d2a963c7c00a83550726008c032864910c2105c2c48b4912e215a41c787a280cb088c011801300220c7418c801d1dfe323462f8591270647e40f6807500ca019c0214075804600440098eff04460c746468591270647e40f6801d06320054025897500763eb482d8e69052e4172032c01300220c7c00e954b085e15940ca80651661008e008801d0046016e78f8d2080472cc4011805b0a82468a02dc0230246004400e8f1f06c218ec0118011003a0d840088341024646cc87b801307260c7418f801d2a9600541aa81bb00ea2ffc15e80910bde0f241e6402380460acc024c01d00220d842cd8ab280470c6400e80670566010a00ec2290022004c02d839106a2008c3ce801d2b82110432784f30566088c93b855114c613bc15a847703160b7412b8027002a012c235940b195a42c40d581d90f62012403c8691038e01f41cd82270222032473d407d809614f41d987250e5e195c356833508f243f203cc015078e004427984d9166a2abc31f886880b700440098023003a5704220864f09e60acc11192770aa2298c0138015071a502c1b7401d802213a401184f3056a0acc00e8b770e2e2cc200ec023002213cc15a82dd00b600540dd81a304e6008c00884e909de13cc15a82230aa2154c01382b3002a004c42282cb00f2006c00e8153080e21ac25e4079802213cc159814f24ee2cc202dc015037600443ce802709e60acc27484ef06aa066c148811f02461c3c12a840701ee116414d40238046005402e80670a8a0902011c01109e6004c18c80231432016c01b89d900de089a011c011044613cc59889e30a6e4be4011401580260044902801500f213cc16f815880f3088c03c8013002a036c90284fa80f3004400a80c280b31f7c59840158452016400a807904ea) (ReplayFast.packedGroup 6 0xe343024071804e128c3288d230ae500d62bc84c5003a16242c785d4803700d454e801b006a0ec4076401b806a03b4058813d00620c6401a9231013e18f4038893d0352006c1ad835904e204741cb8441153e4f042e88137189a3474923401b816204f40188319090a474c0478255003602e43059286811f474c09e803106320ccc2ad83f304c501c6058813d00620c6401a809f00e20cbc8e9817709b20d8c3f2953680e318f41ac84d900e20dda01ac0b12462027c09e808f006a2adc0608aa5128a17441d880a7087600c40a88768806b02c40479231013e18f409e956b2a82168c63b8947086a0f1c0c5840b07760cbc01a85d10306042c1d8893d026e48e468e873b003a1a6c66a815f14a60314173410b821604dc91c873b0d36484a0c1c13d2ad600c418c81d30fca0d8c08e80310632503427a41778a4232648a190ce806b00d454f83b100de2d12047c68d011d054618c8070813f04f4012809f035a01bc561954103162ac4012809f021e55bc55381e30b0d04f64d081ab027a1be44d4413d8626026c4d4813d0762267c4d1810f134904f60d5809b062604f44c88177135e24244d4864b026a174c31e82e5035a03f421e9213085615ec2bf8b790bea1a4c34b87330ece2e2c29f8485134e15341058151083105de01289a8827b26a40d5813d0c962e2c4d0413d935204f41668908827b269c01289af0ba2026c31e8313035a04dc68e82cb003904ee19c81ee826709646e940eb80020d3a068c55d020902de00e808102060bc2050d2bd016d01f67ad80a120c901de0fc8fde809f120c24584cb099e134c19e8284809b09ec12e801c805b0b4c00ec04d003a457c1a2401d8a9e013c37a868700ee007407581b1005a060c09480ce805b0134027802d2ad610d43258b8b00ee007407586f50dd61a1c376864102ee06c4171802500fa24d43de87c1125a0344333922d014a029c1b2891d075a24a2068c1b102fe04ec09e923d01a2033a03ec04d009e00b43258b8b0f2a007407580770dea1a64378868f0362009403e8a431032167407e8191026204cc418812d013201a44118e9a80fb0134027956b086a1bd434c86f10d1e1bb403b81b105c604dc33380fd114a057a027c01d0c8201f2016c01d00ee03ac0bb865d1062261200ec04f003a00b2027c04d004a013c31f807daab201da00ec04d02ee01f4012804f033a0074220956b0a9d067637a86990876068479141778a9e333c0264171814e148432081b10dea1bcc34387210ece175c1cf854b00d212ec28884e10e9e195c19b4165a30e04746aa41518a3e1a8202cc0190f15013602c832d130e05940a880eb02e20d140d8804d0a9238240fd8f7e809b01640758151130e05c4242820b00620c642118b1f0d7a01320b8c059065a03ac10f817082cb054402c80eb065a261c0b2817702e327ac0b88a07054e153a0bbc21f02cb009c0a8c32d130e045e0378111806e003a075c54f022228840758177022228e403b811101d6045c39b86cb144255dc8e789eb130e224450341178a9e04440a880eb14560dc451e836505e628840b29297022203ac5158371147a0d942a78a2102a20bcc0b28a490ba2045c209416581ba0b2421a921682a3059437a819d0dd604440a8892f01d62884515836506e228f421c811708290676088854f01d628840bbc143147105960888151125e483c1a24151822201dc1a280eb144228ac1d88165075a27ac16f8a49072610d42248a3d0ba2045c0a8841328be1ddc89841658222288403b80eb14560dc451e82df1492174494b8365068a045c20981518e761bdc3d341178776215451c411180ee153c8af8111068901de03b8353004a0cb203bc54f022e01dc196864b171606720a1c3690336486208bc32d0a9e457c66783450e160592088c3b102860444513810f14510446346956b086a045c3208025022224d452180fd026e0c42088c68d022e04420a1c117004a287449280530d1a1c2c50f4117999e153a088c3b102221c2c4948925021e24aa088ca1f1466043c51b40cd83362ddc14f40cb95ea002205ec21d0011009650c847f0c0e02f416e8117010211fc426915f019a17ac22980b103d2032c0ce82310049032e0c283190222032c0188f011d3652f40e88ecc819710d40658d91297a12ac6c3847a81970324a28814318e902f605e82dd022e020442680cd0f0211d4a5e84c9019503368af8027006d023e0668a6d08820544047812f026a10bc4a2817705b6067a047c0c11432016c65a8aa5011e177c38e86952462080c561408f82a2030450c8ac3196a2a940668a6d081e211c421805b06ca48dc4a280a7076214840d685d30c7a10f407e85f528aa484c94d850f0a2215ec3498697011e1c6c3b386650a99080e909894482a318745c540cd859e2a640a885e7088210c41b282b715860334166894519b60b2c101827d070103361b28ac308820b2c1668945019a1654a29843d20110336060805b196a2a941d88ac30bbe1c6c3b282cd128a06a416583450e461a2438f86d7014e082c31e83770bae152c066925b21c21a8c5cf94530ed5080e06081a900b618f44f980a5016232d455283b10bbe0ddc11995452a8e1c8c38d92b50d121d9435980cd0a961b0498141f9a4b60b4c0bc403780ce00dc12083f107d607e4234905e83f3019c1f18240809b)))) (q (q (ReplayFast.packedGroup 6 0x8c0e985a306820f0c0dd92d701260194318959a8047453c8a585d5048e15ca00dc037023a021200bc1c500290016259801701220364002807125f20c6408e8023003a006c01782c700ea013438481630d6a032419f8226805f4be40388351000a005c25985970122036404a84c7023a008c0178319003a006c00a92bd036500be18c801d0036457c00a92bd043a003c0c6819b088e11cc8d9872923ca064c0648033246210ca011c4b3002e02540488597000a01c41a892f905960b4c16d82dd002a4af410e818d033646cc0078b3108e60d0c18c805f017a2cd200bc00500e20d4425992f9023a05940a5801705960b4c16e82db002a008caa0956b0c964b4c0c6800d043a1434090838d26320132011c015257a0f1c001802319e206f40194023a57a0c64022805f020a0784a5981d70091005e0028017023a01c400284eb06a212cc18f8023005e00948af8ccf05c100be18c801d003600bc13c80810d6a479407182df0302188423292bd029d00be02687c90ac1008e18c811d00e2001400e801b06a20b1c16782cd002a020495e804d01a2005400284b3023a052caa0864b056206342b7811b043900162598023012a0bf400284850122131c021819b2139008e17e807100060c640028031013619041a88485257a082c2db84eb09664be426c805f23fa00bc21186ed0de61b7c3b3854d0a36148428e846d06ae09fc4e88461080e06c44ca89cd148e02348c4400585fa01c41a88015257a000c04f879d000a0ad41558023014606c417a86f50d3202a402e80a68153009416f80dd037a036c0a984352395029e1708ccf0209008e2df8071096611842368b850045028e0388351000a0ad415591a3003a005495e8003013e1e7402e80ad004a0b7c1fe80f701b60a641188b2880bb157400e4005815e00542598005008702542cb821c800b001412b80af00e20d4400a92bd0006027c3ce84b325f213ac2db82dd00ba063c0548b9d0c160a5416d80a3078e02c417a956b0dea10d405e8699015a010c07e9451019211ea02ec2dd04ae005495e80030aae0b2c05382db016255ac05e805d071a02b406080fd0087259402140c1a162061423d8fcf0192386205ec3c70167000c21a8049817a02cc02483b112bd02f631f82fb05c603f42ce836702fe05f416887c7132d02c6082861901b6068c097859c814f062caa081050c7e0bdc37a869905b6029a002c07106a2005495e800323460acc16e956f03160b2caa0810505b6078431f81bd01b60d9c00240af80e20d4400a819b042e02c4057956f0e8102c604f807106a2005410d818d257a1e74259801d056a13ac2db954106ae0342057c07106a2005410b819b031a4af400184b305b60b2c13382dd18ea1bd434c80a72a820244965862a814f06f406d81e1239629e204fc273008a0bf400a80410102023e10b80a30dc1023699986f50dd61a6421e85d106463c8c1f482d480e304740384085803a0d0c6964071811612cc04785bf013e01c4042817b03861dec165860f011a12cc04281472ad62b74688819b0179023620e81d718b6110456e407180e2022c04785b70b7e12cc0e1808c80e3022c04785bf00e212cc00480850ef645d4155409f8116023c0a38867004a0b74167801d013e032c0618d38813f009487c809f21ee2b7204fc025049a2b72047c86706864be4007408d8e8a0b02038c4b3023a01c203cc20d186501d626384810d3d01c617e808b01fe0ca2032c2eb00290186061844f02b1017609c808c80af3ccc7b28f69086e38da02ad1330dc1010615a80af055500e6007903d1eba01049734023a902063a010c00f04ae29ec86f82cb007242c403c85b124ad006e02f92e08007000c54380030042108402b80d50036017455080a700462af416e80dd059e007453582e5026a169c349871b0cce3264089832f2ade2aaa011c023003a000c09e802100ba04fc06a8aa1014e108432f86810d2a10f407e80548047008c001813d022e0352011c2570006035402e8aa1027e00842108057027a01bc01182aa80bb000c06a813d00de000c010842101aa04f407e805d14aa0464096868b22921b6c0ed851313e101568e482cb14d50086001894105b6000c01080d5027a01bc08882ab035a015402ed1cf1555015609f8aa100ae0354011cb45065e468c555402180062a1a00dcabb0007000c00d813d00de0922001c0b100aa006c00186f91271000e012801b00a610f400d802300aa02c40aa802500a618f4001807f01fa01742208a851506174409b80210af210aa010c31908ea0664a758101004101766c9808104ae491c6d4405580362a2a001c01b027a192c02a80b1006211c41c68015075a000a02dc01503ba071c5c2837b0f11015602d8055003655046c581b52921016e00d805500b604043258471016211044338021023a181202dc01b00aa008c09e95410312062c0da803101621e5402d8df30a8637d202dc045021252cc0798e2c80ab006c03f404ba2d63fd201ac521219d008e0df801b80360094011805b00aa019405881ad006a1be4aa08061031604dc025810f18ee251c03a83bb014e48e439d869b05ce1d2402e8cd50039016e05884412ad600d602d801b8036043c076813d013e006c08780b1196a18f45578aa90c961be4ab5954100de24fc0c6803500e2005429c83ad14c6) (q (ReplayFast.packedGroup 6 0x1ac01d801b000a0054155828b05120a1c03e804501ca172405a883b190e1b947a286e280fb01ac01d82ab050e006c0028049011e01ac01d82ab050e007400d800504be01f2047c02b006901f6011803480d700ec00e801b07c200ce00280491a5a01f401992e104be39bc03590628077006c1338257000a0c641698015041600ec01a808d80922e540fd906122d63faa042c08507e20be2011c0490045012e024806903f6012a01ec03d03ea0e5201ec0491b69008e01181fb1b0500e602490e7006a4a9ca0c94a703d5003606c800d0201006e01e826d0036319400d82fd002a00f407285ab04da0124144828715ea023416686e1056a354c87681cf04361234236914b06be00e2046c425007900e60248f730c9600d40618f9a803700f413680e50092006c18182c7043e0b5c6a990ed0fb21234243814b006a439c89e92a6803700f4136801b217214c4955848d090e0b3c01c808d001a0242046c0490f56023201cc0490a66171cad080388037005401e826d01260254047801b0101024e00a803d04da024c04ac21705260f3a049c015011e04740458d2306910046024800f268200d404288072a2e0044693408f80920236a84803480e301241b1403d80e20234024879d06c60234038826f18ca023417e8015041601c43ce826f00920a1c01a88091b7636c4044925b0d8a19ec3808b1f009200f4a8e93e912c10236038811d009209bc2b5942b01d215e40468301006a010c10f82f923b62e02046c071023a01240018035172a019402482e3001e00cc0fd906102ae3faa043c50502064622042c049225d01c659e807100c64b9a03ac063006901c659e803505fa099c00e807103f607d400a81f10bd23eec12f8eac80e301246c5825f1bed01b635190e100cd01a66bb8df524b6370a033ce61207607e47f14065809202fa02fc91900322e2202ec25f17a1016693a805903ee08e2025d07d009639d202ccf9103ee3f7a027c1ff2a5231d2024c0670502044201ac04900b200d416b89148093016402789e500b206e402c8035043e007c03280a502aa0164024809b00ba035c1cc803505d2148c90986932292199c10a8113023207644c689d505460da405b405d80b200d4027805d003e017c03680a50fe20e6404d82c71332350403480fd077901a6052852305d218f403480710d9a1b9c3be8087042a435410240718d32061c09391c880db016401a8065826a0b1c4cc405f82aa339202ec21f006901668af8034809300d44db89b105a60bf40f98774806b01640d58ccf00ca017402c81ab0006013c02f80491216026c0d7920d0de61d9c376864b05c655ac5c58435122624ec928853f006a0ec40364035813600d4036c90f021e2442024c04f000601640d5805d00ca017c04d81af241a0054325806d171601d4038870b0de61d9c04d8049139901d604d83b100e21c2c4e64071875a043c1b281c913a501b6027800300b206ac02e806500be026c0d7920d002a01b40d38cb5011a26d2036c00300da32d41d68365039226d2036c6f30ece000c04d80491365017e48d809b035e483437a86990c96017cab54065809e272c00a8065020e4af44e089b080cb000c0d7805d08a61f9c3f1809b241a1bd434c86f10dae1904032806d149e025c04c807100d203f41888f23239204c44e189930caa0b2c66d86a3003a08bca9e826080e3000c0d7805d0136483437a8687019e05fc2ce406d809e3242032c003035e026c0278c910c25017e5c584350156277a02ec0590356192c00181af009e017419583170292000c5c5808d00d901760d58ccf00b3016406b89b7138a278c4ea803f06720014006802706b5016602789d5136e026c00181af241a1bcc3b3813b13ca06e402489ce809f00944e282dd05b20b7c00e804f056a190c01280590006245411889da809f0b64167801d000600941cc809b241a1bd416f8111037224544cc80fb02520572021c03705a6193410f95090b862c8c02781ec803f010c00f404982e200d2021c015008601bc17e8110808700548af82be807f050c1ba833906b2109c5b9831f007d00be169801480473a8475981f51b29007e00a915f12fd006e00680d9000a0f5c69f801d02aa05d416690ed02c62b442328c4101120fb47f7400d800a13ac08e8037003600340c0816f02ea21fc16d82cd003a348c00f861f00464d240178af5043a095407b80cd049a1fda017c08f0301008e002801b17be003200fc0050b8a1d442cf8492801b003401b811d1a46059400d84f1000a008c00a82d305b2193419487510a1a007c87382548047001401b835b001a0474691801b09d6087c01187510b4655dc1a08643005e124402184d1019a048c76281bb0345010e10f81650f6e14c410e819503361e8c6198257181a0e5c07b9202805f047401187510c8655dc10f800d1a4613ac2788005070a1edc10e8065033630cc6068125162203dc8274023806e00141ad800d023a348c0b284eb2296144c65191511601007e248849506fa116c249400d806e059408e84f1000a457c32582b103a60054006835b0a262daa00dc023003600dc08e800505ba013416982db008e007c0e9844a803f001401b835b002a047469184eb229e452c35b821d0a26007c15880f08047047400d803705a6005442282db05ba348c02684eb09e200141ad83970722) (ReplayFast.packedGroup 6 0xc640018031003a012485882ff21fa1a8c870802303b21a9c3ae86ab0cf61b3c63a86ed0dbe004400b81fb012a02642a18020802f006c0278073013d0046024807701a5002612b803500360bf400a800900221e7486f82ab0b6e16fc00c817500aa47dc14680168033502c00440178416001c00d804915ea03dc211808d264244e42018f868023095c00482fd002a082c01a81cb039a006c0088017186a0aac2da940b00aa0a3401e401784ae002417e8003006a437c15593c925663d142d285ad0a160bd437a869901ea0bf400a820b000e006c01d828d00aa0b843d1845319b604bc37481608023095c00482fd002a011404b90de801300443ce8008802300d4008801902aa00d417e82570556012402380150416001c00b821703ce0a340a08b5501f20d8c5644019804a30d400c825705fa001c00d804905c2336c2e6809b1e2607ec2ee8d92802300d401282fd002a082c12b84b5186a0aac00c85bb0b6a00440aa801700b312d42028b84802f072c00d80491b76202406f805880230bf400a801b05c2016ca3e917506f5002617e801504160172003c04900124d0400380350022095c9238065023a34fc03690fc8023001c01a80330012005c00d8049003a024407a801100d2082c038811d03aa058c5688061194a06da034c033003a0244024818122e2439c499401180920be412d80108013001c00b8049000a0c7c00480350066542402180150416085c01c8257012205140404009800a001c01a80330012095c169817900710026002801d012201ac03e40078012001c0a6820b006a0a9400b8257248e0124139827500ea34fc25886a321c201a40fa80a080eb005c0048007029a0a9401a820b000a012413990b104ae09d417f90fd0d46438493f80238092008a003c00904e609d4003807481431c3402483b71f72496c72240078092002413990b104ea095c923800505fe43f4355867b006a18ac13e8031000e034c04a81fb01924ce48054007809242c412b90fd0d4e1d7435186cf21c2001400d807703f22b9c04f81fb000e0e346e2409f9fbe403441a8ec0800f01240fd8543000e2e8c6e44077809242c412b8f110b62150c03b8e8b106a38a203bc01b0a8601dc72d40239b6236ec92d88088013435c00e801705fa0024105809f0f3a16dc2df84f109d6017463280230a32085c10c8b850dc20d5c23082e080473194011809f0036435c00b85b70092032c5ff82a1023e095204fc02300e2005a043c2fd0c320b0a01ec0491b6200f46dd8d5f1011008e86b8035002e0c7c18e8005003a072c02482fd0012082c04b8025003216ec2cc87cf03ba36c46dd8809010e008a04bc01b18ca502c41785a5046e0152046c01b1fba096c803405d8036017418a8581030a096c2018e1e80cf496405c91cc807701246d88dbb1012100c01540258036012468381fb02cd005e0128257002e01241698015041600d401c8005023a4d0469f90fd0d461aac87087010636019a01cc049011a003a012c049004a007400b801b006a00e401d811d0e1207540b18ad1036e1c0c33e806100e701bc039406180363fbc12d8fd8807700cc0e68049268201945ca80430636005437d820b21c200ea01cc01d006602440e680492682022c0328b9506361bec8708061043e457c16b803880c3022c00a820b0077025c8304025802e00740128035006701240fd800e804b0014048933100f9005e00b80050f3a00cc17e801702021e740028009003a00ec0128009002e00143ce808b003a00ec17e8003037e47f437987670dea1c8437586410b6e136400d8013837e0e5c95e879502ea030c05580130a9900ee00d84c8806709cc03a4025974a2ee4a3240178012082c024801704ae09cc13a90b105fe43f435190e1014a005c16e82cb04ea0b6c12b800904160bf40248025054a00d4019859b064a2022019c319014e4af40cc83c7006a014cab580b30061009600b827304ea0124858825705fe43f4355867b05ba0b6c01d8009006a0c640508030802f002400b8ba521ae00cc17e8003037e47f4377876f0dea1bac00d8397072210d41b2802502e605d42248c650146130487b4025804a014c0df864105c2336c0309541033206242bc83cb0f4501864a6922f15c500ce63290f70d6a017c051402580324daa00bc00905fa02a486b8017000606fc8fe86f50e421bac00e801b072e4af401a80ab00c205d40d281fb0065005e00e8049004a006416f8643013e32047b990e70b42005c6a1803481570b8466d8053037e0e4495e8365077e177c4a4922f15a502a600490d7014e1be432582fd00361e54ab59541014631941c6818b096a16d402d85b2814f0c6495e8035018600c2052d247009600d201dc035037e00245d2831905fa000c0248273216200c405380cb0a720ea405281d9071a00ec02740a7ab4e1d02052c0cb0a720ea405d836500de0efa051c01d00360124a098d0703f600d204fc01b00922ef204dc45d004a115a04cc04924da14542a18dca812f496c7f54095809216f41fa8d9681270124a858d7e800f001c6e740918036097408e93c2811f006c9738ad080fb006c622406ba7ba165201dc5431afa2f249828dcc8067006c02481331b1d006e00d856b007601f200dc06b0076007400d82fd00660b5c64a406b807601ac2b5807d80362f3c00c926880d7))) (q (ReplayFast.packedGroup 5 0xbf401382fd0001002e00380571ed500061b1800b0012095c015831f063a0ad416f836100021ad46299349021a03846608011165616ec2da8599069e1f3c1d183a702d60e4a008c2570d6a0c7c0868cc1269220bc18e92b30aee47941c991930676310a000c3610056002c00482572462008415a82df063a0c7c008805f0b764f6c2cc87cf00320e3403c816d02e60004a12801480330e4c8aa811507460092008c00700321ae400880c7007e0342008c0070022077a015c00b0012095c010836100560114020402b800e00ac580833901ee1ae2015cccf10e20abc5328b04804b019c15540218016002412b8015056a0aac10582170b4a0a1c146805516aa00842dd80588047001c9b6400b85fa002412b8081000e00bc00a820b000600c4012800904ae31d437886d7006a31946dd88091b62496c3628701163e53c401186070016151c5e74023800e00d40048023005608bc1fa826080630bf4003801500060094004825718ea1bc436b803101ea09941308579045e0ad406e8f452566014410e4031800e00541058025216200d46dd8db9101236c4282925b23121afc5e5815b0d623604a028e8e804b002464f82fd03ba00940048257005e4f1c011800b06c5008e00a820b0012008ca09402f98720022012c0070012095c17e800318ea1bc436b802501ba00bc07a826104ca08bc2bc92b30f4645a4071402f8012095c17e802501ba005410b820b03ba319414385a5051a00842dd956b010d009617e800904ae00943718363002a085c5c8402585fa002412b82ad051e42d400a820b03ba1d34010c0210047001c03d8581062a3f4c69c4021800e36bc6c083fb1b51006e00381850be23a7a00cc007032d00260048034802f001c35c4011800e4db40958ea31d1e0a5c74d4009850200741398275005e082c85880190012004400b808924b61b1433d806f013900660038daf07ea360200bc00702563a42008c007001b04ac7514009800e04ac70c4007801a002400d8049000e001408e8ad11a7e1c24047816300220182003c035001201245ca8007001a00cc03e809123d201940e6800f1fd600460378b74801b00d40088009023a006c00e82db009a003400280170fa60c84073919921fe566a00bc04901090046004801d005e082c01c80348013002400e82730022001401a827500c500460048035002200741398275009242c417f90fd0d46438417e80150416491c02540118012007417e8015006a082c1398049216209d417f90fd0d464384011800700220a942cd801700920d84284401780920254049916b0382373a008c03505fa00541058009003a09cc13a862b04fa) (q (ReplayFast.packedGroup 4 0xd427f8110800f00b4001c17900020444012802f00463f4c01440018002002c17e8009265a00d404585b702f2000c00284d9000e03d40d782f50de21bd437986bb0dae1bac39087670056008400d850903b208bc0df803717fe190470680128017003408e800b001a001401883f10029002e17e8027000e007400680050f3a34fc07a84d902f2000c44e801f02aa05a40ba82cd02de00cc53d8035259e09f427585ad00160bd418d86f10df61bfc35d86d70d5e1d74010801903ca076401b803901d6003c00b93710021007ea058007801a1e7400280068027095c009801e8073095c0e74007800e16e201bcaf5003d00ce12b8c64803b09cc00e4031800e3d32017c0071c6900ae00382008053001c7a94025800e3d6a011c0071e61008600381fc8037001c1304019800e099200bc0071edd00560038f5c8023001c79a400f800e3dc2006c00d000200da006c001000e003c7ac8f5b1e6238d40418f53093a03ba000c0011e2a0bf400a8001037e0044017800900325034011800d0a86005a00cc8b104ae00644179349008a1ad40148cc115b9006616f805304ae455400680190b6a017c2048adc8033001c5a5801a801b001c0068dac802b0044667802e8023002412b8081000e0004004825712c23a84751800712c206fc2a18e9a8003) (ReplayFast.packedGroup 1 0x2002c00480030002002c003803500fe010c1638005023a040469f800d00de00bc0118b75006100361d28d2c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35674 : (runProg 6 (evenMask 217) (s35674,get4 s35674 0) p35674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h42 h44 h76 h84 h86 h88 h94 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2242 44)
  have u43 := (R u44 (R u42 (R u12 Z2246 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2255 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2257 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2258 12) 42) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4326,(R (R Z7470 u85 85) u104 104),(R u1 Z3 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5484 u48 48),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨Z3215,(R Z6861 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4690 u43 43),(R Z7768 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1361,(R Z5709 u36 36),Z1361,Z1361⟩,⟨(R u49 Z2524 49),(R (R Z6304 u28 28) u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R (R Z7019 u70 70) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4894 u48 48),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5803 u38 38) u43 43) u48 48),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2700,Z6588,Z2700,Z2700⟩,⟨Z3639,(R Z7152 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z734 15),(R Z5224 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1917,Z6018,Z1917,Z1917⟩,⟨Z2983,(R Z6731 u82 82),Z2983,Z2983⟩,⟨Z3880,(R (R Z7277 u82 82) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4422,(R Z7598 u104 104),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5547 u36 36) u48 48),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2329,(R Z6170 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R Z6889 u28 28) u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4764 u48 48),(R Z7831 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1393,(R Z5728 u48 48),Z1393,Z1393⟩,⟨(R u49 Z2544 49),(R Z6402 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7050 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R Z5093 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1754,Z5831,Z1754,Z1754⟩,⟨(R u63 Z2814 63),Z6627,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R (R Z7176 u28 28) u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5259 u38 38) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2003,(R Z6050 u70 70),Z2003,Z2003⟩,⟨(R u127 Z3049 127),(R (R Z6752 u28 28) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3998,(R Z7330 u118 118),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4542,(R (R Z7653 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z1264,(R Z5579 u60 60),Z1264,Z1264⟩,⟨Z2376,(R (R Z6208 u82 82) u104 104),Z2376,Z2376⟩,⟨(R u63 Z3273 63),(R Z6919 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z353,Z4821,Z353,Z353⟩,⟨(R u94 Z1480 94),Z5751,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2609 49),(R Z6463 u28 28),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z7079 u85 85),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z645 79),(R Z5144 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1800,(R Z5870 u48 48),Z1800,Z1800⟩,⟨Z2870,Z6660,Z2870,Z2870⟩,⟨Z3749,(R Z7217 u82 82),Z3749,Z3749⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5279 u38 38) u43 43) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2102,(R (R Z6076 u70 70) u104 104),Z2102,Z2102⟩,⟨(R Z3118 u108 108),(R (R Z6781 u28 28) u85 85),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z4135,(R Z7377 u104 104),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4606 u38 38) u48 48),(R (R Z7685 u28 28) u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5621 u38 38) u48 48),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3324,(R (R Z6972 u28 28) u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z434 65),(R Z4863 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1549 94),(R (R (R Z5777 u36 36) u43 43) u60 60),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6546,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3591,(R Z7115 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z694 u30 30),Z5167,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5978,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2927 49),Z6706,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,(R (R Z7250 u82 82) u104 104),Z3817,Z3817⟩⟩,⟨⟨Z940,(R (R Z5307 u48 48) u84 84),Z940,Z940⟩,⟨(R u42 Z2142 42),(R Z6104 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3163 127),(R (R Z6822 u28 28) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4214 u36 36) u84 84),(R Z7422 u85 85),(R (R Z4214 u36 36) u84 84),(R (R Z4214 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4354 u48 48),(R Z7485 u85 85),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),(R Z5528 u48 48),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2238 u108 108),Z6146,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3224 u118 118),(R (R Z6867 u104 104) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4707,(R (R Z7780 u104 104) u118 118),(R u1 Z200 1)⟩,⟨Z1370,(R Z5714 u36 36),Z1370,Z1370⟩,⟨(R u113 Z2529 113),(R (R Z6322 u85 85) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z7034 u70 70) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5062 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5807 u38 38) u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6599,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R Z7157 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z742 79),(R Z5232 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1922,(R Z6024 u118 118),Z1922,Z1922⟩,⟨Z2995,(R Z6736 u28 28),Z2995,Z2995⟩,⟨Z3886,(R Z7289 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4462 u60 60),(R (R Z7616 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5553 u38 38) u43 43),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2341,(R (R Z6186 u28 28) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z6898 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4776 u84 84),(R Z7849 u118 118),(R u15 Z317 15)⟩,⟨Z1433,(R Z5738 u43 43),Z1433,Z1433⟩,⟨(R u49 Z2548 49),Z6416,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3493,Z7055,Z3493,Z3493⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5107,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1761,(R (R Z5853 u43 43) u48 48),Z1761,Z1761⟩,⟨(R u127 Z2834 127),(R Z6638 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3691,(R Z7184 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5264 u48 48) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R (R Z6056 u28 28) u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6760 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4014 u38 38),(R (R Z7336 u28 28) u104 104),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨Z88,Z4550,(R Z7664 u28 28),Z88⟩,⟨Z1273,(R Z5583 u48 48),Z1273,Z1273⟩,⟨Z2383,(R Z6220 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3295 127),(R Z6929 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z366,(R Z4843 u43 43),Z366,Z366⟩,⟨(R u94 Z1530 94),(R (R (R Z5757 u36 36) u38 38) u48 48),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2623 113),(R Z6472 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7097,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),(R Z5149 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,(R Z5954 u70 70),Z1813,Z1813⟩,⟨(R Z2882 u24 24),(R Z6668 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3771,(R (R Z7225 u82 82) u118 118),Z3771,Z3771⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5283 u38 38) u60 60) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2125,(R Z6086 u70 70),Z2125,Z2125⟩,⟨(R Z3122 u108 108),(R Z6789 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨Z4158,(R Z7382 u104 104),Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4618 u38 38),(R Z7741 u104 104),(R u12 Z146 12)⟩,⟨Z1317,(R Z5654 u38 38),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R (R Z6978 u28 28) u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z446 65),(R Z4867 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5783 u36 36) u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2679,Z6556,Z2679,Z2679⟩,⟨Z3596,Z7131,Z3596,Z3596⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5179 u43 43) u48 48),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1892 u38 38),Z5991,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6711 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,(R (R Z7255 u82 82) u118 118),Z3830,Z3830⟩⟩,⟨⟨Z961,(R (R Z5312 u60 60) u84 84),Z961,Z961⟩,⟨(R u42 Z2146 42),(R Z6112 u85 85),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3175,(R (R Z6827 u28 28) u118 118),Z3175,Z3175⟩,⟨(R Z4222 u84 84),(R (R (R Z7427 u28 28) u85 85) u104 104),(R Z4222 u84 84),(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4386 u38 38),(R Z7569 u28 28),(R u65 Z19 65)⟩,⟨(R Z1150 u24 24),(R Z5536 u43 43),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,Z6156,Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z6879 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4726,(R Z7800 u104 104),(R u65 Z233 65)⟩,⟨Z1377,(R (R Z5719 u38 38) u43 43),Z1377,Z1377⟩,⟨(R u113 Z2534 113),(R Z6336 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R (R Z7038 u82 82) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5067 u43 43) u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5813 u38 38) u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,Z6608,Z2764,Z2764⟩,⟨Z3661,Z7162,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z746 79),(R Z5247 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6030 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R Z3012 u106 106),Z6742,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨(R Z3939 u38 38),(R Z7294 u85 85),(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R Z7632 u118 118),(R u1 Z38 1)⟩,⟨Z1236,(R Z5558 u38 38),Z1236,Z1236⟩,⟨Z2345,(R Z6196 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4782 u60 60) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5742 u43 43),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2569 113),Z6439,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,Z7064,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z619 15),Z5112,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1786 u36 36) u43 43),(R (R (R Z5858 u43 43) u48 48) u60 60),(R (R Z1786 u36 36) u43 43),(R (R Z1786 u36 36) u43 43)⟩,⟨(R u127 Z2846 127),(R Z6643 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,(R (R (R Z7190 u28 28) u82 82) u85 85),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2040,(R Z6066 u70 70),Z2040,Z2040⟩,⟨Z3068,(R Z6764 u85 85),Z3068,Z3068⟩,⟨(R Z4034 u48 48),(R (R Z7341 u28 28) u118 118),(R Z4034 u48 48),(R Z4034 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4568 u36 36) u43 43),(R (R Z7670 u28 28) u104 104),(R u1 Z104 1)⟩,⟨Z1285,(R Z5599 u38 38),Z1285,Z1285⟩,⟨Z2390,(R (R Z6227 u82 82) u118 118),Z2390,Z2390⟩,⟨(R u127 Z3300 127),(R (R Z6936 u70 70) u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4853 u43 43),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1536 94),(R (R Z5762 u36 36) u43 43),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2634 113),(R (R Z6486 u28 28) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,(R Z7105 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z660 79),(R Z5156 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1847,Z5959,Z1847,Z1847⟩,⟨(R u88 Z2892 88),Z6691,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3794,(R (R Z7230 u28 28) u82 82),Z3794,Z3794⟩⟩,⟨⟨(R Z886 u22 22),(R Z5291 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z6094 u70 70) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6806 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4182 u60 60),Z7394,(R Z4182 u60 60),(R Z4182 u60 60)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4636 u48 48),(R Z7753 u104 104),(R Z164 u36 36)⟩,⟨Z1324,(R Z5669 u36 36),Z1324,Z1324⟩,⟨(R (R Z2501 u104 104) u108 108),Z6283,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3357,(R (R Z6994 u70 70) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4872 u38 38) u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5787 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2687,(R Z6564 u118 118),Z2687,Z2687⟩,⟨Z3616,Z7136,Z3616,Z3616⟩⟩,⟨⟨Z710,(R Z5183 u48 48),Z710,Z710⟩,⟨Z1899,(R Z6002 u104 104),Z1899,Z1899⟩,⟨(R u113 Z2955 113),(R Z6715 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3854,(R (R Z7263 u82 82) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R Z967 u84 84),(R Z5460 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6123 u28 28),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3194,Z6842,Z3194,Z3194⟩,⟨(R (R Z4239 u48 48) u84 84),(R Z7445 u85 85),(R (R Z4239 u48 48) u84 84),(R (R Z4239 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4403,(R (R Z7576 u28 28) u118 118),(R u65 Z23 65)⟩,⟨(R u88 Z1162 88),(R Z5540 u60 60),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,(R Z6163 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z258,Z4757,(R Z7827 u104 104),Z258⟩,⟨Z1388,(R (R Z5723 u38 38) u60 60),Z1388,Z1388⟩,⟨(R u113 Z2540 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7044 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5071 u60 60) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1712,(R Z5825 u43 43),Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),Z6619,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,Z7171,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5254 u48 48) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R (R Z6035 u70 70) u82 82),Z1977,Z1977⟩,⟨(R Z3016 u106 106),Z6747,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3978,(R (R Z7300 u85 85) u104 104),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4520 u38 38),(R Z7649 u28 28),(R u1 Z42 1)⟩,⟨Z1248,(R (R Z5573 u43 43) u48 48),Z1248,Z1248⟩,⟨(R u42 Z2355 42),(R Z6204 u82 82),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3263 127),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4815,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1464,(R Z5747 u48 48),Z1464,Z1464⟩,⟨Z2594,(R Z6454 u28 28),Z2594,Z2594⟩,⟨Z3508,(R Z7069 u85 85),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z630 15),(R Z5138 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,(R (R Z5864 u48 48) u60 60),Z1796,Z1796⟩,⟨(R u127 Z2852 127),(R (R Z6648 u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R (R Z7195 u82 82) u85 85) u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5274 u36 36) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z6071 u70 70),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z3108,Z6775,Z3108,Z3108⟩,⟨(R Z4123 u84 84),(R Z7360 u118 118),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4586 u36 36),(R Z7677 u28 28),(R u65 Z118 65)⟩,⟨Z1296,(R (R Z5608 u36 36) u38 38),Z1296,Z1296⟩,⟨(R Z2397 u106 106),(R Z6232 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,(R (R Z6964 u70 70) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z408 1),(R Z4857 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5767 u36 36),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3569,(R Z7110 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z682,(R Z5162 u38 38),Z682,Z682⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5964 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2914 49),Z6699,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3810,(R (R Z7235 u28 28) u82 82),Z3810,Z3810⟩⟩,⟨⟨Z917,(R (R (R Z5301 u43 43) u60 60) u84 84),Z917,Z917⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6099 u70 70),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3152 127),Z6817,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4202 u84 84),(R (R Z7411 u28 28) u85 85),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4680 u43 43) u48 48),Z7763,(R Z189 u76 76)⟩,⟨(R u94 Z1333 94),(R (R Z5694 u43 43) u48 48),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2509 49),Z6290,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R (R Z7002 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z465,(R Z4877 u43 43),Z465,Z465⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5792 u38 38) u48 48),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2696 u84 84),(R Z6575 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z726 15),Z5191,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1906,Z6008,Z1906,Z1906⟩,⟨Z2965,(R (R Z6724 u70 70) u104 104),Z2965,Z2965⟩,⟨Z3874,(R (R Z7272 u82 82) u104 104),Z3874,Z3874⟩⟩,⟨⟨Z980,(R Z5472 u36 36),Z980,Z980⟩,⟨(R u42 Z2154 42),Z6132,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3203 u30 30),(R Z6849 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩,⟨(R Z4251 u84 84),(R (R Z7461 u85 85) u104 104),(R Z4251 u84 84),(R Z4251 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u38 38),(R (R Z7471 u85 85) u104 104),(R u1 Z4 1)⟩,⟨Z1037,(R (R Z5495 u43 43) u48 48),Z1037,Z1037⟩,⟨Z2231,(R Z6142 u104 104),Z2231,Z2231⟩,⟨(R u94 Z3216 94),(R Z6863 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z194,(R Z4694 u48 48),(R Z7776 u104 104),Z194⟩,⟨(R Z1364 u28 28),(R (R Z5711 u36 36) u43 43),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2525 113),(R Z6310 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u42 Z478 42),Z4895,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5804 u38 38) u43 43),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2706 49),Z6591,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R Z7154 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5225 u36 36) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,Z6019,Z1918,Z1918⟩,⟨(R u42 Z2984 42),Z6732,(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3881,(R Z7282 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4426,Z7604,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5548 u36 36),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2330,(R (R Z6174 u82 82) u85 85),Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R Z6891 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4773 u84 84),(R (R Z7832 u104 104) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1421,Z5729,Z1421,Z1421⟩,⟨(R u49 Z2545 49),(R Z6404 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R (R Z7051 u82 82) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),Z5104,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1757,(R Z5832 u48 48),Z1757,Z1757⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,(R Z7178 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z757 79),(R Z5260 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,(R Z6051 u70 70),Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z6754 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4002,Z7331,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4545 u60 60),(R Z7657 u28 28),(R u65 Z65 65)⟩,⟨Z1265,Z5580,Z1265,Z1265⟩,⟨Z2377,(R Z6211 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3291 127),(R (R Z6920 u28 28) u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z354,(R Z4822 u48 48),Z354,Z354⟩,⟨(R u94 Z1483 94),(R Z5752 u60 60),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2610 49),(R Z6464 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,(R (R Z7080 u85 85) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z646 79),Z5145,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,Z5883,Z1808,Z1808⟩,⟨Z2871,Z6663,Z2871,Z2871⟩,⟨Z3756,(R Z7218 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5280 u38 38) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2109 u43 43),(R Z6078 u70 70),(R Z2109 u43 43),(R Z2109 u43 43)⟩,⟨Z3119,(R Z6783 u85 85),Z3119,Z3119⟩,⟨Z4138,(R Z7379 u104 104),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4610 u38 38),(R Z7686 u28 28),(R u65 Z130 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5628 u48 48),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6246 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z6973 u28 28) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4864 u36 36) u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5779 u36 36) u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6547,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3593,(R (R Z7116 u28 28) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R Z695 u30 30),(R Z5168 u48 48),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5980,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2932 49),Z6707,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z7251 u82 82),Z3823,Z3823⟩⟩,⟨⟨Z941,(R (R (R Z5308 u48 48) u60 60) u84 84),Z941,Z941⟩,⟨(R u42 Z2143 42),Z6106,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3164 127),(R Z6823 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z4217 u38 38) u84 84),(R (R Z7424 u28 28) u85 85),(R (R Z4217 u38 38) u84 84),(R (R Z4217 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4366,(R (R Z7486 u85 85) u118 118),(R u1 Z9 1)⟩,⟨Z1129,(R Z5532 u36 36),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z6147,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6868 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4710 u48 48),(R Z7781 u104 104),(R u1 Z201 1)⟩,⟨Z1371,(R (R Z5715 u36 36) u60 60),Z1371,Z1371⟩,⟨(R u113 Z2530 113),(R (R Z6323 u85 85) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,(R Z7035 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5063 u36 36) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5810 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6600,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,Z7159,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5237 u36 36) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6026,Z1923,Z1923⟩,⟨Z3002,Z6738,Z3002,Z3002⟩,⟨Z3895,(R (R Z7290 u82 82) u118 118),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z35,Z4466,(R Z7617 u104 104),Z35⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5555 u38 38) u48 48),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2342,(R (R Z6188 u28 28) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4779 u84 84),Z7850,(R u15 Z320 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5739 u43 43) u48 48),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2549 49),(R Z6423 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,(R Z7056 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5109 u43 43),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R Z1762 u106 106),(R (R Z5855 u43 43) u60 60),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2837 127),(R Z6639 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3692,(R (R Z7186 u82 82) u118 118),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z761 15),(R Z5265 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z6062 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6761 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4018,(R Z7337 u28 28),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4553 u36 36) u38 38),(R (R Z7665 u28 28) u118 118),(R u1 Z90 1)⟩,⟨Z1274,(R Z5584 u60 60),Z1274,Z1274⟩,⟨Z2384,(R Z6222 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3296 127),(R Z6931 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4845 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5758 u36 36) u38 38),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2624 113),(R Z6480 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,Z7098,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z657 79),(R Z5152 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,(R Z5955 u70 70),Z1814,Z1814⟩,⟨(R Z2883 u24 24),Z6671,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3773,(R Z7226 u82 82),Z3773,Z3773⟩⟩,⟨⟨Z878,(R (R Z5284 u38 38) u84 84),Z878,Z878⟩,⟨Z2128,(R Z6088 u70 70),Z2128,Z2128⟩,⟨(R Z3123 u108 108),(R Z6790 u85 85),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z4170,Z7385,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z147,(R Z4626 u43 43),(R Z7750 u104 104),Z147⟩,⟨Z1318,(R Z5659 u48 48),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z6979 u28 28) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z447 65),(R Z4868 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5784 u36 36) u48 48) u60 60),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2681,Z6559,Z2681,Z2681⟩,⟨Z3613,Z7133,Z3613,Z3613⟩⟩,⟨⟨Z704,(R Z5180 u43 43),Z704,Z704⟩,⟨(R Z1893 u38 38),Z5992,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6712 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3831,(R Z7256 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R Z964 u84 84),(R Z5427 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6120,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3177,(R Z6828 u28 28),Z3177,Z3177⟩,⟨(R (R Z4230 u43 43) u84 84),(R (R Z7431 u28 28) u85 85),(R (R Z4230 u43 43) u84 84),(R (R Z4230 u43 43) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,(R (R Z7571 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),Z5537,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2316,Z6159,Z2316,Z2316⟩,⟨(R u63 Z3238 63),(R Z6881 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4730 u60 60),(R (R Z7801 u104 104) u118 118),(R u65 Z238 65)⟩,⟨Z1381,(R Z5720 u38 38),Z1381,Z1381⟩,⟨(R u113 Z2536 113),(R Z6338 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z7040 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z512,(R Z5068 u84 84),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5814 u38 38) u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6615,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,Z7167,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5249 u38 38) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6031 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z3013,Z6744,Z3013,Z3013⟩,⟨Z3943,(R (R Z7295 u28 28) u85 85),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4506 u60 60),(R (R Z7645 u28 28) u104 104),(R u1 Z39 1)⟩,⟨Z1241,Z5561,Z1241,Z1241⟩,⟨Z2347,(R Z6199 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4783 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5743 u48 48),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2570 113),(R Z6443 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,Z7065,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z620 15),(R Z5113 u60 60),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5859 u43 43) u48 48),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u127 Z2847 127),(R (R Z6645 u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R (R Z7192 u82 82) u85 85),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5269 u36 36) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z6067 u70 70),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3099,(R Z6767 u28 28),Z3099,Z3099⟩,⟨(R Z4042 u60 60),(R Z7342 u28 28),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4570 u36 36),(R (R (R Z7671 u28 28) u104 104) u118 118),(R u65 Z115 65)⟩,⟨Z1286,Z5600,Z1286,Z1286⟩,⟨Z2394,(R (R Z6228 u82 82) u118 118),Z2394,Z2394⟩,⟨Z3316,(R (R Z6938 u70 70) u85 85),Z3316,Z3316⟩⟩,⟨⟨(R u88 Z396 88),Z4854,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5763 u36 36),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2635 113),(R (R Z6488 u28 28) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7106,Z3560,Z3560⟩⟩,⟨⟨Z669,(R Z5157 u38 38),Z669,Z669⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R u88 Z2903 88),Z6692,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3795,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3795,Z3795⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5298 u43 43) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2134 u106 106),(R (R Z6095 u70 70) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6811 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4184 u60 60),(R Z7395 u118 118),(R Z4184 u60 60),(R Z4184 u60 60)⟩⟩⟩,⟨⟨⟨Z174,(R Z4642 u60 60),Z7755,Z174⟩,⟨(R u94 Z1326 94),(R Z5672 u38 38),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6286 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3359,(R Z6995 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z455,(R Z4873 u38 38),Z455,Z455⟩,⟨Z1606,(R (R Z5788 u36 36) u60 60),Z1606,Z1606⟩,⟨Z2690,Z6566,Z2690,Z2690⟩,⟨Z3617,(R Z7138 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u94 Z713 94),(R Z5187 u48 48),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1900,(R Z6003 u104 104),Z1900,Z1900⟩,⟨(R u113 Z2956 113),(R (R Z6716 u70 70) u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,(R Z7264 u82 82),Z3861,Z3861⟩⟩,⟨⟨Z969,(R Z5462 u60 60),Z969,Z969⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6124 u28 28),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3200 u30 30),Z6845,(R Z3200 u30 30),(R Z3200 u30 30)⟩,⟨(R Z4242 u84 84),(R (R Z7446 u85 85) u104 104),(R Z4242 u84 84),(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u48 48),(R Z7577 u28 28),(R u65 Z24 65)⟩,⟨(R u88 Z1165 88),Z5541,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2326,(R Z6164 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z6885 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4758 u36 36),(R (R Z7828 u104 104) u118 118),(R Z268 u22 22)⟩,⟨Z1389,(R Z5724 u38 38),Z1389,Z1389⟩,⟨Z2541,(R Z6346 u85 85),Z2541,Z2541⟩,⟨Z3458,(R (R Z7046 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),(R Z5072 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5826 u43 43) u60 60),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2806,(R Z6622 u118 118),Z2806,Z2806⟩,⟨Z3680,(R Z7172 u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z751 79),(R Z5255 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,(R (R Z6036 u70 70) u82 82),Z1978,Z1978⟩,⟨(R Z3017 u106 106),(R Z6748 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨(R Z3982 u84 84),(R Z7304 u85 85),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4522,(R (R Z7650 u28 28) u118 118),(R u1 Z43 1)⟩,⟨Z1259,(R Z5576 u43 43),Z1259,Z1259⟩,⟨Z2358,(R (R Z6205 u82 82) u104 104),Z2358,Z2358⟩,⟨Z3264,(R (R Z6914 u70 70) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z344 79),(R Z4816 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R (R Z5748 u48 48) u60 60),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2597 49),(R Z6455 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3510,(R (R Z7070 u28 28) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z631 15),(R Z5139 u38 38),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1797,(R Z5865 u48 48),Z1797,Z1797⟩,⟨Z2855,(R Z6650 u104 104),Z2855,Z2855⟩,⟨Z3741,(R (R Z7199 u82 82) u85 85),Z3741,Z3741⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5275 u36 36) u60 60) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2083,(R Z6072 u70 70),Z2083,Z2083⟩,⟨Z3110,(R Z6777 u118 118),Z3110,Z3110⟩,⟨Z4130,Z7361,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4590 u38 38),(R Z7682 u28 28),(R u65 Z126 65)⟩,⟨Z1297,(R (R Z5613 u36 36) u48 48),Z1297,Z1297⟩,⟨Z2398,(R Z6234 u85 85),Z2398,Z2398⟩,⟨Z3320,(R Z6968 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z414 1),Z4858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5774 u36 36) u43 43),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2654,Z6540,Z2654,Z2654⟩,⟨Z3572,(R (R Z7111 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z689,(R (R Z5163 u38 38) u60 60),Z689,Z689⟩,⟨(R (R Z1866 u104 104) u108 108),Z5968,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2920 49),Z6700,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3811,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3811,Z3811⟩⟩,⟨⟨Z922,(R (R Z5303 u48 48) u84 84),Z922,Z922⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z6100 u70 70),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3153 127),(R Z6819 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4206 u84 84),(R Z7415 u85 85),(R Z4206 u84 84),(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4682 u43 43),Z7765,(R Z190 u84 84)⟩,⟨(R Z1338 u82 82),(R Z5702 u48 48),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2510 49),Z6292,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7010 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4890 u43 43) u48 48),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5794 u38 38) u60 60),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2697 u84 84),(R Z6576 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3632,(R Z7145 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5213 u38 38) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1907,Z6014,Z1907,Z1907⟩,⟨(R u42 Z2971 42),(R Z6728 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3875,(R (R Z7274 u82 82) u104 104),Z3875,Z3875⟩⟩,⟨⟨Z986,(R (R Z5477 u38 38) u48 48),Z986,Z986⟩,⟨(R u42 Z2155 42),Z6135,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3209,(R Z6856 u104 104),Z3209,Z3209⟩,⟨Z4314,(R Z7465 u85 85),Z4314,Z4314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4346 u43 43),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u1 Z5 1)⟩,⟨Z1038,(R Z5499 u48 48),Z1038,Z1038⟩,⟨(R Z2236 u108 108),(R Z6143 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u94 Z3219 94),(R Z6865 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u1 Z195 1),Z4698,(R Z7778 u104 104),(R u1 Z195 1)⟩,⟨(R Z1366 u28 28),(R Z5712 u36 36),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2526 113),(R Z6311 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R (R Z7021 u70 70) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z502,(R (R Z4899 u48 48) u60 60),Z502,Z502⟩,⟨(R u88 Z1649 88),(R (R (R Z5805 u38 38) u43 43) u60 60),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2707 49),(R Z6595 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z7155 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5226 u38 38) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1919,(R Z6022 u118 118),Z1919,Z1919⟩,⟨(R Z2987 u60 60),(R Z6733 u85 85),(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3882,(R Z7287 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4454 u48 48),Z7611,(R u65 Z29 65)⟩,⟨(R u88 Z1217 88),(R Z5550 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2338,(R (R Z6176 u82 82) u85 85),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z6892 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4774 u36 36) u84 84),Z7839,(R u15 Z308 15)⟩,⟨Z1424,(R Z5730 u60 60),Z1424,Z1424⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,(R Z7052 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),(R Z5105 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1759 u106 106),(R (R Z5833 u48 48) u60 60),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2824 63),(R Z6631 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3689,(R (R Z7181 u82 82) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z758,(R (R Z5262 u43 43) u84 84),Z758,Z758⟩,⟨Z2016,(R (R Z6054 u28 28) u70 70),Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R Z6755 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4006,(R Z7333 u28 28),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4546 u60 60),(R (R Z7658 u28 28) u118 118),(R u65 Z70 65)⟩,⟨Z1268,(R Z5581 u48 48),Z1268,Z1268⟩,⟨Z2378,(R Z6212 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3292 127),(R Z6922 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z357,Z4825,Z357,Z357⟩,⟨(R Z1499 u85 85),(R (R Z5753 u36 36) u38 38),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2621 113),(R (R Z6467 u28 28) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7081 u85 85),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z647 79),(R Z5146 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z5915,Z1809,Z1809⟩,⟨Z2873,Z6664,Z2873,Z2873⟩,⟨Z3763,(R (R Z7220 u82 82) u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5281 u38 38) u48 48) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z6079 u70 70),Z2121,Z2121⟩,⟨(R Z3120 u108 108),(R Z6785 u85 85),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z4146,(R Z7380 u104 104),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4614 u38 38) u60 60),(R (R Z7687 u28 28) u118 118),Z139⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5639 u43 43) u48 48),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6248 u28 28),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R (R Z6974 u28 28) u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z440 65),(R Z4865 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5780 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6548,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3594,(R Z7117 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z696 u30 30),Z5171,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,(R Z5982 u28 28),Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z6708,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3826,(R Z7253 u82 82),Z3826,Z3826⟩⟩,⟨⟨Z943,(R (R Z5309 u48 48) u84 84),Z943,Z943⟩,⟨(R u42 Z2144 42),Z6108,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3165 127),(R Z6825 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R (R Z4218 u38 38) u84 84),(R (R Z7425 u28 28) u85 85),(R (R Z4218 u38 38) u84 84),(R (R Z4218 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4370,(R Z7487 u85 85),(R u1 Z12 1)⟩,⟨Z1141,(R Z5533 u38 38),Z1141,Z1141⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6873,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4716 u48 48) u60 60),Z7786,(R u1 Z211 1)⟩,⟨Z1375,(R Z5716 u36 36),Z1375,Z1375⟩,⟨(R u113 Z2531 113),(R (R Z6324 u85 85) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,(R (R Z7036 u70 70) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5064 u38 38) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5811 u38 38) u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6602 u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3649,Z7160,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5243 u48 48) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1955,Z6027,Z1955,Z1955⟩,⟨Z3004,Z6740,Z3004,Z3004⟩,⟨Z3923,(R Z7291 u82 82),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4470,Z7627,(R u1 Z36 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5556 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2343,(R Z6194 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z6900 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4780 u48 48) u84 84),(R Z7852 u118 118),(R u79 Z328 79)⟩,⟨(R Z1442 u84 84),(R Z5740 u43 43),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2550 49),Z6428,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,Z7058,Z3496,Z3496⟩⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z5110,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,⟨(R Z1763 u106 106),(R Z5856 u43 43),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2840 127),(R Z6640 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3694,(R Z7187 u82 82),Z3694,Z3694⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5266 u60 60) u84 84),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2027 u104 104),(R Z6063 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4026 u43 43),(R Z7339 u28 28),(R Z4026 u43 43),(R Z4026 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4554 u36 36) u38 38),(R (R Z7667 u28 28) u104 104),(R u1 Z91 1)⟩,⟨Z1282,Z5585,Z1282,Z1282⟩,⟨Z2388,(R Z6223 u82 82),Z2388,Z2388⟩,⟨(R u127 Z3297 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4849 u36 36),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z5759 u36 36) u38 38) u60 60),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2632 113),(R Z6482 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7100 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5153 u36 36) u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,(R Z5956 u70 70),Z1815,Z1815⟩,⟨(R Z2884 u24 24),Z6672,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3774,(R (R Z7228 u28 28) u82 82),Z3774,Z3774⟩⟩,⟨⟨Z879,(R Z5287 u84 84),Z879,Z879⟩,⟨(R Z2130 u106 106),(R Z6090 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R (R Z6791 u85 85) u118 118),Z3124,Z3124⟩,⟨(R Z4174 u48 48),Z7392,(R Z4174 u48 48),(R Z4174 u48 48)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4630,(R Z7751 u104 104),(R u12 Z149 12)⟩,⟨(R u94 Z1320 94),(R Z5661 u60 60),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4870 u38 38) u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5785 u36 36) u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z6562 u118 118),Z2684,Z2684⟩,⟨Z3614,Z7134,Z3614,Z3614⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z5181 u43 43) u60 60),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1894 u38 38),Z5996,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6713 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3832,(R (R Z7258 u82 82) u104 104),Z3832,Z3832⟩⟩,⟨⟨(R Z965 u84 84),(R Z5433 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6121 u28 28),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3182,Z6840,Z3182,Z3182⟩,⟨(R Z4234 u84 84),(R (R (R Z7432 u28 28) u85 85) u118 118),(R Z4234 u84 84),(R Z4234 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4398 u43 43),(R Z7574 u28 28),(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),(R Z5538 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2317,Z6160,Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z6882,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4751 u84 84),(R Z7802 u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,(R (R Z5721 u38 38) u48 48),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R Z6339 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R Z7041 u28 28) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5069 u48 48) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5815 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6616,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,Z7169,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z748 79),(R Z5250 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z6032 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z3014 u106 106),Z6745,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨(R Z3959 u48 48),(R Z7297 u85 85),(R Z3959 u48 48),(R Z3959 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4514 u36 36),(R Z7646 u28 28),(R u1 Z40 1)⟩,⟨Z1242,(R Z5562 u48 48),Z1242,Z1242⟩,⟨Z2348,(R Z6200 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R (R Z6905 u28 28) u70 70) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4803 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5744,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2575 113),(R Z6444 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R Z7066 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z621 15),Z5114,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R (R Z5862 u43 43) u60 60),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6646 u104 104) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7193 u82 82) u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5272 u36 36) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6068 u70 70),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3101,Z6769,Z3101,Z3101⟩,⟨Z4046,(R Z7355 u104 104),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4574 u36 36) u48 48),(R (R Z7672 u28 28) u104 104),(R u65 Z116 65)⟩,⟨Z1287,(R Z5604 u48 48),Z1287,Z1287⟩,⟨(R Z2395 u106 106),(R Z6230 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3317,(R (R Z6945 u70 70) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4855 u48 48),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1538 94),(R (R Z5764 u36 36) u48 48),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2636 113),(R Z6490 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R Z7108 u28 28),Z3561,Z3561⟩⟩,⟨⟨Z671,(R (R Z5159 u38 38) u43 43),Z671,Z671⟩,⟨Z1854,(R Z5962 u82 82),Z1854,Z1854⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6695 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3799,(R (R Z7232 u28 28) u82 82),Z3799,Z3799⟩⟩,⟨⟨Z888,(R (R (R Z5299 u43 43) u48 48) u84 84),Z888,Z888⟩,⟨Z2135,(R (R Z6096 u70 70) u118 118),Z2135,Z2135⟩,⟨(R u63 Z3140 63),Z6812,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4194 u84 84),Z7396,(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨Z180,Z4646,(R Z7757 u118 118),Z180⟩,⟨(R u94 Z1327 94),(R (R Z5674 u38 38) u43 43),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2504 u104 104),(R Z6287 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3372,(R Z6998 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R Z4874 u38 38) u60 60),Z459,Z459⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z5790 u38 38) u43 43),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2694,Z6567,Z2694,Z2694⟩,⟨Z3618,Z7139,Z3618,Z3618⟩⟩,⟨⟨(R u94 Z716 94),(R Z5189 u48 48),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1901,(R Z6004 u104 104),Z1901,Z1901⟩,⟨(R u113 Z2958 113),(R (R Z6719 u28 28) u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3866,(R (R Z7265 u82 82) u104 104),Z3866,Z3866⟩⟩,⟨⟨Z973,(R (R Z5464 u36 36) u38 38),Z973,Z973⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6130,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3201 u30 30),(R Z6846 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩,⟨(R (R Z4246 u60 60) u84 84),(R Z7450 u85 85),(R (R Z4246 u60 60) u84 84),(R (R Z4246 u60 60) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4410,(R Z7590 u104 104),(R u65 Z25 65)⟩,⟨(R Z1181 u85 85),(R (R Z5542 u36 36) u38 38),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2327,Z6167,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R Z6886 u70 70) u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4759 u38 38),(R Z7829 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1390,(R Z5726 u43 43),Z1390,Z1390⟩,⟨(R u49 Z2542 49),(R Z6347 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z7047 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),Z5088,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1750,(R Z5828 u48 48),Z1750,Z1750⟩,⟨(R u63 Z2808 63),(R Z6623 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3682,(R (R Z7173 u82 82) u85 85),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5256 u60 60) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,(R Z6038 u70 70),Z2001,Z2001⟩,⟨Z3018,(R (R Z6749 u82 82) u85 85),Z3018,Z3018⟩,⟨Z3990,(R Z7320 u28 28),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R Z7651 u28 28),(R u1 Z44 1)⟩,⟨Z1261,(R Z5577 u48 48),Z1261,Z1261⟩,⟨(R u42 Z2367 42),(R (R Z6206 u82 82) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3266 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4817 u38 38),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),(R Z5749 u48 48),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6456 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R Z7074 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z633 15),Z5140,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1798,Z5867,Z1798,Z1798⟩,⟨Z2859,(R Z6651 u104 104),Z2859,Z2859⟩,⟨Z3742,(R (R Z7201 u82 82) u85 85),Z3742,Z3742⟩⟩,⟨⟨Z811,(R (R Z5276 u36 36) u84 84),Z811,Z811⟩,⟨(R u42 Z2089 42),(R (R Z6074 u70 70) u104 104),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3112,Z6778,Z3112,Z3112⟩,⟨Z4133,(R Z7363 u104 104),Z4133,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4591 u38 38),(R (R Z7683 u28 28) u118 118),(R u65 Z127 65)⟩,⟨Z1298,(R Z5614 u36 36),Z1298,Z1298⟩,⟨(R Z2399 u106 106),(R Z6236 u85 85),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3321,(R (R Z6969 u70 70) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4859 u36 36) u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R (R Z5775 u36 36) u43 43) u48 48),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6543 u104 104),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3575,(R Z7112 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z692 u30 30),(R Z5164 u38 38),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1867 u104 104),(R Z5970 u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6702 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3813,(R (R Z7237 u28 28) u82 82),Z3813,Z3813⟩⟩,⟨⟨Z924,(R Z5304 u84 84),Z924,Z924⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6102 u82 82),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3154 127),(R Z6820 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4210 u84 84),(R (R Z7416 u85 85) u104 104),(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4686 u43 43) u60 60),(R Z7766 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,(R Z5705 u60 60),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z6298 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,(R (R Z7016 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z4892 u43 43) u60 60),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5795 u38 38),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2698 u84 84),Z6580,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3633,(R Z7150 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z731 15),(R Z5214 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6015,Z1911,Z1911⟩,⟨Z2972,(R (R Z6729 u70 70) u118 118),Z2972,Z2972⟩,⟨Z3878,(R (R Z7275 u82 82) u104 104),Z3878,Z3878⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5478 u38 38),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u42 Z2156 42),Z6136,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u94 Z3210 94),Z6857,(R u94 Z3210 94),(R u94 Z3210 94)⟩,⟨Z4318,(R (R Z7466 u85 85) u118 118),Z4318,Z4318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4350,(R (R Z7473 u85 85) u104 104),(R u1 Z7 1)⟩,⟨(R Z1046 u22 22),(R Z5517 u48 48),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2237 u108 108),(R Z6144 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u94 Z3222 94),(R Z6866 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u1 Z199 1),Z4706,(R Z7779 u104 104),(R u1 Z199 1)⟩,⟨Z1369,(R (R Z5713 u36 36) u48 48),Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z6316 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7026 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R Z506 u76 76),(R Z4900 u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u88 Z1650 88),(R (R Z5806 u38 38) u43 43),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),(R Z6596 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R (R Z7156 u104 104) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5231 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1920,(R Z6023 u118 118),Z1920,Z1920⟩,⟨Z2992,Z6735,Z2992,Z2992⟩,⟨Z3885,(R (R Z7288 u82 82) u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4458,(R Z7615 u104 104),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5551 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2339,(R Z6184 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z6894 u70 70) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4775 u38 38) u84 84),Z7841,(R u15 Z309 15)⟩,⟨Z1427,Z5731,Z1427,Z1427⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3491,(R Z7053 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z567 12),(R Z5106 u38 38),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1760 u106 106),(R Z5834 u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2826 63),(R Z6632 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3690,(R Z7182 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5263 u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2022,(R (R Z6055 u28 28) u70 70),Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4010 u36 36),(R Z7334 u28 28),(R Z4010 u36 36),(R Z4010 u36 36)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4547 u60 60),(R Z7659 u28 28),(R (R Z87 u70 70) u82 82)⟩,⟨Z1271,(R (R Z5582 u48 48) u60 60),Z1271,Z1271⟩,⟨Z2382,(R Z6219 u82 82),Z2382,Z2382⟩,⟨(R u127 Z3293 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z364,(R Z4828 u36 36),Z364,Z364⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5756 u36 36) u38 38),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2622 113),(R (R Z6468 u28 28) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R Z7095 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5148 u36 36) u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,Z5938,Z1812,Z1812⟩,⟨(R Z2881 u24 24),(R Z6667 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3765,(R Z7224 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5282 u38 38) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R Z6080 u70 70),Z2122,Z2122⟩,⟨(R Z3121 u108 108),(R (R Z6786 u85 85) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4154 u38 38),(R (R Z7381 u104 104) u118 118),(R Z4154 u38 38),(R Z4154 u38 38)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4616 u38 38) u60 60),(R Z7734 u104 104),Z141⟩,⟨(R u94 Z1315 94),(R Z5643 u48 48),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6256,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R (R (R Z6975 u28 28) u70 70) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4866 u36 36) u60 60),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5781 u36 36) u60 60),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2678,Z6555,Z2678,Z2678⟩,⟨Z3595,(R Z7130 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z697 u30 30),(R Z5178 u43 43),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1887,(R Z5984 u28 28),Z1887,Z1887⟩,⟨(R u113 Z2943 113),(R Z6710 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3829,(R Z7254 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z960,(R Z5311 u84 84),Z960,Z960⟩,⟨(R u42 Z2145 42),(R Z6110 u85 85),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3166 127),(R Z6826 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4219 u38 38) u84 84),(R (R Z7426 u28 28) u85 85),(R (R Z4219 u38 38) u84 84),(R (R Z4219 u38 38) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4378,(R Z7568 u28 28),(R u1 Z18 1)⟩,⟨Z1142,Z5534,Z1142,Z1142⟩,⟨Z2295,Z6155,Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z6878,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4718 u48 48),(R Z7799 u104 104),(R u1 Z213 1)⟩,⟨Z1376,(R Z5717 u38 38),Z1376,Z1376⟩,⟨(R u113 Z2533 113),(R Z6334 u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7037 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R Z510 u106 106),(R Z5065 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5812 u38 38) u48 48) u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,(R Z6603 u104 104),Z2755,Z2755⟩,⟨Z3651,(R Z7161 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z745 79),(R Z5244 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6028,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z3006,(R Z6741 u104 104),Z3006,Z3006⟩,⟨Z3931,(R (R Z7292 u82 82) u118 118),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4478 u38 38),Z7631,(R u1 Z37 1)⟩,⟨Z1235,(R (R Z5557 u38 38) u60 60),Z1235,Z1235⟩,⟨Z2344,(R Z6195 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4781 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1443 u76 76),(R (R Z5741 u43 43) u60 60),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2551 49),Z6436,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3498,(R Z7061 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z5111 u48 48),Z618,Z618⟩,⟨Z1765,(R (R Z5857 u43 43) u48 48),Z1765,Z1765⟩,⟨(R u127 Z2841 127),(R Z6642 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3696,(R (R Z7189 u82 82) u85 85),Z3696,Z3696⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5267 u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2028 u104 104),(R Z6064 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R Z6763 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4030,(R Z7340 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4558 u36 36),(R (R Z7669 u28 28) u104 104),(R u1 Z92 1)⟩,⟨Z1283,(R Z5586 u60 60),Z1283,Z1283⟩,⟨Z2389,(R (R Z6226 u82 82) u118 118),Z2389,Z2389⟩,⟨(R u127 Z3298 127),(R (R (R Z6934 u28 28) u70 70) u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4850 u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5760 u36 36) u38 38),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2633 113),(R Z6483 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7104,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z659 79),(R Z5154 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨(R Z2885 u24 24),Z6690,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3793,(R (R Z7229 u28 28) u82 82),Z3793,Z3793⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5288 u48 48) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2131 u106 106),(R Z6091 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3126 63),(R Z6792 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z4178,(R Z7393 u118 118),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4634 u48 48),(R (R Z7752 u104 104) u118 118),(R u12 Z158 12)⟩,⟨(R u94 Z1321 94),(R (R Z5668 u36 36) u48 48),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2496,Z6280,Z2496,Z2496⟩,⟨Z3353,(R (R Z6981 u28 28) u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z450 65),(R Z4871 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5786 u36 36) u60 60),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2685,(R Z6563 u118 118),Z2685,Z2685⟩,⟨Z3615,(R Z7135 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u94 Z709 94),(R Z5182 u43 43),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1896 u38 38),Z5998,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3847,(R Z7261 u82 82),Z3847,Z3847⟩⟩,⟨⟨(R Z966 u84 84),(R Z5445 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6122 u28 28),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3188,(R Z6841 u104 104),Z3188,Z3188⟩,⟨(R (R Z4238 u48 48) u84 84),(R (R Z7433 u28 28) u85 85),(R (R Z4238 u48 48) u84 84),(R (R Z4238 u48 48) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4402,(R Z7575 u28 28),(R u65 Z22 65)⟩,⟨(R u88 Z1161 88),Z5539,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2318,(R Z6162 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z6883 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z249,Z4754,(R Z7820 u104 104),Z249⟩,⟨Z1387,(R Z5722 u38 38),Z1387,Z1387⟩,⟨(R u113 Z2538 113),(R (R Z6342 u85 85) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R Z7043 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z5070 u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5824 u43 43) u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6618,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3668,(R Z7170 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5252 u43 43) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6034 u70 70) u82 82),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z3015 u106 106),(R Z6746 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨(R Z3967 u60 60),(R Z7299 u85 85),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4518 u38 38),(R Z7648 u28 28),(R u1 Z41 1)⟩,⟨Z1247,(R Z5572 u43 43),Z1247,Z1247⟩,⟨(R u42 Z2354 42),(R Z6203 u82 82),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3261 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4809 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1447,(R Z5745 u60 60),Z1447,Z1447⟩,⟨(R (R Z2593 u82 82) u118 118),Z6448,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3506,Z7067,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z622 15),(R Z5118 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5863 u48 48),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u127 Z2850 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,(R (R Z7194 u82 82) u85 85),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6070 u70 70),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3106,(R Z6772 u104 104),Z3106,Z3106⟩,⟨(R Z4122 u84 84),Z7359,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4578 u36 36),(R Z7674 u28 28),(R u65 Z117 65)⟩,⟨Z1288,Z5605,Z1288,Z1288⟩,⟨(R Z2396 u106 106),(R Z6231 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3318,(R (R Z6959 u28 28) u70 70),Z3318,Z3318⟩⟩,⟨⟨Z406,Z4856,Z406,Z406⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5766 u36 36) u60 60),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2645,Z6536,Z2645,Z2645⟩,⟨Z3566,(R Z7109 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z676,(R (R Z5161 u38 38) u48 48),Z676,Z676⟩,⟨Z1860,(R Z5963 u82 82),Z1860,Z1860⟩,⟨Z2912,(R Z6696 u118 118),Z2912,Z2912⟩,⟨Z3800,(R (R Z7234 u28 28) u82 82),Z3800,Z3800⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5300 u43 43) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6098 u70 70),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3151 127),(R Z6816 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4198 u84 84),(R Z7397 u118 118),(R Z4198 u84 84),(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4678 u43 43) u48 48),Z7758,(R (R Z188 u76 76) u84 84)⟩,⟨Z1330,(R Z5683 u48 48),Z1330,Z1330⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6288 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3373,(R Z7000 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z462 12),(R Z4875 u38 38),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5791 u38 38),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R Z2695 u84 84),Z6568,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3619,(R Z7143 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R Z719 u70 70),(R Z5190 u60 60),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1905,Z6007,Z1905,Z1905⟩,⟨Z2961,(R Z6721 u70 70),Z2961,Z2961⟩,⟨Z3868,(R Z7271 u82 82),Z3868,Z3868⟩⟩,⟨⟨Z974,(R (R Z5469 u36 36) u48 48),Z974,Z974⟩,⟨(R u42 Z2153 42),Z6131,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3202 u30 30),Z6847,(R Z3202 u30 30),(R Z3202 u30 30)⟩,⟨(R Z4250 u84 84),(R Z7453 u85 85),(R Z4250 u84 84),(R Z4250 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4418,Z7596,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5546 u36 36),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2328,Z6168,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z6888 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4762 u43 43),(R (R Z7830 u104 104) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1392,Z5727,Z1392,Z1392⟩,⟨(R u49 Z2543 49),(R Z6348 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7049 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),(R Z5092 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1751,(R Z5830 u60 60),Z1751,Z1751⟩,⟨(R u63 Z2811 63),(R Z6624 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3683,(R Z7175 u82 82),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5258 u36 36) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,(R Z6040 u70 70),Z2002,Z2002⟩,⟨(R u127 Z3045 127),(R Z6751 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3994,Z7328,Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4538 u48 48),(R Z7652 u28 28),(R u1 Z45 1)⟩,⟨Z1262,Z5578,Z1262,Z1262⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z6207 u82 82) u104 104),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3268 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z349,Z4818,Z349,Z349⟩,⟨(R u94 Z1479 94),(R Z5750 u60 60),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2608 49),(R Z6460 u28 28),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,(R (R Z7075 u85 85) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z634 15),(R Z5142 u43 43),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1799,(R (R Z5869 u48 48) u60 60),Z1799,Z1799⟩,⟨Z2860,(R Z6652 u104 104),Z2860,Z2860⟩,⟨Z3746,(R (R Z7215 u28 28) u82 82),Z3746,Z3746⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5277 u38 38) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2090 42),(R (R Z6075 u70 70) u104 104),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3115,(R Z6780 u85 85),Z3115,Z3115⟩,⟨Z4134,Z7371,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4602 u38 38),(R Z7684 u28 28),(R u65 Z128 65)⟩,⟨Z1308,(R Z5616 u36 36),Z1308,Z1308⟩,⟨(R Z2400 u106 106),Z6242,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3323,(R Z6970 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4862 u36 36) u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5776 u36 36) u43 43),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2670 u36 36),(R Z6544 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3589,(R Z7114 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z693,(R Z5166 u43 43),Z693,Z693⟩,⟨(R Z1868 u108 108),(R Z5972 u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2926 49),(R Z6703 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3816,(R Z7248 u82 82),Z3816,Z3816⟩⟩,⟨⟨Z934,(R Z5306 u84 84),Z934,Z934⟩,⟨(R u42 Z2141 42),(R Z6103 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3162 127),(R Z6821 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4211 u84 84),(R Z7420 u85 85),(R Z4211 u84 84),(R Z4211 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4688 u43 43) u60 60),Z7767,(R (R Z192 u76 76) u84 84)⟩,⟨Z1356,(R (R Z5708 u36 36) u38 38),Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R (R Z6302 u28 28) u85 85),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R (R Z7018 u70 70) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4893 u43 43),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u94 Z1645 94),(R (R Z5802 u38 38) u43 43),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2699 u84 84),Z6587,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3635,Z7151,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5218 u48 48) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z6016,Z1912,Z1912⟩,⟨(R u42 Z2982 42),(R Z6730 u70 70),(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3879,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3879,Z3879⟩⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5480 u38 38),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2229,Z6139,Z2229,Z2229⟩,⟨(R u94 Z3213 94),Z6860,(R u94 Z3213 94),(R u94 Z3213 94)⟩,⟨Z4322,(R Z7467 u85 85),Z4322,Z4322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35674 ok35674)
