import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s17829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927841584031383576) (lf 57349) (lf 57349)) (node (lf 33538124898317) (lf 738667308729532428) (lf 33538124898317) (lf 33538124898317)) (lf 7852597349) (lf 3490139)) (node (node (lf 11610988683) (lf 1134992876326813724) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 11006427172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040714415) (lf 95668450738200)) (node (node (lf 6107144219) (lf 9298239971626505338924) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 11409080362) (lf 140750441922720) (lf 140750441922720)) (lf 114852565098911132447113276) (lf 1135002774548742190)) (node (node (lf 1319057) (lf 76972189843468) (lf 1319057) (lf 1319057)) (node (lf 64327672045589) (lf 16375513192) (lf 64327672045589) (lf 64327672045589)) (lf 3309861) (lf 131954482544752))) (node (node (node (lf 1335435) (lf 113257751363608) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 738671707312914452) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16040911015) (lf 3309933)) (node (node (lf 11745222795) (lf 7600923341861002149928) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 990882084149559332) (lf 66524279136297) (lf 66524279136297)) (lf 16443662547) (lf 783715955829489692)) (node (node (lf 51131384569877) (lf 1080963973643927606) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 129754318340146) (lf 1663051) (lf 1663051)) (lf 115457138689183988937637950) (lf 102265520816186)) (node (node (lf 11611218085) (lf 945846088077295652) (lf 11611218085) (lf 11611218085)) (node (lf 1810525) (lf 1098989367538040900) (lf 1810525) (lf 1810525)) (lf 3522863) (lf 702640712344371216))) (node (node (node (lf 1105927) (lf 774704903452196892) (lf 1105927) (lf 1105927)) (node (lf 11289920815357025861650) (lf 9932963860) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16846250187) (lf 3187075)) (node (node (lf 5570207763) (lf 1080956277599633448) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 765703200144965670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8121147479) (lf 107212853674012)) (node (node (lf 990878240020267148) (lf 981890277923520576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129757137682572) (lf 14764703804) (lf 129757137682572) (lf 129757137682572)) (lf 8658034753) (lf 981890282822516800)) (node (node (lf 8486322024707362447522) (lf 1564752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 16980353181) (lf 3506497) (lf 9298023783451228373008))) (node (node (node (lf 5033517067) (lf 7600923335263932383260) (lf 5033517067) (lf 5033517067)) (node (lf 16443138213) (lf 8117513229723985657876) (lf 16443138213) (lf 16443138213)) (lf 16980484325) (lf 774708755769425936)) (node (node (lf 10537312389) (lf 8043645201829859950636) (lf 10537312389) (lf 10537312389)) (node (lf 68723570745373) (lf 909818389160493094) (lf 68723570745373) (lf 68723570745373)) (lf 16980599003) (lf 94568939421740)) (node (node (lf 1269903) (lf 113257751429198) (lf 1269903) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 15838576710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3293461) (lf 13086933076)) (node (node (lf 90068884532266470469812234) (lf 111057050353734) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1990885) (lf 3490127) (lf 927833887449874456)))) (node (node (node (node (lf 548869) (lf 1135007169977434136) (lf 548869) (lf 548869)) (node (lf 59927477723173) (lf 765688906493804556) (lf 59927477723173) (lf 59927477723173)) (lf 7315693637) (lf 3514795)) (node (node (lf 11611021453) (lf 774711500656181288) (lf 11611021453) (lf 11611021453)) (node (lf 101717107859607) (lf 120957285662756) (lf 101717107859607) (lf 101717107859607)) (lf 70926084153425) (lf 107215269134360)) (node (node (lf 12550643867) (lf 927837186387722286) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 120957688315946) (lf 614467) (lf 614467)) (lf 139104664527069) (lf 927841589735833654)) (node (node (lf 352291) (lf 990868890211549196) (lf 352291) (lf 352291)) (node (lf 12618104422856248672278) (lf 945857082321043512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326247) (lf 702640708586242064))) (node (node (node (lf 7158066364012550996100) (lf 119852807929880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 91269397528596) (lf 61026049810471) (lf 61026049810471)) (lf 13282196226605860044900) (lf 3506545)) (node (node (lf 13892968591) (lf 9298023796645367906344) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 90166933372964) (lf 66524816023577) (lf 66524816023577)) (lf 16846315731) (lf 837759151358033948)) (node (node (lf 85837127663781805736280084) (lf 864793388674187322) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 111063023042616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105535) (lf 981886984287633466)) (node (node (lf 8412490009117514285188) (lf 12819185706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68725718556701) (lf 990907372917112900) (lf 68725718556701) (lf 68725718556701)) (lf 3326259) (lf 756683907872915472))) (node (node (node (lf 1368199) (lf 9297933718055750565916) (lf 1368199) (lf 1368199)) (node (lf 12550824083) (lf 7748461254658811691028) (lf 12550824083) (lf 12550824083)) (lf 1941613) (lf 3416479)) (node (node (lf 12013707411) (lf 783720898799976492) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 101166210285606) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16577781943) (lf 819747502097350696)) (node (node (lf 270351) (lf 981890277923536960) (lf 270351) (lf 270351)) (node (lf 44535523139655) (lf 573508) (lf 44535523139655) (lf 44535523139655)) (lf 2105585) (lf 105564055994432)) (node (node (lf 1384489) (lf 1564776) (lf 1384489) (lf 1384489)) (lf 2105565) (lf 3195205) (lf 1134986279256752144))) (node (node (node (lf 13624254603) (lf 9298023790048298139676) (lf 13624254603) (lf 13624254603)) (node (lf 16443023509) (lf 747687702123823140) (lf 16443023509) (lf 16443023509)) (lf 1957999) (lf 878307490117713936)) (node (node (lf 5838675991) (lf 927836086876094508) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 945847186716393510) (lf 516143) (lf 516143)) (lf 16846250203) (lf 1080958479508570156)) (node (node (lf 855771900466610318) (lf 1080983764853276756) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 119860928987282) (lf 129755928952906) (lf 119860928987282) (lf 119860928987282)) (lf 3490073) (lf 138551552344148)) (node (node (lf 129205167038635) (lf 990902975072010314) (lf 129205167038635) (lf 129205167038635)) (lf 1990887) (lf 3162451) (lf 1134999473395925016)))) (node (node (node (node (lf 1204357) (lf 927847081589604376) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9395814412) (lf 95119232770189) (lf 95119232770189)) (lf 6778560549) (lf 3211625)) (node (node (lf 1171471) (lf 7084369471799921393704) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 801730898994544676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17181843694) (lf 119859854393368)) (node (node (lf 12550627467) (lf 7084387493895012302902) (lf 12550627467) (lf 12550627467)) (node (lf 1459221260487139394) (lf 990885382684377130) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1139548161054703836) (lf 981891933365026870)) (node (node (lf 1400995) (lf 81370236370964) (lf 1400995) (lf 1400995)) (node (lf 104576584825608357357961242) (lf 129749620408380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260715) (lf 864770297587499024))) (node (node (node (lf 2483200005) (lf 6862945485923151052828) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 93468420816916) (lf 131403384971431) (lf 131403384971431)) (lf 7315742795) (lf 3309941)) (node (node (lf 1224996691971784716) (lf 1080956277062533160) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106115288719529) (lf 1098968476817162276) (lf 106115288719529) (lf 106115288719529)) (lf 2007157) (lf 89620667334684)) (node (node (lf 86322065875085) (lf 1080966172667183162) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478159274122) (lf 12348883000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023663) (lf 1135009371618508858)) (node (node (lf 88859811120682653817520134) (lf 12819300408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810651) (lf 8117513259410799607882) (lf 1810651) (lf 1810651)) (lf 3391803) (lf 774698306382430224))) (node (node (node (lf 1384583) (lf 819740899725983772) (lf 1384583) (lf 1384583)) (node (lf 133603213631667) (lf 990873288056537108) (lf 133603213631667) (lf 133603213631667)) (lf 13429788191944845590572) (lf 3383707)) (node (node (lf 12013756563) (lf 7084387488397454164012) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 11140726822) (lf 35738222026781) (lf 35738222026781)) (lf 13872528070710259515448) (lf 981891932425502760)) (node (node (lf 778267) (lf 9298239982621621616704) (lf 778267) (lf 778267)) (node (lf 130855776895118) (lf 14764703812) (lf 130855776895118) (lf 130855776895118)) (lf 3219847) (lf 113260637093966)) (node (node (lf 57728185999397) (lf 16375513183) (lf 57728185999397) (lf 57728185999397)) (lf 876645) (lf 3342661) (lf 864776894657298456))) (node (node (node (lf 13624500363) (lf 85767679016988) (lf 13624500363) (lf 13624500363)) (node (lf 1098979476094877844) (lf 93469494558756) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 16175194347) (lf 981874338628845584)) (node (node (lf 100065692762246) (lf 1080958476085788716) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564847) (lf 7748542329347709157414) (lf 1564847) (lf 1564847)) (lf 2072701) (lf 1135014320024813612)) (node (node (lf 4362346525) (lf 119854821228630) (lf 4362346525) (lf 4362346525)) (node (lf 51132995625029) (lf 852048) (lf 51132995625029) (lf 51132995625029)) (lf 3490077) (lf 138549404860502)) (node (node (lf 8633913991695816810658) (lf 120953259155548) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1925315) (lf 3359063) (lf 927836086473162776)))) (node (node (node (node (lf 1204359) (lf 105561169854488) (lf 1204359) (lf 1204359)) (node (lf 95119165653132) (lf 129751768203276) (lf 95119165653132) (lf 95119165653132)) (lf 134156258156708) (lf 3178861)) (node (node (lf 9731956875) (lf 837761895305265192) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558569) (lf 990882084149493796) (lf 35737953558569) (lf 35737953558569)) (lf 7852679219) (lf 138551552344088)) (node (node (lf 1286173) (lf 8855301946572114755638) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 11945869362) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1056879) (lf 864793393975787578)) (node (node (lf 10773348923201055662114) (lf 12819136548) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 990912328639266970) (lf 134148203790404) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359023) (lf 79172890460176))) (node (node (node (lf 1220741) (lf 756690507358601244) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260750) (lf 9932685332) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16846266603) (lf 3449251)) (node (node (lf 10805715085) (lf 92367030501416) (lf 10805715085) (lf 10805715085)) (node (lf 33539064487979) (lf 990882084955062308) (lf 33539064487979) (lf 33539064487979)) (lf 16980549875) (lf 981874339434151964)) (node (node (lf 121506572181645) (lf 9298239979323086733370) (lf 121506572181645) (lf 121506572181645)) (node (lf 15906611341) (lf 573500) (lf 15906611341) (lf 15906611341)) (lf 8658067577) (lf 105564055699520)) (node (node (lf 100616656707719) (lf 778308) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832853149) (lf 1098993765584617552) (lf 14832853149) (lf 14832853149)) (lf 3375425) (lf 819734305072136208))) (node (node (node (lf 92368641507460) (lf 837755298235498524) (lf 92368641507460) (lf 92368641507460)) (node (lf 12416606373) (lf 7748542319452104507412) (lf 12416606373) (lf 12416606373)) (lf 15906726061) (lf 89619861536784)) (node (node (lf 1220629) (lf 9297996777246626889772) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 129753513033766) (lf 68723570860061) (lf 68723570860061)) (lf 8389615675) (lf 819749701120606252)) (node (node (lf 1319063) (lf 1080977167783460942) (lf 1319063) (lf 1319063)) (node (lf 184725470322766) (lf 655430) (lf 184725470322766) (lf 184725470322766)) (lf 3293453) (lf 981897981551394894)) (node (node (lf 12416524453) (lf 111057050353732) (lf 12416524453) (lf 12416524453)) (lf 942187) (lf 3293511) (lf 1134992876326060056))) (node (node (node (lf 9887652990688889487364) (lf 981870486714236956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 97867541135396) (lf 31339772796967) (lf 31339772796967)) (lf 16040943823) (lf 89620666875928)) (node (node (lf 1261038684137005078) (lf 94566053756972) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11806492703664705601568) (lf 97867943788586) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68726792364093) (lf 95668451049518)) (node (node (lf 10805813393) (lf 860280996711710732) (lf 10805813393) (lf 10805813393)) (node (lf 46734814781461) (lf 134154512400466) (lf 46734814781461) (lf 46734814781461)) (lf 3522847) (lf 119859854639194)) (node (node (lf 1417261) (lf 666609715228344332) (lf 1417261) (lf 1417261)) (lf 1597603) (lf 3539287) (lf 95663149137944))))) (node (node (node (node (node (lf 90117) (lf 981884780365135896) (lf 90117) (lf 90117)) (node (lf 59927477723179) (lf 738667309266403340) (lf 59927477723179) (lf 59927477723179)) (lf 7047258181) (lf 3244381)) (node (node (lf 9731940485) (lf 6715389554328785485864) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407757334) (lf 111061680865316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8855513644349823500462) (lf 102265520603160)) (node (node (lf 6107389979) (lf 1135001672419835948) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 111062083518506) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 114852675792886373586534460) (lf 1135014320159031342)) (node (node (lf 1581217) (lf 76972189859852) (lf 1581217) (lf 1581217)) (node (lf 64327135043605) (lf 134156257230956) (lf 64327135043605) (lf 64327135043605)) (lf 3326245) (lf 1135039060579942512))) (node (node (node (lf 1597579) (lf 1135020364117164056) (lf 1597579) (lf 1597579)) (node (lf 129753983254668) (lf 7748371182666264117268) (lf 129753983254668) (lf 129753983254668)) (lf 16577781927) (lf 3285391)) (node (node (lf 13892706443) (lf 864783493069537320) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 90166933356580) (lf 66524279136281) (lf 66524279136281)) (lf 16443662515) (lf 878297595318222876)) (node (node (lf 51131384569869) (lf 981884780365398070) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519692063694914) (lf 12348522552) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2105595) (lf 107214866645050)) (node (node (lf 11342749829) (lf 990882084351082532) (lf 11342749829) (lf 11342749829)) (node (lf 68725718605909) (lf 115454224498756) (lf 68725718605909) (lf 68725718605909)) (lf 3162419) (lf 8855139796094808195088))) (node (node (node (lf 4765048839) (lf 774704903586414620) (lf 4765048839) (lf 4765048839)) (node (lf 12550856883) (lf 129752305074196) (lf 12550856883) (lf 12550856883)) (lf 16846250155) (lf 3219847)) (node (node (lf 5570453523) (lf 9298239969427482083368) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 7453250308979743342630) (lf 138001260109995) (lf 138001260109995)) (lf 8121147447) (lf 1134996726765027356)) (node (node (lf 990879889489035404) (lf 1080969471202066496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129757137682572) (lf 852028) (lf 129757137682572) (lf 129757137682572)) (lf 8657969217) (lf 981891934036115520)) (node (node (lf 8486285992611741450374) (lf 778320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 778331) (lf 3522881) (lf 981863889644453904))) (node (node (node (lf 9597722763) (lf 864776895999770652) (lf 9597722763) (lf 9597722763)) (node (lf 12416491669) (lf 9002956945263654748180) (lf 12416491669) (lf 12416491669)) (lf 15906676909) (lf 819744752043212816)) (node (node (lf 85771907383428) (lf 8855301941074556616748) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 990883183661121574) (lf 532543) (lf 532543)) (lf 16980598971) (lf 107213927120940)) (node (node (lf 1564827) (lf 1135020364117229646) (lf 1564827) (lf 1564827)) (node (lf 102158438020455122562727954) (lf 16375513158) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3326229) (lf 119859854393428)) (node (node (lf 102816082665643) (lf 115455096930374) (lf 102816082665643) (lf 102816082665643)) (lf 1876163) (lf 3178833) (lf 92364614205464)))) (node (node (node (node (lf 155655) (lf 864793387331960856) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 101164465455116) (lf 59926403915789) (lf 59926403915789)) (lf 7315693605) (lf 3309923)) (node (node (lf 10537246853) (lf 774711502937882664) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669479) (lf 11006705700) (lf 135802102669479) (lf 135802102669479)) (lf 13577380161132323242064) (lf 13086916632)) (node (node (lf 14698127515) (lf 95663283666990) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 11409358890) (lf 680003) (lf 680003)) (lf 1153060609606975724) (lf 100066497577014)) (node (node (lf 417827) (lf 1062954524816015372) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1098979471933341752) (lf 1794139) (lf 1794139)) (lf 3457321) (lf 756683904919994384))) (node (node (node (lf 1409392645) (lf 131949449314328) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 747678906567671828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 13282160193960349040680) (lf 3539313)) (node (node (lf 7600842263877932630150) (lf 927833887852838952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279021593) (lf 909817290051633188) (lf 66524279021593) (lf 66524279021593)) (lf 16846315699) (lf 864780749122306076)) (node (node (lf 85837127663781805736280076) (lf 8855301948771138011194) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698537163) (lf 12348686392) (lf 14698537163) (lf 14698537163)) (lf 2056439) (lf 981891933633462330)) (node (node (lf 1368103) (lf 11409285162) (lf 1368103) (lf 1368103)) (node (lf 1567320846287716436) (lf 1098993765584617540) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3424567) (lf 8855193839290336739344))) (node (node (node (lf 11208351879) (lf 783712102706954268) (lf 11208351879) (lf 11208351879)) (node (lf 16308986035) (lf 9002839851673342902292) (lf 16308986035) (lf 16308986035)) (lf 68727060930605) (lf 3506557)) (node (node (lf 14161191059) (lf 6863008545114027376684) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998013082) (lf 11140562982) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 135805928259766) (lf 837761900606865448)) (node (node (lf 778273) (lf 1135012667535835200) (lf 778273) (lf 778273)) (node (lf 100949364644900102929465358) (lf 13556596804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248952513) (lf 107215269593152)) (node (node (lf 31338833174565) (lf 852063) (lf 31338833174565) (lf 31338833174565)) (lf 1810593) (lf 3227973) (lf 774704900767711256))) (node (node (node (lf 11476787339) (lf 927827290783072284) (lf 11476787339) (lf 11476787339)) (node (lf 101167016476820) (lf 7453232293481722200100) (lf 101167016476820) (lf 101167016476820)) (lf 7584211023) (lf 89619862028304)) (node (node (lf 5838921751) (lf 927836089292013612) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1062940778772856870) (lf 1581247) (lf 1581247)) (lf 16846250171) (lf 94568939716652)) (node (node (lf 1318945) (lf 131949449314388) (lf 1318945) (lf 1318945)) (node (lf 133055068520594) (lf 134153975529546) (lf 133055068520594) (lf 133055068520594)) (lf 3375389) (lf 119859854393430)) (node (node (lf 102816082649227) (lf 1062960569982378058) (lf 102816082649227) (lf 102816082649227)) (lf 1892547) (lf 3277139) (lf 819749693805658136)))) (node (node (node (node (lf 1335429) (lf 105558753935384) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 9395896332) (lf 130303739125925) (lf 130303739125925)) (lf 16443613413) (lf 3228009)) (node (node (lf 3154255887) (lf 8855256902879259574312) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 828752495416639524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17181843692) (lf 131952334995480)) (node (node (lf 14698111115) (lf 9297996782744185028662) (lf 14698111115) (lf 14698111115)) (node (lf 1459212463387459588) (lf 1062942977796046890) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1153060609204256988) (lf 1080963977066709046)) (node (node (lf 1466531) (lf 909808494965243924) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 1062960569982206012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375405) (lf 927820693310210064))) (node (node (node (lf 4630683653) (lf 7084306414808068325404) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 101165002326036) (lf 131403384971407) (lf 131403384971407)) (lf 7315742763) (lf 3252619)) (node (node (lf 10035389081661512728588) (lf 92367030485032) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12953526441) (lf 8117513238520078680100) (lf 12953526441) (lf 12953526441)) (lf 68727597867093) (lf 107212853379100)) (node (node (lf 121506572230797) (lf 102262635135034) (lf 121506572230797) (lf 121506572230797)) (node (lf 15906611403) (lf 129754720993336) (lf 15906611403) (lf 15906611403)) (lf 1958079) (lf 1135014320964337722)) (node (node (lf 100617059377319) (lf 1564732) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980353243) (lf 9002956974950468698186) (lf 16980353243) (lf 16980353243)) (lf 3473723) (lf 774698308798349328))) (node (node (node (lf 1187973) (lf 819740902141902876) (lf 1187973) (lf 1187973)) (node (lf 133602945163411) (lf 1098959680724041748) (lf 133602945163411) (lf 133602945163411)) (lf 13429788193594314358828) (lf 3408255)) (node (node (lf 14161240211) (lf 837764094328520748) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 115459861659686) (lf 68723839311931) (lf 68723839311931)) (lf 13872528070710259417144) (lf 92369916461096)) (node (node (lf 778263) (lf 1135012667536113728) (lf 778263) (lf 778263)) (node (lf 15973605518) (lf 852036) (lf 15973605518) (lf 15973605518)) (lf 3285391) (lf 113262784577614)) (node (node (lf 1333096278779019300) (lf 1062950674377728056) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 942181) (lf 3162439) (lf 927827290380009496))) (node (node (node (lf 7453250302387237781643) (lf 1080949679992766492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152365310100) (lf 765702100633337892) (lf 134152365310100) (lf 134152365310100)) (lf 16175194343) (lf 107212048367632)) (node (node (lf 10330428900450345598996) (lf 94566053740588) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581121) (lf 8707773021182350671910) (lf 1581121) (lf 1581121)) (lf 68727329366109) (lf 837765199141748782)) (node (node (lf 2214797329) (lf 1135026961187029078) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045651) (lf 15838576720) (lf 64327672045651) (lf 64327672045651)) (lf 3522845) (lf 138551552344150)) (node (node (lf 8633859947400709554314) (lf 1062970465587028060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1925283) (lf 3408215) (lf 1080958476085461016)))) (node (node (node (node (lf 1335431) (lf 1135012667535654936) (lf 1335431) (lf 1335431)) (node (lf 129753983303844) (lf 134149814779916) (lf 129753983303844) (lf 129753983303844)) (lf 7047274567) (lf 3195245)) (node (node (lf 9731956871) (lf 8855274917277769089064) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 90166933291044) (lf 35737953558553) (lf 35737953558553)) (lf 7718199347) (lf 756694358065217564)) (node (node (lf 15944730714125) (lf 864791192066850870) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 11945934898) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1056863) (lf 878307492936286266)) (node (node (lf 88255274378863047984037892) (lf 11006631972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126020867820241050) (lf 111056043720772) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408175) (lf 6198808649475800924176))) (node (node (node (lf 1351813) (lf 9297915703657241051164) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 9932767252) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906726091) (lf 3473785)) (node (node (lf 87970662170764) (lf 1134999473396301864) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 9003001990056021557284) (lf 32439015923739) (lf 32439015923739)) (lf 16980549861) (lf 981891931620196380)) (node (node (lf 720662262378037388) (lf 1135009369001230394) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15839494346) (lf 13556596796) (lf 15839494346) (lf 15839494346)) (lf 8658067569) (lf 107215269298240)) (node (node (lf 127005875314855) (lf 778310) (lf 127005875314855) (lf 127005875314855)) (node (lf 2072797) (lf 1098999263142838352) (lf 2072797) (lf 2072797)) (lf 3408193) (lf 837748701165731856))) (node (node (node (lf 1138699) (lf 8855274910680699322396) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 9002920916466635718676) (lf 12416606357) (lf 12416606357)) (lf 16175177957) (lf 734172510832263184)) (node (node (lf 46731190542357) (lf 7600923344060025405484) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221912093) (lf 134151559610406) (lf 35738221912093) (lf 35738221912093)) (lf 8255135803) (lf 837764099630121004)) (node (node (lf 1319055) (lf 113257751412814) (lf 1319055) (lf 1319055)) (node (lf 1513271052884099088) (lf 14093533254) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3326221) (lf 113262784872526)) (node (node (lf 101166412513444) (lf 12818645060) (lf 101166412513444) (lf 101166412513444)) (lf 106994141370981130044981282) (lf 3162443) (lf 774711497837576216))) (node (node (node (lf 9887652997285959254020) (lf 1134992876326535196) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 30239992635415) (lf 101166076067876) (lf 30239992635415) (lf 30239992635415)) (lf 16040943791) (lf 107212852920344)) (node (node (lf 1261038684137005076) (lf 1135001672419557420) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 11806492703664705568800) (lf 101166478721066) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 114852675792889672658419772) (lf 107214061338670)) (node (node (lf 12953329821) (lf 12818939916) (lf 12953329821) (lf 12953329821)) (node (lf 64327135158293) (lf 14764802140) (lf 64327135158293) (lf 64327135158293)) (lf 3178789) (lf 1135026963804553306)) (node (node (lf 33538124898341) (lf 6272631652368769122316) (lf 33538124898341) (lf 33538124898341)) (lf 8929278100447367282850) (lf 3359067) (lf 1080959575597105176))))) (node (node (node (node (node (lf 155653) (lf 1080963973643681816) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 91268860657676) (lf 59926403964941) (lf 59926403964941)) (lf 7047258149) (lf 3277149)) (node (node (lf 95118293082253) (lf 7084324435803647606824) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957927) (lf 11006509092) (lf 101717107957927) (lf 101717107957927)) (lf 1974385) (lf 107214866432024)) (node (node (lf 10537361555) (lf 819750795330633774) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 11409162282) (lf 565315) (lf 565315)) (lf 139105067245805) (lf 837769597188259894)) (node (node (lf 303139) (lf 909804096918732812) (lf 303139) (lf 303139)) (node (lf 12544308438262509879316) (lf 97861904138290) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162407) (lf 138549404860536))) (node (node (node (lf 1335443) (lf 131948912214040) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8117306064141126238228) (lf 1433647) (lf 1433647)) (lf 135255904018598) (lf 3457393)) (node (node (lf 11745222791) (lf 8855301938875533361192) (lf 11745222791) (lf 11745222791)) (node (lf 35737953443865) (lf 1062939679261229092) (lf 35737953443865) (lf 35737953443865)) (lf 16577880275) (lf 819744752848519196)) (node (node (lf 85835946946058649289785356) (lf 1080963974181027894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175256455500754599946) (lf 12348588088) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105591) (lf 102265520832570)) (node (node (lf 15369314469) (lf 105014367158308) (lf 15369314469) (lf 15369314469)) (node (lf 51133398294557) (lf 6979977284) (lf 51133398294557) (lf 51133398294557)) (lf 3227955) (lf 9297861653864642740240))) (node (node (node (lf 1171591) (lf 8855211860285916020764) (lf 1171591) (lf 1171591)) (node (lf 12282388627) (lf 134150351650836) (lf 12282388627) (lf 12282388627)) (lf 15772246187) (lf 3375485)) (node (node (lf 10134659219) (lf 1134999473396580392) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 8707628905994274553894) (lf 855786745484361882) (lf 855786745484361882)) (lf 7986667575) (lf 1135014318951071772)) (node (node (lf 270363) (lf 105561170018368) (lf 270363) (lf 270363)) (node (lf 15839494284) (lf 15838576700) (lf 15839494284) (lf 15839494284)) (lf 2105597) (lf 1080969474624847936)) (node (node (lf 8486322021408760414342) (lf 14094426194) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 778327) (lf 3547567) (lf 1080943082922999824))) (node (node (node (lf 10403029131) (lf 8855301932278463594524) (lf 10403029131) (lf 10403029131)) (node (lf 16443187365) (lf 9003001981259928535060) (lf 16443187365) (lf 16443187365)) (lf 16980484269) (lf 837759150552727568)) (node (node (lf 1237015) (lf 864785694508711980) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1062940778772791334) (lf 516155) (lf 516155)) (lf 16846315739) (lf 94568939438124)) (node (node (lf 1237135) (lf 119852807929940) (lf 1237135) (lf 1237135)) (node (lf 133605361344659) (lf 120959835799626) (lf 133605361344659) (lf 133605361344659)) (lf 3424537) (lf 131954482479188)) (node (node (lf 96218878664843) (lf 120952655151174) (lf 96218878664843) (lf 96218878664843)) (lf 1876131) (lf 3211601) (lf 1080956277062172696)))) (node (node (node (node (lf 1106053) (lf 102260219002904) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 9395732492) (lf 59927477723149) (lf 59927477723149)) (lf 7852564549) (lf 3342691)) (node (node (lf 11611119757) (lf 783718699776720936) (lf 11611119757) (lf 11611119757)) (node (lf 7010591510958326464662) (lf 129753378816036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16175186156) (lf 10939449368)) (node (node (lf 12550627475) (lf 1080959575597416494) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 129753781469226) (lf 1663171) (lf 1663171)) (lf 1153060609606975708) (lf 107214598225974)) (node (node (lf 1351843) (lf 1062926485121916940) (lf 1351843) (lf 1351843)) (node (lf 51133398278219) (lf 9002956965054864048184) (lf 51133398278219) (lf 51133398278219)) (lf 3162411) (lf 774698303697911824))) (node (node (node (lf 2483134469) (lf 6346436651858344083484) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 7748380189865518874644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13282196222757368004648) (lf 3178869)) (node (node (lf 1187857) (lf 927833887987056680) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 909817291662245924) (lf 12953526455) (lf 12953526455)) (lf 16309182643) (lf 878307490923020316)) (node (node (lf 85837127663780156267462668) (lf 864793391090106426) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13893197963) (lf 115461069619256) (lf 13893197963) (lf 13893197963)) (lf 2056431) (lf 1080966176089964602)) (node (node (lf 30239724216359) (lf 990885382885965866) (lf 30239724216359) (lf 30239724216359)) (node (lf 12839492372788973043740) (lf 1098999263142838340) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3473719) (lf 756683910288834576))) (node (node (node (lf 11208417415) (lf 6863008536317934354460) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 81369229721620) (lf 16308920467) (lf 16308920467)) (lf 13429734148749317144620) (lf 3539325)) (node (node (lf 12013723795) (lf 7084369473998944649260) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 11140628518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528306077753) (lf 864783498371137576)) (node (node (lf 221207) (lf 9298140903429819285568) (lf 221207) (lf 221207)) (node (lf 15973605578) (lf 655428) (lf 15973605578) (lf 15973605578)) (lf 2105537) (lf 1135012670153392192)) (node (node (lf 57727112241189) (lf 15839256684) (lf 57727112241189) (lf 57727112241189)) (lf 2105505) (lf 3260741) (lf 819740897712504856))) (node (node (node (lf 11476885643) (lf 927827290917290012) (lf 11476885643) (lf 11476885643)) (node (lf 134152768077988) (lf 747687703466000420) (lf 134152768077988) (lf 134152768077988)) (lf 7584210991) (lf 107212048072720)) (node (node (lf 12282159251) (lf 94563772039212) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 1098969576328691750) (lf 1564859) (lf 1564859)) (lf 16846119099) (lf 107213927415852)) (node (node (lf 2214830105) (lf 1135039055815114836) (lf 2214830105) (lf 2214830105)) (node (lf 1089990970752647314) (lf 14093533264) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3440925) (lf 131952334995542)) (node (node (lf 129205167022219) (lf 990907373118521426) (lf 129205167022219) (lf 129205167022219)) (lf 1892515) (lf 3391829) (lf 837764092583575576)))) (node (node (node (node (lf 1597573) (lf 981890277923356696) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 120955675049996) (lf 130303739125901) (lf 130303739125901)) (lf 15906676901) (lf 3309929)) (node (node (lf 5301739535) (lf 819747499211669544) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 90164517371940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990771) (lf 13087211544)) (node (node (lf 14698373275) (lf 7600923349557583544374) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 93463857627178) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1056891) (lf 100066497855542)) (node (node (lf 1351717) (lf 990873288258060308) (lf 1351717) (lf 1351717)) (node (lf 121510733439179) (lf 129749620490300) (lf 121510733439179) (lf 121510733439179)) (lf 3391789) (lf 79170474541072))) (node (node (node (lf 4630814725) (lf 756690504942682140) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 9932603412) (lf 855780147877691534) (lf 855780147877691534)) (lf 7181262891) (lf 3375481)) (node (node (lf 1225023081257508878) (lf 1134999473396285480) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 105565532897448) (lf 945846088681275428) (lf 105565532897448) (lf 105565532897448)) (lf 13724918087124272316500) (lf 89620667351068)) (node (node (lf 88521223348365) (lf 1135009369000935482) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722061) (lf 134152767569976) (lf 14832722061) (lf 14832722061)) (lf 1153058960071049406) (lf 927847087293972544)) (node (node (lf 96218610196615) (lf 778300) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832853149) (lf 9003002010946742485066) (lf 14832853149) (lf 14832853149)) (lf 3506491) (lf 783705505637187600))) (node (node (node (lf 1384581) (lf 9297978754052024352796) (lf 1384581) (lf 1384581)) (node (lf 133603213598867) (lf 945837291111759892) (lf 133603213598867) (lf 133603213598867)) (lf 16175177963) (lf 3506559)) (node (node (lf 14161436819) (lf 8855274919476792344620) (lf 14161436819) (lf 14161436819)) (node (lf 33539064438813) (lf 120957419880486) (lf 33539064438813) (lf 33539064438813)) (lf 2056315) (lf 1134999476013858856)) (node (node (lf 86441664369572614215221262) (lf 113255469711438) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130855776895118) (lf 15838576708) (lf 130855776895118) (lf 130855776895118)) (lf 3350935) (lf 113260637110350)) (node (node (lf 11342766245) (lf 6375997500) (lf 11342766245) (lf 11342766245)) (lf 876647) (lf 3211591) (lf 1080949679992307736))) (node (node (node (lf 1155085) (lf 85769960718364) (lf 1155085) (lf 1155085)) (node (lf 134152767963284) (lf 7453250307880231714852) (lf 134152767963284) (lf 134152767963284)) (lf 16175194319) (lf 1134996725959720976)) (node (node (lf 10330428900450345598996) (lf 1135001672419541036) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 9002956955159259398182) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68727329366077) (lf 864786796906020910)) (node (node (lf 4362346521) (lf 666609717040283660) (lf 4362346521) (lf 4362346521)) (node (lf 51132995624981) (lf 16375513168) (lf 51132995624981) (lf 51132995624981)) (lf 3359007) (lf 1080983768276009050)) (node (node (lf 8633913990596238000266) (lf 6051198665889813790732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1990851) (lf 3424599) (lf 94566053412888)))) (node (node (node (node (lf 1597575) (lf 113255335444504) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 76971183210508) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7047274535) (lf 3244397)) (node (node (lf 11745239183) (lf 837761897721184296) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 90165322743844) (lf 66524816023607) (lf 66524816023607)) (lf 16577896691) (lf 878294296783290396)) (node (node (lf 33537050976269) (lf 9298023804341949300790) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106338197510) (lf 11946033202) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735) (lf 927843788759089210)) (node (node (lf 10773348921001831055364) (lf 105014366863396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1126020867820175514) (lf 945866977925742660) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457327) (lf 6346382602065745772560))) (node (node (node (lf 10000375941) (lf 6862963500321660567580) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 115458653700116) (lf 1466419) (lf 1466419)) (lf 15906726059) (lf 3506553)) (node (node (lf 1204243) (lf 8855419032465845207080) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 1062939679261524004) (lf 67623924949035) (lf 67623924949035)) (lf 138554908754148) (lf 1080953531236483100)) (node (node (lf 990879889489084564) (lf 927847082126590016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14765605004) (lf 655420) (lf 14765605004) (lf 14765605004)) (lf 8658067521) (lf 105564055715904)) (node (node (lf 100617059360903) (lf 13557555274) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810589) (lf 134148204068944) (lf 1810589) (lf 1810589)) (lf 3440961) (lf 864770298930003984))) (node (node (node (lf 2885787659) (lf 837755300651417628) (lf 2885787659) (lf 2885787659)) (node (lf 16443187379) (lf 945837291111841812) (lf 16443187379) (lf 16443187379)) (lf 16980517101) (lf 878287698908119056)) (node (node (lf 10182981046450943836164) (lf 864785692092792876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311917) (lf 7453286337776762372134) (lf 68723839311917) (lf 68723839311917)) (lf 16980599027) (lf 864785697394393132)) (node (node (lf 1564833) (lf 1135020364117213262) (lf 1564833) (lf 1564833)) (node (lf 184725470322704) (lf 14764703814) (lf 184725470322704) (lf 184725470322704)) (lf 3457297) (lf 1135020366734786638)) (node (node (lf 1400875) (lf 129749620613188) (lf 1400875) (lf 1400875)) (lf 1892581) (lf 3195211) (lf 819747494782369816))) (node (node (node (lf 9731940491) (lf 1080949680529866780) (lf 9731940491) (lf 9731940491)) (node (lf 65424633258023) (lf 11006345252) (lf 65424633258023) (lf 65424633258023)) (lf 16040911055) (lf 94568939094040)) (node (node (lf 1269787) (lf 8855419034664868462636) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 11408998442) (lf 106115624272032) (lf 106115624272032)) (lf 114852675792889672658288700) (lf 981880387217866798)) (node (node (lf 1319069) (lf 9396019212) (lf 1319069) (lf 1319069)) (node (lf 64327672045637) (lf 134155183489116) (lf 64327672045637) (lf 64327672045637)) (lf 3195173) (lf 1135026965952036954)) (node (node (lf 24741897609229) (lf 90169349013516) (lf 24741897609229) (lf 24741897609229)) (lf 1876069) (lf 3391835) (lf 837769590141796376))))) (node (node (node (node (node (lf 286725) (lf 100063611633688) (lf 286725) (lf 286725)) (node (lf 33538124849165) (lf 93467883945996) (lf 33538124849165) (lf 33538124849165)) (lf 7852630117) (lf 3318163)) (node (node (lf 10537279629) (lf 774711500521963560) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 115459727441956) (lf 135802102669491) (lf 135802102669491)) (lf 62129722695761) (lf 105564055535640)) (node (node (lf 10537361547) (lf 864786791604420654) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 115460130095146) (lf 581699) (lf 581699)) (lf 141304224719085) (lf 864791194952532022)) (node (node (lf 319523) (lf 945832893937762316) (lf 319523) (lf 319523)) (node (lf 12544308438262509764628) (lf 101159633649720) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3309863) (lf 138551552344184))) (node (node (node (lf 1597587) (lf 138546787287064) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 738671709728833556) (lf 25841409253391) (lf 25841409253391)) (lf 66528037642281) (lf 3482023)) (node (node (lf 13892706439) (lf 864783495485456424) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 1098968476817063972) (lf 66524816023593) (lf 66524816023593)) (lf 16577880243) (lf 878301993364799516)) (node (node (lf 85837127537679366701088780) (lf 1135007169977974838) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328513094792527882) (lf 12348604472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105583) (lf 107214866661434)) (node (node (lf 15369347237) (lf 12819152934) (lf 15369347237) (lf 15369347237)) (node (lf 68725718605853) (lf 134148203872324) (lf 68725718605853) (lf 68725718605853)) (lf 3277107) (lf 7084306408210998558736))) (node (node (node (lf 1237127) (lf 774704905868115996) (lf 1237127) (lf 1237127)) (node (lf 16308953267) (lf 828743699860488212) (lf 16308953267) (lf 16308953267)) (lf 9224444023324234301610) (lf 3391869)) (node (node (lf 10403094675) (lf 7084333445201925619756) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078634) (lf 97867675353126) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16577880247) (lf 774711505823563816)) (node (node (lf 270359) (lf 1135012667535818816) (lf 270359) (lf 270359)) (node (lf 1695823) (lf 16375513148) (lf 1695823) (lf 1695823)) (lf 17249050817) (lf 1080971125838446656)) (node (node (lf 8486322024707295297670) (lf 14765514844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 778319) (lf 3178821) (lf 79172890951696))) (node (node (node (lf 11476770955) (lf 864776898415689756) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 91270471270436) (lf 16443187349) (lf 16443187349)) (lf 9298240007368016167084) (lf 864780748316999696)) (node (node (lf 3691192343) (lf 9298023798844391161900) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 91264834371622) (lf 516151) (lf 516151)) (lf 16846315707) (lf 981879287706239020)) (node (node (lf 1564815) (lf 131948912230484) (lf 1564815) (lf 1564815)) (node (lf 133055538421954) (lf 13556842570) (lf 133055538421954) (lf 133055538421954)) (lf 3473689) (lf 13087211604)) (node (node (lf 102815948431499) (lf 945866978798223434) (lf 102815948431499) (lf 102815948431499)) (lf 1925351) (lf 3244369) (lf 92367030124568)))) (node (node (node (node (lf 1138821) (lf 1135009369000722456) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 9395798028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 7852564517) (lf 3178857)) (node (node (lf 6346382602072256233604) (lf 6863008542915004121128) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925158) (lf 134151425392676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140753663541484) (lf 13086933016)) (node (node (lf 14698111123) (lf 95665565368366) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 134151828045866) (lf 1728707) (lf 1728707)) (lf 1153060609606910172) (lf 981884785264377910)) (node (node (lf 1368227) (lf 12819005460) (lf 1368227) (lf 1368227)) (node (lf 67626072694811) (lf 5369266236) (lf 67626072694811) (lf 67626072694811)) (lf 3244331) (lf 819734300642705424))) (node (node (node (lf 4630618117) (lf 6715371533333206204444) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 9002758786880050085908) (lf 96218744414351) (lf 96218744414351)) (lf 1925227) (lf 3277173)) (node (node (lf 44531361898509) (lf 927833890268758056) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 945846087204864036) (lf 12416639145) (lf 12416639145)) (lf 9224480056519836713138) (lf 927831143905607708)) (node (node (lf 85837127663781805736230924) (lf 9298023806540972556346) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698504331) (lf 120958627840056) (lf 14698504331) (lf 14698504331)) (lf 2056383) (lf 102265521111098)) (node (node (lf 88859811084653856798556166) (lf 12819251250) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1567320846287667228) (lf 129749620686916) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3359035) (lf 7084324422609508073488))) (node (node (node (lf 1187975) (lf 7084369465202851627036) (lf 1187975) (lf 1187975)) (node (lf 102816619585683) (lf 945837291111743508) (lf 102816619585683) (lf 102816619585683)) (lf 13429788193594314407980) (lf 3359103)) (node (node (lf 14161207443) (lf 819749698234925100) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026797) (lf 111061815083046) (lf 35738222026797) (lf 35738222026797)) (lf 113643749955258445950943288) (lf 981877088682983464)) (node (node (lf 221199) (lf 1080969471739166784) (lf 221199) (lf 221199)) (node (lf 13893189774) (lf 14093533252) (lf 13893189774) (lf 13893189774)) (lf 3187075) (lf 1135014321366990912)) (node (node (lf 57728185999399) (lf 16376127604) (lf 57728185999399) (lf 57728185999399)) (lf 17181671584) (lf 3293509) (lf 837755296490422296))) (node (node (node (lf 13624369291) (lf 927827293198991388) (lf 13624369291) (lf 13624369291)) (node (lf 134152768077972) (lf 8707610890496253411364) (lf 134152768077972) (lf 134152768077972)) (lf 7449731119) (lf 89619862044688)) (node (node (lf 12282159239) (lf 981879282807242796) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 91264834388006) (lf 1564855) (lf 1564855)) (lf 9298289549712696230074) (lf 1135001675037114412)) (node (node (lf 2214830097) (lf 1080983764853276758) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970752647314) (lf 14764703824) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3473693) (lf 13087211606)) (node (node (lf 6862972516324592599178) (lf 1062964968028889170) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1990891) (lf 3424597) (lf 864785690750451736)))) (node (node (node (node (lf 1138823) (lf 1080969471201902616) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 9396092940) (lf 130303739076749) (lf 130303739076749)) (lf 16443547813) (lf 3342697)) (node (node (lf 5301985295) (lf 7084387486198430908456) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 90165322678308) (lf 1515577) (lf 1515577)) (lf 7852679251) (lf 138549404860440)) (node (node (lf 8043618171440365453450) (lf 8043645207327418089526) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 101167015591986) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1056887) (lf 1135007172595253302)) (node (node (lf 10773096719422698307588) (lf 1062930883168428052) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1126020867820241098) (lf 5369282628) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3457325) (lf 1080943082922508304))) (node (node (node (lf 1155205) (lf 8855193845887406506012) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 9932668948) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16040960235) (lf 3424633)) (node (node (lf 9731956877) (lf 1080956277062549544) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 9002956954059747770404) (lf 1531963) (lf 1531963)) (lf 13724936101522781798484) (lf 107212853395484)) (node (node (lf 121506840682637) (lf 981886979388653626) (lf 121506840682637) (lf 121506840682637)) (node (lf 15906463885) (lf 557116) (lf 15906463885) (lf 15906463885)) (lf 2105473) (lf 927848738507571264)) (node (node (lf 127005338443943) (lf 1564740) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980353243) (lf 115455700910160) (lf 16980353243) (lf 16980353243)) (lf 3350935) (lf 7084369458605781860368))) (node (node (node (lf 1384593) (lf 7084387479601361141788) (lf 1384593) (lf 1384593)) (node (lf 8929061901273685835922) (lf 1098959680724058132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16980484331) (lf 3539327)) (node (node (lf 7748434236364146507923) (lf 837764096744439852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 11140923430) (lf 68723570860077) (lf 68723570860077)) (lf 8389615707) (lf 783720904101576748)) (node (node (lf 1319067) (lf 981897974504915022) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 16375513156) (lf 62127843434513) (lf 62127843434513)) (lf 3244301) (lf 981897979403911246)) (node (node (lf 12416524455) (lf 6375915588) (lf 12416524455) (lf 12416524455)) (lf 942183) (lf 3227975) (lf 85769960259608))) (node (node (node (lf 24740957921293) (lf 1134992876326518812) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 765702101975515172) (lf 1499191) (lf 1499191)) (lf 16175194287) (lf 1135014318145765392)) (node (node (lf 1261038683667218452) (lf 1080958476085805100) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 96718788228421268288241696) (lf 8707854085975643488294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68727329235005) (lf 878307492130979886)) (node (node (lf 4362346513) (lf 738667311078342668) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158341) (lf 120960372670546) (lf 64327135158341) (lf 64327135158341)) (lf 3490079) (lf 119857707155546)) (node (node (lf 8633913991695749628042) (lf 81373255860236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1990819) (lf 3490135) (lf 1135001672419213336)))) (node (node (node (node (lf 1204363) (lf 113255469662232) (lf 1204363) (lf 1204363)) (node (lf 129753983303820) (lf 90169885884436) (lf 129753983303820) (lf 129753983303820)) (lf 6912794663) (lf 3260781)) (node (node (lf 13892722831) (lf 9297996775047603634216) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 945846087204765732) (lf 31339772715033) (lf 31339772715033)) (lf 16846332147) (lf 774708756574732316)) (node (node (lf 51129237020685) (lf 927841586850152502) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 11946229810) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974943) (lf 927848738104918074)) (node (node (lf 10773348923200854310916) (lf 909817291058266148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1126020317460381850) (lf 990902974870536260) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506479) (lf 7084252365015470014480))) (node (node (node (lf 11074117765) (lf 7084324429206577840156) (lf 11074117765) (lf 11074117765)) (node (lf 11289920813158002606098) (lf 120956211920916) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16040943787) (lf 3539321)) (node (node (lf 3422724115) (lf 981877085797302312) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 93469628776486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2023543) (lf 89620667629596)) (node (node (lf 990879889489084556) (lf 927847084408291392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15839346828) (lf 14093533244) (lf 15839346828) (lf 15839346828)) (lf 8658034801) (lf 107215269314624)) (node (node (lf 6715398561535624495238) (lf 13556768842) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980353181) (lf 9003002015344788996178) (lf 16980353181) (lf 16980353181)) (lf 3473729) (lf 864770301345923088))) (node (node (node (lf 5033271307) (lf 9297996768450533867548) (lf 5033271307) (lf 5033271307)) (node (lf 12013838485) (lf 1098959680724140052) (lf 12013838485) (lf 12013838485)) (lf 16175177901) (lf 756694357259911184)) (node (node (lf 10537312403) (lf 864785692227010604) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 91264028999718) (lf 68723839311901) (lf 68723839311901)) (lf 16980599019) (lf 878307491996762156)) (node (node (lf 1269911) (lf 981897974504931406) (lf 1269911) (lf 1269911)) (node (lf 50033618231379) (lf 852038) (lf 50033618231379) (lf 50033618231379)) (lf 3490065) (lf 1135020368882270286)) (node (node (lf 32438747504683) (lf 134153237332036) (lf 32438747504683) (lf 32438747504683)) (lf 1925349) (lf 3244363) (lf 864783491727163416))) (node (node (node (lf 10537246859) (lf 9298239962830412316700) (lf 10537246859) (lf 10537246859)) (node (lf 65424633258007) (lf 11006410788) (lf 65424633258007) (lf 65424633258007)) (lf 16040911023) (lf 107213926793240)) (node (node (lf 3959660571) (lf 1080958476622889004) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922744) (lf 11409063978) (lf 140750441922744) (lf 140750441922744)) (lf 114852675792889672121417788) (lf 1080959579020197934)) (node (node (lf 12953329809) (lf 105012756250636) (lf 12953329809) (lf 12953329809)) (node (lf 51132995510293) (lf 15838576744) (lf 51132995510293) (lf 51132995510293)) (lf 3227941) (lf 131952335061104)) (node (node (lf 59926403964965) (lf 6789140486433576091660) (lf 59926403964965) (lf 59926403964965)) (lf 7315726437) (lf 3440987) (lf 864791188308672536))))))
set_option maxRecDepth 524288 in
private def p17829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9e2078bf4863706145ff42fb806630020cbc185032d08ae17182fa83c30ba4115418983120782184c30906510a0e183831a83630b9c1414187830e06c20d7c187035d08b6174822c862b0c24193419d830a06720ccc1850331067e0c2819e8483062c12042f785c60bda17ac2e305e90c16182831486230c14188431d860e0c721b0c30b06c10e4e1e1839286970f1c1a545798b8a15e22e1c5c50b8516862e285a082ab18240aa45718c1215c22f0c6090bc116de30486008abf18242af45698c1215a22c1c5b70b05156e2db855a8b5316dc2d445598c0e1562312c6270c491676313859c8b2f189c2cb458b8c4e162a2f7c6390bdd17d631c85f48c5f192432345fd8c9217f22f6c6490bd916c632485b08b2b19242ca460b8ca2182a2bac6510ae917ee32885fa8be319442f845af8ca216ba311c6230c5d181631186048c0718cc30145e78c66179a2efc6330bbd155e31985568bcb190c2f245e98c8217a2290c6570a41193e32985208c1b1954290460b8c9e14821edc60d07b515de30583da82ab15dc0aa45798af205522bac57502a90afe17282be85830b94160439187860e421c4c3c507110c96184832486470c24191436386160d8a3ffc2ed0ffd20660ea88189857063c61e494583222512512c2ed1449307621a8c1c982305fc608436f895a0dba18cc30506312fb62058bec98070b94601431f860e0c7a249c2f1092508de178823683df06440f741f3832207ca0f8c19103e10cc61868330851f0bbc147429385de0a4a14ac2ef05290d9e1878366859b0bb416642c785da0b1a162c2ed058907160c781c48383063c0e041c7831e071a0fac19103e90da61878368837f063c0df428d85de0a32148c2ef0521095e0c9825683ef06440fb436d861e0db217fc2eb05fd0bf617582fc97ab11d45ea491b882a246a44ac19118550fe61fc889498ab11dc24845658c72159211cc1bf038a108411c4c53846a029404e805898a300cc18b4c4f81ba306c18b45f78c1217da2d5c6390b552ba625a8317145f173c3184a2b945628ba2b0c5610c6128b605280a100510c5e1828316942b28fc5a0811d14290dae187836a945728ac516838315d128ae1bd837714553136178809d0925312e1bd8ba88ae717142b94a238206136c1af83908fff138c16347df94462a7c510837515411f76239847107f518de31c863685430a843ff87df053a1f723ffc2a905462242150c2ab05420a9c3ff4c49809200e402c4c478b46171a57aca65175a0de45df480785a222721b5c4ad06d50a7e14f880695db235c433885d059e211a517ca2f15ea0de45764c4596ae29141bc8b7886d703541b54945861a11141fd48d7928a239416888d6923700fc10b81a8912b0fac00e81c485930bb416448198076012402c429f853e0a9414d8894853f229c14f891a900f201c3f382991031310e01c80e31883006402c4c3f84ae00a40f58111059530f602481c49877108c21085349873078c163423f831608fa4a2c2d505b624b2499c87512660b444a24c37841a27f261ac30f01960daa512c4e30591288e61a8a2306e2289261ac37f06f22aca619c30f06d52d8e5b18b6b06922dd25cccb9917420d245d34c31812608b2165c2ed059530be17684e3059530b6084813e9857111403881f4985305e404280ba84770bc411d4c2785d605ec17e4c25940e28341018a18984708dc610c47f08f60fea189c3050625307e0c4805d03c130760c4806103c1173e30385ce8ac3181c2b04c1b8ba2158e2db856298330f9c1f484ee82870bac2a68142982f15341e74c158a9a060c1804c1388da0ba4049822a9823027405d4c0f8a7a0bda606c17f0601302e1828409062917ae20385ea98132f8c2bd45a38c82168a1b7c0d506dd0a06173828084a700a45eb82530521301e01f81a88b3319442cc44df89be13741fd41a9831a06a20e1c18f03850c0e1758302980b04041c9458981521622601c4db02060afa0a1c183060505060a08157028530061c180bf01b92ffe202819c863f107c021831e97fb01b41f683eb07ce07dc086802897f711dc2474bf98c3a15fa5f6c185005a2fb25fbc43108992fd60c281fb033d2fce219820508992fc62e5861d8c6618725f7c4f5096d2fb6105819e8bb7176c32085c686331034019838306312fae07484c101f2134c5f4c5690c1218f25f3c15b02b208ec2988292892711dc11d445389c20e6a227c067011d0f4622983d1089d1236246852709252f7e1ea842a97bb031c06281688c5b168c320862c8b1312041a8451385e208e2288c5110a46144a004c00900062f722aac5550b1117662c385a58c0e17622c6c5a50b19174e32085da8a9f153c2e94007800e00145ef4be58ba619043074a75886610c453a4be38c8216325f0c5d50bb917ae27a84508aa7154c2f54611885a15462a8861097bf0ae424c82408b4f154c2d345d58aa217525eec431064d2f6e2ed85a58c82186211ac2f10469161632085848b1f1694319858e97b31074216455d8c4e15725ebc0ef01da00a2180c2eb06012f56195835097a716bc328864485f30b8c17c4bd180ee02c25e7ca0704162c325e6c9fd151a2f2e1028a709793056c0b0813e833706140cd4bc78a52148c08482c8978b2d142438b42809b14a4025804d02d12f0e1068203140d2f06101820914e1) (ReplayFast.packedGroup 6 0x345e0f3811105890f4e06182411a2e067a0c4c031057202fc0c4859117c6169c2bd824107a6067a6a3cbe7062d35162a08d3f85ee16a42684d178b4615ea655cc950aea16e2653c17119550d8e06183629317104401a819e92ff104401a8ca686c7126c1b145c38b8626ca4bccd1d0c19170e4cc85c312fe00d42088d1703f207ec10489790afe262a2e1c999136e00d420885c30b0234162e7863f882200d418245c3833e07e40fd8d05135116a62e1863e87b709042d483da9a171504268863f0b8608aa4efc5410455236616f88d8934b112410d499d87de12f2318c38d06c515562aa85d0896b276c4cc89a5096a097c4ce8d13136e263c4e289b317de34fc31849a584c2273a25ac261139e26dc25a89cc91af084468244b5933a12d44bd45618b0a06ba25acd1304be09644d889b3042e0bb4175898f138a00cc1c184970182272426688d7096a158406e499d933a10344db499d93b626744e7840304c226924cec99d04c2277a4edc19513b6342c4e44d43886611326a0c31717e21132686c0351a1934fe2e7831897df0dec24b8bee9a7b133425a4d0b936e00d44d381cd1a1534ee105819a9a732fe42264d2f8836121c21545f98af217e467949a79a72269c4db8d03039234bc4e484051a1534e66978035136d34be69789a6800b0ae4002461b87fe106c243842b0c3611325f0cbe1062934de14f89b09a5f34bc4cc4d3585da0bc4699c223043210f40fb4d099a12066a2bbc5a50aed34c615182a9119934be0ea8d0293b7276c20284031339276e4ed8411134934b606482569a5703a40698d2997d203d2693c4130a1212f2692c39506cd01e602e80789a47111403881f69a4315f42154d1f886a0c5268ec3c7012e05523c7c78f053a1e4268dc411006a345a68ccca90251329e653819e8507106c1414d179a12067a2acc5810ab201ea68ac4a10979344e17682ef1a23035425682569a1f065c2abc55700f1001600180050312163c1204919929e0a8c48c45a18b421482682c2ed05e23412467c8e50536233a2bfc2ed05e232322abc5570afd3436684819c9a170c6c684c5811a0f173c1824d0580ce07ba681c2ef05e206fe02481be9a030b9426c860a9873150c0bb8c3899ff00d41888c77033512ae0c8818f046d129e25584a699fb136427f4cfb8a9230c267cc08702f204fa67bc11509da0e6a04dc099013600a2630c54518c133d61dd8cf4982f060c60b4cf58a8a143e232850e809b149c026823a99c7131407581b099270b840ef8c92860305fc04e830119c533ce07484c1071133c62c183da99df08f4676c4b104e533a654681d116fd0c060bf8301055a0bf2608cbd700520914148430180ae30440338191013a05fc18085230a4e08ec1fc8037009230ac01483e719d207d40868ceb84920b22674c0891821339e15180e7098606c2672ca1704162a2a069c4c109a1033e06980cf02d1338e28982350a4e11fc18182b3055a30aa670c1090595337e24080a906a533760fe89988117022c070814099b729f450681fd15f931a616781df18d13366293850c99af0b0417c8cd58b6216ea669c06718cd32ee65d830498cf10f40f9459789b6319a2c9c1df059e083c2c985970b3216fc0f0851905f106f605281bd0475334601b808e999312046644ccf846a059414a4ccd89ae13fa665ca2d04750e66187830d07313326054823a998f162444a8bfe998b0cbc089839c99870cac2918527073a05841a845738ae604aa660c1b3046e08d42988165052532fe0f18bff81522ffa65ec5d1060932ee2168cb98aa2172265bc17d191d32d601c8ae9005132ce5748058996315942de822a995f042c1da813e995b225419d4cab85f204ac654c5710b81329e63b8316981b152c6064c9181fe3242083c105020e00a2652c10d02d1324616c8c9099471494295850e9943077c57e44a7894e14d264fc54b0601327623781e08afb15442be4c9b888607da64cc4eb0595325e27083b30a1d325616f853d05f1324e07f8c9189b20b02647c549079d323621e81f0991715245e84c898a7a3212643c54b0921321617c84ff190718bc2dd43bf8a8a0efa640c3bd02fa305a30dc5510c350d2e190834a98ff15141dd8c3098fb08d411d847b03e931761dd854518b931ee2088c79806a0c440ce8c778b06174263ac2f7184603e2639cbd705250e7e276839e98e3036c07a4c6f88be123261cc2f9187202ca636c4e7021a09541664c6b813a078c289464d86620cfa2b9c5730c9931a608184db0581319e081839298cb01240e14c6381d203e21dfc17d077e0f3a630c3bb079d317e08083a709ae0e4a62ec183079d316e04380ba97a305f45e84c59822a13b41ce4c5781b604a261fc54305f130f604f80ba9873157c2e04c37813a144a600c09d18012f5604f8bd48c57170c3154c3183020f3a611c5690b81303e08084d706be0e42602c3b106cd300623b851297ff12042894bf588de08b25f3c5530b992f461de83ce95d30114023816894470554306465788ea0d4a32ac01700b1194e2068ae88ca329fc2068a8e8c930ddc51b464788ee08da321c4fd080e13fa320c193187d094e17782528473063c11c463985e2308a319c16f17a1189e1e18a228c13082461b460785d230c2150c2f118710a7e150829e8c030b8c60745c587863012194c15d17cd)) (q (ReplayFast.packedGroup 6 0x18ae3158dfe8bdb036c2f64e13910a1f6c154888a9c232f340ff8bce947b30fc315c62b1479347e0308d1e9497235447148d391ba210416888d2949314cc6a54a47948e292c1bb8a489bf709d46fd826c975f09d41428272957b10242018abc971b10142058411175d2e2e21081c28ca31944207841116ad2e265c4838306f22e325c4cb8b06f62e22707c03d12493836622837b07062d3a705c623092e12da704c35f01b62972703cb5312fe2a2a702c4bb09721f7248ac2d11229380e14e88009bcf08c46f347b983261ee2687c05d03fa343a700ca850416284a586cb0d1c012f0625d8418961b2f0458681fb1519081657e820516892f0e1008bc31619380657e8b4503fe29f2467c8cf0fdd245607f8ca68fd70a8c48a47d7919e1fac3fa47cd8f9a1f5a46ac8d5108a0b3c42d47cd85521f32528ca6106ee29426ffc543045537f650b84cd143528f62a1848a8c93192451e4dfb8192038a46ac2db05a223526fcc925095d147628e82c0810701f40414c9d855e36ec64e4dc78ffe371c512439d873a0db26f5c089067d214e26b8101074e0e423ebc85305361f5a49dc0890c69217649d82d305be217249dc88105a224ea15fc533087e07dc6f5806b02d105360a682be9bef0eec1a24df58322378e0c682189a13010c0c340d381d234240694c578752315a5e9cbd3192133362d480d28f7f05d40b6879e8f7337c401447b78486378c1644799882233323c7c7990f1e0aa415187b68f331efc3cc829b0f7137ce0ab83ce86070c0c0ac82929017037c09d47cd8fa20a743e647fd90160a743fe4d178486345a6f8c5331b2703346c94c3d830230f26f7c29103ae0a526f5c06d1bd537562a082f6924b032c0714817813e0d3a402c805053a205a48cc925123109361268dd49bdb35bc6084deb887e07da4a8c95110ca0b6449542539ade094a10ec191031a08726f4c06500c605a26f3c43f03e5379603681689bc7057c1484de1803e038a6ebc2a31bad377e1d88c309b8b05646e24ddd855237325e9cbd319f9376e07282949bb30c3c67b877c9a5334a42694dd78a7205b406d8dcb8966372a638c16d18e137560ac81570a5a14c4257826701ad142e29685270a160ce42864ccf8322063c0c98cce9ba70ce42464dd187d20fbc24145ed82da17b417b4dcf82b20f3a6e6c0db02ea0b7c1d486010bdb16f42e085650ae217b26e5c0e7098636826e4c03b035135f61638d7d0591371e08881f29b8b059405d42518a5a14c4128829502be0b326e1c0db1b41370621b84669b7f04246dec243059136ee0c78193051d364621f8d648bdb364407a438599e60e142f685f2981f0f1460784d70bfa193a23cc47d08f136e612582c89b6f14e425984d09b6b0ef46184db38a6636c65ee80e297d32fa43474daf8566050a698c03d01c5233e69888ce865306cc1944dad85660bfa33fc67d0cfe0fea6d5c247052136a61d883969b4f06440c78d869b4b01ac0f94c7581d231d26d1c1ab03b5368669484d098b7116c24640eb81d60e2218fc1b303b506be18f81ae82f305e462d492585520a6c4924d9f8c6a0ce46184d9d848628926cdc243144a36660af82949ae7039c6b94d97873a0e5c0878c329b2b0ecc1ce408381062f5a6c9c0d102d134265f480f88ac315842bd4ccd806a34220d7c41f035d15ce0b8814785be1802097c5fd0b7504b60808573199903ee0968145025d03de07d814701ed36460a681289b1f150463a4c478556205a318cc470c6131d60ba8c749b1b16a417b40a1814236326aac049008e0a522d2c00d1aa915562aa8c50863f161c2d2831e8fd70a743f54d8d80ce08d26c5c17f060532ee20e8cba9b13007c0474d87813a08d26c2c1790275360e01983830932194a6c0c02f197332e41824d7f817e18c26bec06d03e532ee2018cba87a7126c1e9425387ea094a69ec4011a7901ee02e807a9a7700bc1824cff882233fa672cce516fd34be0168d3a833b00c40ce40c186ea0302628c40318a134761ff8d2e814b0ba468e404d814a0132607c3a5181d35ee2a583029adf03bc6b74cf589c633d264ac171192932be0be8cae99a708546694657813e195a6bcc15702c202ea577c41b083a2bba6bbcd771af21cc416886c29af30b4c16f86a89aef1c643a682d90d5535d6206831698fb31f40f7432d865a028c1a74d7389860a0265bc3b5196d35c603380630a250ee61dc836c9adf06e4149468f82ea03d2346c68d0d1e0fea3c4c17102ee05d43c4447988f20fea6b6c3b10656330e66183cf02ae056c1ce852d06a135ae25184bc9ad3019c0fa4635830202ea318c499047d030606086308be317c431a4d6783ae30aa6b2c06703e501ee100812300f501e62e8855b00f1358e1a48d5886270c4c2e44d61880a066a6afc43d03e932f6017807b0ab632f26aec43d08cd356e202802d033d0d8e1c683628627154421440dd862603742e84d598086107c18e4beb85562faa6abc071088a0cc26aac017011d32761488293048e06ec1fd4c83812e327227ecc8309f9341e68386148ac7032c1b440dd8ac603721b7c30f06dd354e27681150595354616f82d91015321629e84d71909350621884091a81353e0c7818d03b535361888cb9997210aa6a5c0cf186506be02181ae862b017c2188314983f10cc1028c1e9a9314ac29284bb0a15) (ReplayFast.packedGroup 6 0xda61e183c505be0b4c43c8bc7126d0cae02f852706560d3202fc3691ada017a1b4c419077e0eac1b48419000612c4272852d09a60f3c60b81570b520e641cd84a11866009427484788b53147c1e1814b02a6146c1e285531b8620a2272c419077613922a9c3c3078a2524154882889d3000c20b8413178113961e7815b06a5134e1dd841997a20eac6b6836907860f144b98419129220a46eb8923099f0ab40a144199bba20a21d5c3c3078a35b443c439f822a13b4164436987860f146b6897086c308ac2d484ce864b0f941fb84bc8613043c0144283822a0e7a001c00313a20f0c1e2828312e2017c41484b312e60efc2a2887901b60c9414b82a905fe2522141c30913a20d846b683c7078a0a0a1b0c545076637cc6ca435989ca13a41fd432388ea0d42184c3c7078a0c8c19589610612000c4f8832306560f141e38c17127a27444aa83c5078e0e0440f82a906490c8e1848322864b147c0a581530a3634a2191c3c50786305c4a4800313a225c402f83c3078a147c0a9851b096625cc1df882910f2036c1548be909a50c264e883c3078a0ec41dd896512e612cc4b8428392aa258425989628197003c6f0400393a2000c4dc840112ee178c2f2854f0b920a0c605802f13060c441bb899113c5000e4e8800313ba0c241be838306ee27cc4cb89ef01960ec41b4430980be0ec44c6405f87860f144b240038006017c4dc4217807e023a02fc337067226fc1e389d10802017c18885c90bca0d6424285cd0c0a171c2e983610786085c1918309085e17a423389ad09e20eaa02fc40106fa27a44be83c70786261a001c9d108020f1c1e1897500be154c14185d70a9e177c2e38305000600bc192898480bf26044ec805f0bba175420c45539306154c4f0497593a210044c489b912ea0c424c4c333137210041be8989005e0c142e3854f12fb0a0c4f245e9878e0f0c1e28d691aca31642c4895e842f10042f48217042a25f418285c70ba60c244d5497d806a266a2f4c40112fa154e017805f0bb60c12184c3c70786018421a8308892f17942ee436186c226e220cc28313ad0d864e883e107fa272c20c8553092e00cc4ca837d0622171c4c985e906c126561f083fd13e626544bb85e50b920c441bb8c3513d9125e2a983e107fa125c18289938b9217944bb89f313de0df41b3898d878e0f1419d832b12a925de1e38cd68aa710541fe855312eb171c2a782831375154e31f831106fa268a20cc9cb13a20f841fe83c70832154c0178497060a171c2e485d30bca017c1ac848712ea10544d08d25133d25d64f78d2513d5154e4e883fd12ea0ddc1b085530b9a0c424bac9d1139610644ba833912ed261e2eb854f0bbe171c1928003060925de4e889cb083225d41f083c712ee0c642e485e506b2121c60289ee92ef0f841e3897706b2121c4f78c35132d25de1f083fd078e0f0c2f185e50ba617241828003064a261c19a8c3513cd25d61f083fd078e25dc20a898d090e0d642f285c906320c441bb89748833065420c8993067225f24c9c3fd006a0c142e385d300be0ccc4df405f878e0f0c02f4987866a264a4bac987186a25d224bc377062e2f9c1b0c3c3078a125c1b04db380d200a24c8c37d070627946d9899085070f1c1e282829c4707440ce405f80be0c9266bc48706b12fae065802887830f0466b45478a8e0bfa559c17317d512a6604819e894b12a42528534953f0dcc54f45e786ee2aca1aec35d0bce172a24ec49f093a14d2666c1770a8233341154e2182de0b8403b812a85f305dc16e82f897eb025c5fa4e1f88d60d5c2454cc18366330410981da98ef130426945f58a9212421bdc0e90982150411585bd0aca17d431b868f19e60dec2684c23984637fa1c7c46f05d20f0c2de85c10b7217d4052860b071e0e22301c2df194d0eb61c083190c060eb25f6cbed18ee07440e78a669c3b10ec1984e1b895600a45168049047516860bb82f8845b0f1c174846f0b4208b24cec413133a119a70cc30d07e20f8c233833a96fb2d345b7837f14752916236860a947f29145a88b7d070628fa708c37f169d36161ee83e708cd30e61ab8c3897db2cc45f68a7a96ef2d445bb8379147d335e2328510906305bc17080770259202e0ad8161010a361440580e101350a0621c8466829b16f42dc85ab0b5e0534140459b811a0502160cbc51679051616781df0a8611b40a281e10292053c66b41458b3616642d885b90582051461f412385a620c208fc11f024628d2675c0711a4633ac0144897906622a416c889690ff0b4c43f4e0f84622e2a706c4031a752fbe2038bee957b104455e4db38272383a3dfc1730f7d36562708d949b57151c6d64d73898e36aa697c2a31ae50f6e2058d2e8317062c1ed4d418066350263bcad703962a2a5f6c1cd159127fe5998b25141629ec20489ff18ee2fb24ffc3050c7e00bc4ff4bcf97e20c4203cc02f00f20c125e6c03b1c2d28265e68e11179e07f450c4a01839a31124fdca01041a080c10489fa94032f2c50081ff14112f2e1058bca9a1b00e46d94b8b80922e2a301c6030b9531162088d0c8c9338343248c44940b285c0e68a04884310845a14e17882a06a266cc52d19b1291670b8a4506fa28da70bc38106fe2d5a70aca8516e20734568442194fa073456541c188420702447c11d10cd20be44782d1105d))) (q (q (ReplayFast.packedGroup 6 0x1b043b3828b0eb60d7c310867301b61a52339c30d061e296452e834914a918863018c8b004e0054071460392be20c41dd878707621de426b862107421e0416f81710c061bb42258c888c0720c4310817107761e1c16f860307621de426b83a1061a37ac2248c888c0720c431083b10ef20eec3c384d707420c34339816f0c060cfc2248c1506020b7c6444603906218841d8877902020eec3c3874f074201d4301895f982a0c02418c767061a305c180833b067a20a43c389730d820b7c1d48b409053008c00a83bf18fe1194047465d82da05cc32e47d789821dca3b5c24304d51d3e29d85390f011d2e1e283c30ed51d1e67d830d067a022470c4743855215ca342c30d061e1a1239fc42718ed1c46156824304dd1b4601183f1052e0aac15186d10e22090c13681a105fa0bfc0f9815712bd1cee07487728e6f024c058471b89821ada37bc46f12f11b7e695876a8d5b11ac414469185be183a344ca7b0f322c92061c49b018519a620283d28c9f02543364621877a1b0230fc28b0f05163e68c85a0825305c4080812886c701dc6534241806a10446a383628187030c15c82410b1e30722edc3491a76176c18a46199c16187a218c1090589067e0c2840b086233c40cf4009881210c422686190c42174c2e78009060916c6121828f051a14ac3eb4579883e3422290c30d102d0c06290830118fe1d3a290c3010e9e008c00a830d0af214842d88831011d16c618083bf0e9d15e6180874f07762592290c30107761d3a180c3010d5a13c41fcc30d077a0d564b9833c86030d5405a86f705d20c343a5873b0a721a441fc82d90af2182c32786450b62324c36f830102de19a40448deb067a11241d084fe860302d437b82e90e961cec29c83550d2215e429083f901fe0c022bcc3c3078e1d0c6b6873687f30fe41aa830f061a1c6c141874302021d2c29c873b016a1bdc174869107861484180c3010af21cfc074868886ab0c3418784d906a91a4605a86f7061a11a4237834d0e6d0c0605a86f7061a024c04b8669102e1cda145c30d08e902d605a88150d2202d4180874f051625f43a380a90e6e0f8c1f8830d0dbe119c2258b9117260d245ca43f982da1a22145c0b505161a44180874f0d5a027416c82e10e361b7c63581e3046a14b4163824307f206844c0c089043125f605a882b88ee20aa348cc7f01690a2e48b80b4838b0a2c0e246858d220a0c34240b5982a02d22efc44b19f905ee0bd85de92df14fc2138ab29063119419d473b89821cfa05ac0b50cd215243148bfb07761d3c1d8874319161ab41d0844908be1b7c41885390e9518a66458023002a0c3419d833d08be023a245c1e3043102d63a380b50a7e1d2a05ac0a90e6e1d1c334835707ea0f8c05a874f0e9612f439d84b316e902d6334874701521cdc2358357012a0c344be83bb016a157c314896f091525f60b986888153120405443558e36135c141874281530c34054835492ef057c0ac813c88eb11d41a64975861a11a423583550ea525ce645808d1c3125c6074876092df112419d4965861a0cf2082c10501be04f22f8c4c1055233cc2f884d092c701bc1984439886e10e429a495188c611641fd4939845e32946af47a585b61e9243fc437087a30da42dc95110fe216c16f893890ff0b4443f4961971a2af455283ff1545257e29182ca924710f449149559ad609aa4a7c06306a125260ea81a8927b00bc49dc403083a32e2409cc15102524de29285310921248e6af81f100d608ea312cce918890c8e019837f189d027e04f83228c1310f410a8d688017126400545e1978630922c6c609151a081c50c411b882e06a2079c095078e16f42e085650abe0554079811b0161114610184510b1a3072096c3a702590d2e0fe8d1a8683235c2e140b38b8217841ab846b012a0d2c04a83570b8216fc2af86250166387c03a84490681245e04e8178919f129c12b48798a92117c247482b813a18d42a48cfb0672123a414c3571479205604e893a90172464415480380722faa3ebc15f0591183e29e8101074e329a2fec095187117ce2638247052917a62a582fe89cf139c6dc45e38a96362a2efc2b305f907060e084908bbb07bc0358de48baf2e2452345d581ee05d465845a98a622e2c14945a382ea0dea2c2c52b0591158601683d28aa70cf470e834489a7134c467451f854e311a28dc82b054a253a28bc2f10a9211dc29a44e9848a0a32272c40b1a720f6a269c2f30fad10b614c81ad1591047e08f89f70242283211fc311145e34f2005c41d04f2073c216860f0b0a168c0c3800b047d10661098e16876b172c30e8d42872315840cd4389821605f41da813c86d30e8c31343618a2e14541af83890722054e2fe85f280bf1f742484003878e000c02f83c3078a257a0a5c80b1851000e02f80030962147c1e3814b02a6146c1e283b1182e255449e8961103e0aa46e18da110da03640be810b02790c261db8cc48227044c184432b806e36ca02fcd6d00be15341958553083105fe0bf82fc865710641e2805f0a920f0c4b7854d12920d842a2832b000612c41b484bd04ba104c4e94361800612c428f814b0a36121c1b0441987860f144b8432b80be000c25884a3065615142a6836887570eac154829d10050eae40a82a3122d0da628f83c30296146c1e28973129225c41b485531a7d) (ReplayFast.packedGroup 6 0x1c14390872d0e620b9c262853b181d051e0c683e507e606440a3821908cd051e0c681911412087437386ef0db21b84075c4c501d504a60c681910ee21c9435a82d902de04a4504821d0dc904a63b684490d5a305439e40a9828e02a436b818d03220c3c0948b0c861f06340c88cda825302a41f2802107e6004c094846709e20efc1aa808e828f02a436b8c150dea0b3c16e86f3061e1c02094c12919161a82094c0a90042004c08c808f067233ea054c18d032202a4094412d831a064410d8219089201d4096412987ea04a40a383c10d41051e094830f0de60fd460a86f50dfe150c0c9818d02e203fc168827304da036414b82f70b8215c423741298e02305437a83a30d420b7c0b883f5032606341fc81470b8215c413980d909fa1bcc0a986fd074e04a227ecc150dea0b7c0b880ff08df049403a8df487f30fd40c9818d07f10e8e1fa8193031a0e8c1fcc29704d90e8e1d1870087c702346fa43a387e21bcc26c8c150dea0b4c37f854307c61a0437c81750c0216ec31784ff07461bf40468cae87eb0fac19243f18326064421843eb831a0644232821a87c706340c88449011a08821e3c19316310e660c78aca86d306340c8898086c314ec2ef4153822a054a1aacc7f0e010c3e0c981910ffd0c3628185150a01052e00a814a81eb130c07385650b5618dc07a8d2f09a20364677430185920b142218d6485cb10442018a8a851714f427e82f4823f047c50a41538326064427682cc816b05d4611868e8153117c10d402786922ab200ec2e3020232aa00ac6c1015202d400e8603004e0054186830f02a612cc39987730d320a0c1fc877d01c638243624153815202d41fa83e3097a009c00a830f174e2ee41bc83710c422eec1de80e281531da4187830d003a1c8c1418763078602a205ac1530ed2000c054c3f90d660c3c186801d0e460a0c3b1810109ae180c29c86950d1625c40b680a90ea60a2c37d80b505be0aa46c7428b85d21bda054c16d12e20c34054834f0df6024417486e282a70fd41f184bd0c06054c17283f906c20da41aa837907620e641a483010a7e14e4145430187ea0f8c25e801d0c060c341e387590e561aec3be86850152205c6ee865d0dbe1b4418043c7804e005407183f507c612f400e860307e20fac1af87730e4e1adc3468ddd1bae0c04388870c87330de4013801501c6295a1aac36907ea0f8c25e835486d30fe430184b30d8a0c3c186801d0e660a0c3be810105ca0e0c1bb8027002a0da4071867286d31b14001830d0ebe1dcc0548817069e1c0c33b809105d205bc34c873b0bf10d861fc82e507ea0f8c25e8027002a0c3c1b0836906e2038c57a4369804e00541878bbf06fe038c5314361804e0054187837d06ee0e0c0718a6086ab0c3c5bc42e585ca0ef4172830d06a90b960a983f507c612f4301830f06c20da41cc83c709661b146ec83a505ca2ea21e3c30f175a2eac1c686bb075237621ccc3f507c612f400e86030e661cac25983a317590da61fa83e3097a0074301830d061e0a0c66187330e3e12cc5cc436187ea0f8c25e8603004e00541878361175612cc36280e30d32036c527436187ea0f8c25e8361003a009c00a83b107320d7c35d80e306d21a121ccc3f5004e0f8c1f883eb002a1adc071868d06d3036c5294361803a180c186830f06c1054e1fa83e3097a0074301830d061e054c5ce8ba106c312cc39982830efa0b961af877282a70fd41f184bd061a2dac17283f507c612f41be83bd02a50b960138015061a0c3c17283770706038c52c42e587ea0f8c25e8027002a0c341878bb306f2038c52d4153861a0c3c5cf8bb106ee2ed2011c52b0a19007636083f90c060b9429c80230d661c6c00e830105a619ec15481751b1a36da00ec027002a038c01182f3016a1a8c35983f507c61b0425e8603003a0fac187867b099e1a9c0e382a31456175c0d682b30d3903ae075815306d10b9601186c107f21b12145c61f0ebd008e30186c100461da41cc80ff05ca0a2c29f87830c520ec43be87730c9e0d82172c30d061e135426d8da90ef90a2e30182e50d82008c3b483990fae0f1c3af80a9051635b438187830e961df4236860c878f180c36080230ed20e643eb80ff0cda1e0c31483b10efa0f1c38180b508ee20ac168867706c621e437843c7878e0b94237860d8c1a16dc313466d878e180c17286c100461da41cc87d708d618342db866d0cee1d1c1d8877d0c4f189c3b9466d878e180c36080230fae0b9423580ff02de0254511864f8e761a621ccc30d061e0e841d283990ef9008e186830f00460e841d383a90ec60e661cc83970a43055c052c523079d008e376868b0dda1a54301853909b203fc172816d12e2008c05286fb0c9e1d4c3718521012619b2371c30d1ada0d343a584691445193e1e386f6814b25c40b68603015202d43a98743078e17040aa88150c9d008e376869505b2180c29c84d901fe0adc172802307e207d437180a50df602a405a87530e860d8c1e385b90cda182c04e897518021d92052c97102da03fc64985b50ae2029471087530a4219b2376c11907ea0f8c36084bd004e005418780e30c9117b62a082a90bd91a5634a86028d830c341dd833d10520cea075c35f01d51a5626087608c43297c1bb8a4c8c07180c31483b10ef218843b7462999f618a2310c6031916)) (q (ReplayFast.packedGroup 6 0x320c38e809f1626083c2338bd507f1027e09280f5000a07e40c680210322004c22589fb0e5a023c19a809e810b049409680f5000a3054054818d032202140d68c15000a03d40968125010a02a40c881890e32077c588810382a20ce40a9408581521aac35c86a909ae077c6348103028a16d42d985af0d7a16dc2ce85b90726320c0428321013e1aba0d6c7410e5214f40ef8bd3122a082c5394189820204b407a8005031a064429e8171194e2f2c642412582a204940a9c46f00090546096830f000904b607a800503f230540c9819105ba0b8417384310d5503d60028c15032606443a680f5059e0b6c39884310d8503d600280a9032203d436a8399035a1c5c2628ca10e6103d660a874d031a11a414b82af0311021629e85a1192a196a002cc15032606440e580850dde001419382df058a042434f400588d2021437781cb000a0fdc1f283f307da19fc157829702ea18042de86eb0a7a063407a86d8824b0ce40a84085800a072c6a78297031a064410d8df5182a02a41748193055e0494096853d05be02141f18d770cf21afc3528153058e0b1407384c3066e1ae426a852d01fa05841e186f706a21aba096c18d0e2e1a5c3c281750a8204b41154125831a04940c4c7170d2e1e140ba85411baa04b607a85bc824b06340c8821b089237d429e8125010a18042de85bb031218bc09684fa8313064c0c6819109aa136416386830e0a03d43974151832606441638521058904b66fa8125025a02160bb81750cb2021433c412d824a04b41f186a4825b18042de856503260634258827301b20f8c33c80e70d1d049629e818d0322086c2248df500ea02a4174819302e215cc09685c10b7216ec2b8862f031213ec258827301b204940a880fd01fe0b14382872f08be130c522872c831301d40c9819109aa136416387290112117c6b686650e5a17f438e40fb8326063407d81890619072e0028c150e9a1b740e5821d0e32054c1f887410d561a1c3a4816d0a7204b210ec21d03263054383818d055e0c9210ecc150e9230546fa8687043a05cc0b68667010a1aaa10ecc151bea14040738c150e9a02a4049821d07c602a417486ab01fe055400189d4843b14e426c818d0322086c224864b09f612cc39c41cb982a1b746fa8c150a0230543a68221031a064410d8df50326054c16382c507e20cdc3a0852d02c21aac22f8339074e0d443a2821d16dd001660a800503961b746fa82271aee021400d4227982a09fc36641cb85160da41148005182a0fdc0c683e507e6063c1f686ef0db60c9c29e8acb136a29f40e582f50b8216e411381750cfd0a2e1148005182a0a2c37786db0cc20c9c29e81770b4226d414c428b982a37d413f808d1aed09fe0c6818f084108a600280a905d2064c0c781910daa1b1c365828b0a7a0da432f8acb136a2bf458c809302ee04a411482bb0b8216e40aa8d0101ca09fc25f82950d910c9e1d186dc853317042dc822781520ba40c9818f03222b2c57e8b19035a08a411382bb0db234040aa84bf1bb50a2e36a82d30d9508861f18d7683130364676400787521c82002cc150152064c0c88153058e0b1426284d50a4603f40ab80050e9a1b5438b877b053206b4003818909520e4a0c4c5ff0b56338c3b84007800a1b542628717056e02a40d68c150e9a064c0c6818f032210b40038aca800b064c0c882c50212055c1638523098a0adc60a80a9031a063c110828b09fa06b41e986ab064e0014216800794ce2afc5638c1d086a01840c4859117c628a42d3857b04ce001c56d4005815206b40c784ff000a140e19a83ce800b054c15b83f7032600940c6818f03222bcc5358ac315ba102c219800506da2bc227fc337159d0c9e0c98191058a04241e98de30d3d001e003832687a702a460a819303220b1408482210516131427e81ad02a6063416f86dd0e820e9c1e98219031e13fc19c8ad48a03022433344ff856e06340c7819114de2b1457b833515e630745f1857b13162baa1e9cc1505be1b740c8818d1349001624d800507a513f638382df0d490a2e36682df0d35088660a80a904420a2c0d684fd0d8d08860c98191058a042416384d5098a054c0c687070db21c3c3528171074e088227ec19303220b1408481530d9a1b3c34d853d02e204b2110c60f04423222145c18f031a29a40c88ac1056e0a2c57284fd15c60ccc5708adf183a30244c544fd832606441628157058e148c254c3a1079d0a2e0c7818d182a0adc0a9819303220b1c26a82c502122b0453489a50dba1b1c373869f05320e9c0b8860f05163214016840f0952307a262c193031e064416382c50a563662237c18d03222c32234c18d03260c96192826c8443112403a822087f31aa403b866487eb023c187427d857a09ec13e8a2285f314f417c43c18cce1994168865a87470b4c36d435586aa1a7c16886da86ab0b3c16d86a885cf1b743a682d70e310b361de8bc8843b0d5c39a401b8036004c02c414782ee1ab2094c2d30b4102a605484ab0a4e2f4405484ab031e064411a815b0a4e0f3c0548da70956063c66481910c8e08d40ad8531199e064c0b0852d059a11a40c68021002631841d88147043a04a404783390435087633a86630cca19c433580eb0cdd051e3ae87090ea21d5438e80eb0ead04a609481470d4a1aa435c86b101d61b0a0a3c1470e52) (ReplayFast.packedGroup 6 0x135626a82dd05b621da26dc2dd0f4913564a382e110c513463cf82e10f81033623b8d71006e0b9c17886091272043406682c90a461242262c2c911290aee15d82c881e303c40b4425584aa083a25fc41b095112de0eb8c648953100c65c442b88063602180c42b1a0a1852127c37f18f107be01b80491aca019c1f381ef000a00a40e3810d049e0c02247c0c9005110ce62d8dc885d30ba4219447985da09246f4802888df38045b9446982260e6a228ca851426081c59e444b82ba059c05d439785d20e5a0cbc559032d103e48c880510150a6e49f829b123d0676207819c888301f4014430b860e0c2c5ad43c788e20f1a219c441066110c627c83d0880f10cc22841ff880e13cc30c81fe81af02ec6bc80d7013510b612c8222881704441fdc10d005103b607680d687f3354c1b743f7928a10f419f43f586fe31421f9c40117b1002e200800a823700ec08d42fb87060bec60d8d7487e30fc41f98a6306fa293a1f9c37106e6294a1f8ca5114c90a2e157828a8333102c0cc43ed831e141428384571876083a1f5c48717e50f962ab8d5a87c7204c41382d310190f6624c82791afe18b469e43d389ce083a1e3c455091d0f162aa85788783007c0fa40dd806603721d9c40f18f10e8e25b83d90bd50e666a887cf05a61f421c9c45508b6083a007c00f0ca90da601b8cb2862b190c18a8bdb17ed0d862a08c74822b04542768dbc86b304542768cf706d60b221aac071088a07ca00dcdbf0486087400d40a7814e00a2195c57706390a0e67b833505050c9e1af85f0802b00546754325802a2542187c01519950c3600a880285eb005419542e9802a0d62089c0150225017e00a805e85cf005470d4107802a041a15ec01518e50aee00a87b8853b00547024083802a020a14cc01519390a2e00a8dec84ff005423c409b802a026a13ec015182109ee00a8c2084a7005465a4241802a1f72114c0150c81089e00a86388443005426f421d802a2f5a014c0150051083e00a83fa80e735e403941ff89e60f420f0cb0b039a2afa0c5c0bf0932062a0efc39b0aa5072e2968490835b058c29a418982ee08aa094c53d0251054e1b8824082a310242ed408587ee02120a6c4051c4505160bb8dfe825b03b427440038006270a092c015044a02a451640fb805a343a07ac2f30f99027e0b68c56810b131c12940258942352a010c45d1bed006e2958294802735e467c4007940e07ec4fe4005800e0efc0024007800a31fc00d80070042004c04283f50d3d006e0028c7f0326064400287ff000e006c07a86aa8037050c159801a800f02140038193032200143ff802100263054012866107820fd2012cc7f0009001e60a80fb015a064c0c880050ffe00840098085011e04940428025000e03ec0968101078605bc0c98191000a1ffc04f86e501d219f2096c0ad0042004c0fc808f02890096012800701f602b40108013010a023c002812d028a1b9c081c45d020505160b780a9012606340c8807713f6164a096c005032606443ff8125861e1b6a04fc0a901260ba42ba81550b72167c2d085190a82078439781df0dd50096054800701f605bc0498005032606443ff82e9024a0514012872d0eda03fc1e2809f0aea16e40a6409f8eda03a43494025832602a40b78093000a06443ff82e907ee00942a18c3f0b7226d42cc8c13013e15d407e80ff0e520ecc096409f815211b40c9818f05d2039414a84bf0c16027c0c98191000a1ffc0a841458326063c09280a9000e03ec0b78093000a06443ff82e9078604040a2846d0a8630fc2e085b902aa039414a84bf0c16136c0a8c72501d21a0a0a2c145029b16842a0877e828b064c0c880050ffe1cb405485b90b5e31a404286e8824b02a400380fb02de024c0c98191000a1ffc174818f024a0f0c08081450e5a1c4c3bf84db0a820a7426185a10b8205340aa827b1595051608083c3015205bc0498193032200143ff82e9187e17040aa81450e0a039c3414145815211b461f85b90b32181c60985af0a860f0c04982e909b6300c305827d0e2a13043854125800e03ec0028125136a0eec054816f01f630fc2dc85991826150c23680050a8a064c0c887ff05d205143bb87290e1e130c0ef860b0dce13542874145800a15141fb8025079e055c096cc3308a5049600285450e261dfc3ba8541053a130c27083b30b4214342de84b10c6e1342081c545192d001e05680850326064400287ff0e320084009808f000e1b7207dcc1501f60b4416a80850db903ee0c98191000a1ffc60a871901eb02141aa409f857a0f1a042c3eb0009001e16a830e800b0084009800503f204b404f83f5013e02141d0812501ea00140548cfb01f6077c00386a881f70f941f9800503f2119c04f8125025a03d460a81911626112c39686bd0e8a324466a8c94813f00140fc83e507e6054c6458466810b021409683bd16810216092812d000a02a40c8808519421aa2042c085024a04b407a8005182a02a404f871903be03fc64985b50b6616bc2b8859d0c8a38841b086670e8a2f546418734813f021409680f5000a02a40c68c950b7216ec2cc85af0b2a324c04f80fb03fe0ec454c40fb800a02a407a8c950b7216642dd85950b5e324c04f862f0b8215c4081812d01ea00140c68a9903fa03ea04fc085024a04b400281f901520f941f981911622)))) (q (q (q (ReplayFast.packedGroup 6 0x39449b848d18de2f34066800f090a017c0c2cc671abe11dc2498c8702ca1654181405f81ca12346378bcd08b6001424282510606152c02f8495083e06140f08d1a830b06145a98b4916962b3457f8b4d080a0c1c20d8349008610d41954303856a0da2128c0e5126e0944156c54b055a0c0a128c0e5091a31bc5e6845d08b600142fa8c8b0482094400382a702f216cc46985ad0bc6175c1c784c111ce18f46db43ff801e00e402c82bd04b635521f6c46107d90fae1ff83ea89d30aa463a43278a820c9a00ec171003912ae29c85da8847033427442fb80660bea187c4ab061d089e00282268427084c2114393800a0e4a2c7c05500a200140144433835610ca079c17301e50f0e0b7858e847f103411f401d878600722edc2a31b950d8e16d836289cb082c272427d9b7609f20fecb6b16c6347c58741e18bb6311450281fd03c10da614f85e085d30ccc17481de826f04dc09983688c0f0904212418b88020ae40c54603800a0ad427e85a68bdb057c27345a7856a003c002803b1032169c2da45eb8f5a1e6c3d385ed0f151796123826a8bc7180c46f42a7854e384a24dc02903d304340f4415194162cac5928b2716660544594441f95022a0c5338a8500c229c2185c19f12fe178a0cfc30b146e2b345aa8a7f16922c6c5a78b4b0062107c24d819e8bc72a0c50f8d41151914866aa80d0831f14840c7828c80e700a404d80728a030dd42808baa89bf22cc45182a90fc50af66dd82bc83d300140f482ca89b32b2c0e78b428247048c44b82df05a2227a091c83b024620ca12ac249058908b613180cb1a6507a60f48255059107de69184e71289025e04b822c838301b40fb40f995ea137c62583f0819b31bc63f8057019a03962f585f4819b015c26c85e30382033444287db1116179406684d90bc6070444282a902ea24dc11585bd0aca039414986071105039607280f88c0f0aa40ba80e701f1136626c882b0a92075c0d589a718ca072c61d45ad8c0e1fba26cc4d900ae070406686c718b612342a48d9f00be05942f944d980ae13622ceca91155e2aac53b80c3152d136660682b4838317d423b8531038207245c5804f00a633ec0c08dd30177371405d82950132064c122802887cb29f44bf8b3680bb2d0c5068a7d15fa01741f241c1981a0702116c4d9045907060e081c9019a1fbc46682b511ca182c0d58ce70cae16b446d859d17ea20ac46341c183920bcc15a882b0a920704305c1c9091a2f345f645f785b223422b4c2d111b10e3e074856886f705d42a0822b01d20dec260838f11dd16ce2d988f28ad317dc2b48cf306be238465b8c71107d181e3fb82d30fd9180e42182df11f5038606f80e10051175e2eb81750bca08ac2de856501f203a447c884311f6377447645e58a8214f448145d78fee0b7c3e545b391ca1fd44238dcd120515de2048bcf08990f9601683e4854f0a9c47282a50fe90a9e15382ab0fdd1316442888b0fb622242d1888688f306fc2124433934e30ea066c1f900ae10cc06642d592520b5443140cd891a1174066435b89fa366a0bccafd167a2b2c59c8061167503361ad8179017212340fc8cd3019a31321adc35b009e05e40e580b9006e3034043800505ae0b2c163815f08f10d6e0bc848d090a02b457e8b3d066e2ce424b8b3a82f3175c6bc835b091a001c21e8c0d00ae07e40e5817905ae0b2412182b5053e15da1adcd79181a015c24280ad03962d0c59c841b167a29f4506802d000e07e459b863f0b6612a42e48acb03a217942bb835b06920ad459d8285098905e648b8da502f10346177821d005205a406882948c032b545b78b0916ca01845ae44298806341c21440f195d203c22ffc8c50fd222a445a88bb0bfb0aa42d145f9893a12f22f8c03313e90d863f088a1115e0d8445645eb88ee2e2a2f0ca0b16622c945f6893d159103b612280ec8bbf2bec5958ac91652018459345db941e29fc0fe8afe8baf117424645b58526096414a435d86ba34ea2d9c035083a073425445a7843a0ad22c9c3dd07d212f2037c06f02260cc224bc34906b6125c68f408381060ad2030c43500c20d245f08d628b1b2a1459e820916e50b5e2c6859310ae0b5c43445a192f6273410589988b3f2bec5998203164516665058b33041a2c8a102c5e1040a30922cac2430529164e16782dd10bd16461cc87d88b1b0b6c17082d5125d15fe4d4820313990c0650b820d16fd07be53e8acb166e101420e8300819b03340f744a7893a129c139420194f607ec57d400799b6001c103820114e115ee53e8c79166d155e0fc857f0aad15de5918a0b040e29ea2bac58d14fa28341058b448ab329ec6228b248aaf26a466e897a8aab100c1ff8b548a7700cc50f4291926e0a42290c4fd052114661d8864c8a1f0cfc1a283b11aad111e295844688f710e42334447888e13f21fbc3ef07ce0fda208c00f18cd072e29181ca802f11ec00781f4801b005c006424f8822093a280c37f07e1137e1f8838315e9003600684de89ff13444a94343912a0d0a1cac3951aad13f626484c7041d13ee1d8811689e7248c11b44ed85c2206a274cc7f1b8101ae03580aa89b7219416a892a8017133400541a5859613ac0d2406580ca023a050c0a119a1134648e82a31035108e20a8d5c838b108c0e243d389b613420d2c005034a0f4a26fc01905cd) (ReplayFast.packedGroup 6 0x17e01a818080a7292c17d4025817a050c012404196662cc459a8b2b165a2cbc24381fe804b02f4012805f008202b4029804f02a20a7c07d80d7031a30f431a8099013a026c1f381c3025905465998a0b164a2cac5988409090e0d72020c0bd004a017c002800f0656010414f80fb067e035c01d8819043a0a4c146853104860b9c691821f040a0a9a06bc2c501ae121c546862516a901060078b3314162c945958b3102a22c9c4ff802f1816106c01d85c70b9601642a7861d00820c741f5834715f6111414440fb852a1f9407d88a4852b147c28d4099868a18d404c851883e72ccc5958487166106a601785f0830300b401889f8825328ec1c08b7481af11bc02e40bd982a009405e822304c600ec10f842d000a04a46e28181187a0b3406b4141968e28d41c18b368253009405e8223034e087c1fb8602817b30540028297004a017c15a8129060e00ec08d826304b206a405e83dd07c212dc0a08dc503020a5406b85251bbe0d9a0a0c03b03520f7c131805f001e169c02c81f30a62011410283530a320502094c2b5052e009402f83070076096409482ac860f15d416281ef060e0d12189ca8d1a362d52183c3bb077a175c26285b3084e238a17dc8e311fe1fcc27488f6859b0cfc1ca8344858b339424442ad8656003c02c82e70a623552144c51906890a1644c88a305a622d213fca29159a0de45694251964a28cc1bc8b2c847729fc5438379143d08e642c887705a6218a0c5cb0516b22dd458e8a3b15de2cf4183818a831f0f84233415f89262d4a05ec0bd1685052e5478b0f14360d2c5ab40bd942e290408e80bb96a62c7c5c082fb1481025e13f835280f709ec11d4079941e00ac51b407380860e4202eca851a362d32012cc15004a30f403d805d179a07e420a803b083206340278d791b8a18d404b80990136116423280730a4a148c29383c904fa077c23c855306ca0c92039c0ad009e01cc14f8a0b00f22bea039cdc5012e112c2d48d73031e13f4121824504fa14d4039832f09dd025e6c38c37047235cc13d4079964a01e4598407b80ba2f3420a803b0832063401282b504ca098c12c8c3d08b2119440a84fd1af237140a585b5058a06ac25b807b186214dc08f8a3f10e2212c43b885910d621d4260809680bb02ec02e80bd053e07e426340fb8552230205ec05d0176009423184590c6a37140228099031e064c12280530051017605d8025015a017c31a8c7f008a026404e8d8500ba319c0e1829f15f62fb450580fb14f501760568d850c6a011404c809d059a319c0e1800700ba16c45f6812281770ad405e815f043210f40028025009e014c05d422d84860b2429585948177118c27e80ba82bf02f4012805f009e014c63f8dc51af20ad40af825b052a149429585310592248c0038061066630c20afc2b502be35742098273050e02ee0c080ba837b29f46228b3682bf001c03084890666050205ec15f08ca057c10c8e0f03f20ad41448285000a09dc01280530912052c23181bd04ce194440a80e3124a08b405e82b704a2346c1568a8f057b0ddc5434251941e29fc0168250855b346c1888a8f0c6229e20f7ca7d1a362cda0dec00505de2ebc2fc8d15079a035a0afc15f18fe00920afc02500be36146328129813a18d203dc3b1079230642194025804a003c0028129007610645e684151032116415e829f16622c945058afb0bbe2c8c2018d3b005e0ccc2e88b2f0ab601ea094c025001e0014094845908ca07e423184c7053e13f41568955062504a6007802502522fb42ac829f054e16c46af800682533124681848b04ea179420983ed097900960128bcd082a1164301402582520ad41778297001e001402f81bd03f2118c22c8465091213f4156831304ba0a540af815902ca04ec01284bd086a139c24f8cdf03be0e840f7812310b6124c2138d1b10ba27f44478a1e83df0f942108b3d0bd607bc1ab836086b714b40ef41bd82520ad402f81bd000e1224030833302820ab42928bd1188505060a0811f108a211c213882c80c3107c68d8b4916962b345a6806115fd06f615a800f000a10f46af81bd08260d6c2334493959a073453f448996a6346c54541298092016462482b505de017c2bd81f908c6119410c8baf1c1e17e468a83c90116047c24987df16ee346c51b8375169d02ce059848912d614e44b640b388220e3c2ff87a91156228c3f18899025205cc0594411904a25ac20889428af7312415a82ef00be2ebc4ce84b907d913a62a084e880f3100c03c42399a0601240df809d04710af627e82bc898f2c9468d8a7a89170cac02f8c49037e30ac135827507ba0f9c1f4825707da122c23344939c0e20d443a842710e510d626383e918ca34cc2f68294882313a44b343ff9c2a0e3e21387c706ae256a1b4cb5f15ae2dc4585806116cd0cae0088c408627001427e8baf04e6090c1238d33041e11fc2124303884215ea0dec00f179a0ad42088d5f048609cc01c82ad00b214c40de42ad98920ffa128ca7f163619a45a7418588060c4c18b40e596922d2c57f8b3716362d5c18384350315017e066800f090a12346378bcd126e03940c280e5091a017c1998c6f179a12141288c17060509460728937055a31bc072848d00be0ccc49b81cb179a117406683ff000e050408f8849105a20fc21082d3107a078612182c680bf)) (q (ReplayFast.packedGroup 6 0x28a02bc0570019089e1138c6d0249087e68d82bc843b09cc12584ad04231924023420182b60f3a0ffc0750b8507f60028d2300e2126a092c1250469051e1d3814683f705f41de81c1827e30b40e041b5877a166a0c6c18d0f322d3c5ab837316a1035e02380d683230dd470840298356269c0c8822f036a079401441eb8f322d220f0ca8f0f322d5a0a3c9570f8625040a38968814f2a243cc8b508147028c05340238a4a008a0e9c4c31a1507163c4862a838718ac236846b121106fe3de87a105a21eea0d6cba5176e0ddc5de41a7844214320cfc87310c61e840a3886a8333251c4b6895d028e1f220c7c86911021f642d1887a831b063c0c68a9f154d063e55d85e7154106361be8371156d062e6e884a6830317642bc40c3962a2e145cd80c3174505fe1fc8d1082cb13ac0f040e581ca11320afc44305860f04467415381f213520a8c9b7188a266209bc3d117f20662008c0111b1104ce09b81330fa104de16d84ec82670b743ec4123988a27f208bcb4d021f3114542410b80ee03d607a884f0fa20a8c43340e597e20c12068c2e105b613fa067c7af0f660aa43c640bb8a56109205cc4a506cd02de1368d2d04e902ce5c38799152502b61cc859110360b44407404190ba010204dc2011645026654287991699022627e8292810713f4147407d96aa2cdc1068a0e80bb105c603405997ba34c2029c2c7059207ac1fd4041808224b416c8952809f0fbc0c74047808e08e44a382d91251011e11c82df05a224d2022cd1b155e0ddc558404190ba219a012c35710d5003e19b8060801b0114006804f001e01040bf829f000a009405c80b713622f7401b84408083003c012800d016e02e40278037000a011415a82eb008101160078005004a003405b80b9009e00dc177804197ba1102014cd930051003e60a800d004a0224006804f004a033401b8047001e001402c8041053e2cc45958b23008a2ccc03e84870052092446a84db149501165918b2500b200dc48d827514f6104c6228423098e2fb410081bf00ce357c12482e6808301640028025006e0914220400f801a013c0238025016e02e40668037056a0bbc002807d010600a40b480cf021e0434122809900ba034463e853100a6372413283fd07be35243248041066a003a020c36902f2011416b804080a72c34029405d856a0bbc012800d017202dc01b804f000a0334023807d0052020c04c8169021a043c14b80ad035601740ca8dc907ba0f7c63281f5198e0cc463f809b15da216c16b85e3024614fc0e9858b0c761cfa04dcb3d16722bf459d8bc5092d0176006804f038a0ad41778025017202dc01b8005019a011c03e8029010602640b4810d00a62c3470781f5088606b41e48cac80a71224189805d090e014a04cc037000a01f40148245016e0bbc05c8169021a033c48d8339066e182413984130846144c0a88413019a0264632846707d20fb202cc26f023609aa023c087004901060208310808b2d2451b841b01c901062e385cd0b96153c2e986230c3a07f402084f5074501065b98b6115b2358c5b4400f86760d4c4b1400d982a00340128041001e0bbc69b4041801a009415a82ef001f310c01b8131026a32ca006c045001a009400781f900820a7c5958a3316622c942018033098e246c1088b3315f60c1424383b48083009401b8059001a01140078c6f03f201240238005051a0a4c2f9824309920dac0be83cb064a026c1308ca3147e010426f84d912660aac1f1409b898e01742448313090e03ea007c00f02160092022c025006e01640238049056a17cc0068157008a0cac08b8c6f02fa0f2c619813304ca16d448d8259034e08441168ca30c9214c43018353085e026c0598a4101762d0c0908b7a816702cc091838f10b504ce012803700b2003408b817d079631bc0fc82b502ae054c02e8489066e0c4c243813304ba090c288885b03dd04ce0128337065600dc02c804700920ad42f98c33008a3554295853107360d4c6ab821a822f0094006800f021705f4668401b872611cc212400d804a00dc02c80450092011c195800f001a006c14f8025006e01640248b2b159228cc5988b27164a00cc20183050b8e153c6b18b29066a0cdc59783cf091a2ccc1bf85370a8a121c20884f912d9006e177828d052605a41218525079e04cc27d400d804a00dc02c8047056a0124002800d003616d448d81a7042214942988503088d006e012803700b2011415a82ef008e01242f9800d1a9631bc0fc80050036318402e8489021614942648287079e0c9419a8313033e121c68d823b0615042e012803700b212240228047056a0bbc0b480490656003c00285950a4207bc08b825d0246216c6b6864907fd006e0468024801b009401b8059008a011c15a82ef02d201242f982970656003c0028cd1001a046409b801b021617741b68c6117a2149429385b50a420d4c12e86490ca20c0c14283e302be0c442e385cd0ba618140b28337161a232447988e911ba0dec47641658c0207f427b83ae82a707e4024833b042a01820a8c06102f2180420f81fb15fe2c0c583815315f103e607c83f10702140206bca7d19fe2cda03cc079006600bc4fb40bd94da1e64573409d974e1e645584017869e0d3466f815b02ca0afa006c05900920034629801704860ab204dc18b16e102661f3887f18c9) (ReplayFast.packedGroup 6 0x1e746668842815b0cdc0b3828503221802030c11f015620fa012c02511a5011e00a804188ba00342fa8471039624dc28b854903b2075c0e4800f016e104c6b582b304ce35f45e881bd191a010416b80ad008e01842f18337066617f408f883e816f00342fa84730a9201545e880b7072502e65088a17097e283a05bc1d903920acc11d821d037902ae0af8006814f06cc66440a18246283a031c063015502763c487d080f7380c408407396e22a140e88b2a801f119400740718866071a007c07b001e02440398005001a027405083250946127c15084a11982072422f841303f2029c19c8215066e2ffc1cb807101d6131a053c073000a003c048800d013a028419284a304d608640f282f103b6163c118822f093a0f345ee40a1836e076a04ec00f012201cc002809d064a128c1358459001a076c0288055038e021404080cb03f6086204ec59300e502460d0800c80f7050c007c45f001d01ce22f801480d708bc03540718b3a05fc68d80c280df070414d404f839e0312026c00500f501162ab85a0805310fc06940238326123a00ac00d002a00142308545077614341108cd9004601140144025837e0b5446a81c305b60092022c819084900a600a800508c215141dd850d0442008c630815908ae0a6426e84e319b205a405b4015801a00540278029082a0a04233843b008a365c1b381a30426361460a8449067a013410b819f00ca032c0d280f9008e06640388b40809b011400a8029082a119c21d833d02fa041405c4045802a00a420a84670876084c0278d85182a0f241de83b106ce0114157826304b2132c23d8073138226cc32481af0369011600a804f07620d9c1de8029082a119c21d81a30426305440c85df02f2011426980d101e901160b2812d01c60842014c015182a001401482af009a0114048805100aa075c66f80a1067a10ec037809d1aae0d6444a409d813a049411b801f06b50246157804f039201540eb81bd01220cdc0088cd31a6230cc0a98060812306f419e8355000e02740a580a709ee063447a4045809a00540278d85000a00a415784cb052e072460a844906660f241e583b106720d9c05d822505e2162421c8d6700a201540c580c904e6036406580e31abe2f7415b8091008a03c406b81bd09aa04cc1e980f70ace1574319818f05ba12cc43340f184b606d2022cc1508a201140a340c985e204a429680d31be208a205dc1c902a210e40eb818b18ce369400f806d01e101360be83bd020a022c002804d017301fc2c7404d80a204fa014c04f04ea02e413a826d019205f41de8bd1011614942918029016e04246168ce119a60134114402981160a2c6b7807f027d00560d0800f04ea09b40648015017606840be83bd17a2023404585270052086200ac1a108b202ec0be83bd011a00520dac8e90f620d5c47840eb81d606d20ccc047033103ae3c7840f07560d5c0e087fd1002207c40e80eb1045070615487ea836b1e3c2078357053620820cfc41506720cdc10b819f129d06be14082c705ad06b61678858833f33646e04197950231145a4418b800e0182016c02d032d05fe5c78c45152d04fe083813e82d3075c2124167866e00441ce415f887a371c646414791e223a446e846b038904a60af853481af2a3c5a382071435034e1198da4818b13341f9402980520c3a05ec4fd053102ee0d08275017300e46fd409d924a05fc139407382ce14cc1a84071828e067a00bc12916dd00560e08218801f0034159800d001e0994038807308c610dc232805100aa00542938593097a3454241832d0b1e09341e7401588c614cc29383391a4e005c133818a801f0034039807103f2076405c800f00e201cc04e81d900aa01442968527000a0cf41e78157002a086205cc1d7171502760fc800d03920764039807100aa014419c8463086e14b402b8465002e08642418dd100d62ff41de83cb1492343432480d703ce0aea039c46300e2001413d84810a5a149c00681d7047201cc00f83cf02ae056c11a82150aa60d940ef4073801a075c11c846300e2015c0ec81c908fe0894296846503f20a5c1de80730962345413381e9050a07bc06b8287013a09fc0d78b48813b02b442d80410f7e14fc0694073879600340eb823900e20ce40ec8533043208cc6f88bdd04e501c600682b300e606d400681d703b207e40078465001a0764039846300e20dac68a827280e3119400681d903ae01cc05c805500a2001422c833d01760864038809c817705841a9806e817307240a8846306720f241d880b9039205442fc81f9043209cc116864901ad01ce00682b3001a015402881d703b201cc05d808d01be0cf410c80710b1d02ee492800503f2038c06580c7013a003e10a800e813b118c19e8219013a337c0fb80bb0029027619e81df01760ba2039c00d04ce015402881d900ae119414b833306720d341de821901b207240fc892501c6032c06380c51a6a0ec41e5816900d6078c06b81c903de078442d8041015a087c29f84b30baa2d3c4a6835f1295011605e809d035a01142008aef153a2e5c50e802d00e5028e0518352850f1e641bc8a86850b287c6228a3684b719440f0821f14fe2c6c5a78561141d08ee296853104b637e211cc0550b1e0794092422d83ce09242c741fd96a61e64545401789020014296847d043207f41a7801703d2))) (q (q (ReplayFast.packedGroup 6 0x1f9c01088bf0762305c453809f02062312010c8b310721f9c06d80cd0f5a05bc05688c508ba31741dd88a700420cec03a8321024e15ac2fd85c50b2e145444e836319ea222a056c8390fce02b460a88a6815b040404f88b2803b231441c88c10016229c64a85c10ae21f9c16f817100ae1eb41ab88af1ada22e445f80e9074e02b400e409f992a0b7c654809e813321f415487d480bf017c501802b144101ce0be83bd0279005e20d84870951002e005800d03b202bc08b400b9656002c51d8b4d16e2026458e801716ea13346c14017801628ec04c8b4d00e62dc40068b4d0066072400b812081332d34039809904c22dd204ccb4d001628ec5b88033070602bc090400b80ae2d340058b7504ce09a4039400b96e20264006816703b22b44595800b028902665a6800d039201cc012858d013101ce039810e828b097c58e4121969a054451d8c7b150a04fc595814516ea0984006816702422b420a2c4cd028905465a68403062e31ec2e68a850c46097c1348b1d16ea126409f8d3d165504865b88b1d0242002c5ba4121852e06ac0ed8017163a09e40e48b4d078a2d6200bc417002e2d341bc8b6d094234541db8366802f03645be81d916562dc40ea8ad1163a005c5b7827901b2068459e812102ca0efc2a3808710a216c40a84165967a06840ea8ad103b22cac58e827902d216c4146816512ee04920b4cb2b02d2249c42a817b10120aa42684169967a06845b784f916e62144645899c802f03645ba801707b1059e02b8818812f12e4283850908c2001404b416585620bfc17e852502b237ba01dc03b1291058e4b58943055220920a8c15105a90446092811109ce083c0f68c9882bf23ac3f882a911b5057606a858e82ab2e0c2668b7e81df06e40774153802234c2038c06719a101260028240806b076c02480708007000c0aa4031806214ec53f4031806a00c451b401980322f320a2c40d1aea194c2e483d70c2104ee0d0821a815302a448381450306327a054c0570f6a05dc4878541015208ac2de813b0ff102a63fc8145052e243c05482a905560a8c483888d120a152c6bd83c718b6056405e414582ba1fe44868153120e015c3da81450b7a05dc09d415d82a6241c48782a90ff1054e48687f900ae1ed4487890b12de36bc446415185e6234c16d81ac8277011c4854129897204a2085c4d302161e3a04bc201012d01160228db080b3011402c413192d225b44a1869110e504a602283ec824b0b5c092401983aa0062092c08700c315a4030411d847a34ba07bc5bd0b7216ac2d7851d036103c625c84bb041d003e007821a81db09cc09f826e8053337c1aa8028818304a42be83da80f70fd45f380c080df01bc03d8820813b04c43df809c808b269c176815d02c60bbc17589b71392059c4d88045096a25ec2e189af01e2057c13c898f135200340a889cf13660ae448881a1119615fc16d82dd109a244c284813c808b011408e89cf04d2269c0b389b1008a04744e7826101da01d44e481cf02ba058c09d8153034203da08ec045136e00bc0b389b11392100c4d3800b009e26bc30a8d1304be173c092831681db01140b389b11392269c0fc811d139e03b4005825f135d0476022807502ce26c44d382ed02ba058c17782eb04c209a44d7813b1366047413c884f059e2132076c07502ce26c44e482ed02ba058c17589cf099a04ec076415380ea05740b18152808b26dc01780751392269c0b389b1039e266402281651ac1059e4db89c9027e07fc4bd89a71332073401a831b02cb16042e78e0c82bf01d41a041538276021c08ec11d131d05461c183d8829703343f2414782e2277a08ec11d136504fe0ec800c821b28d41018a3081a70014069406b821a0952025c04b00d5014e0028052827306046ac413583420abc3b541338022154a098c16d02de05c43c840ab803e02ac5128d5e825b104c0078466825310142438bdf09c904964c783791389048e6ab80670679042622d8607072503e601e809101be004407140ef81de0a3206fc13101be04d400280f100fe094a078c07513b6266407c833511ae12d44db80f1067226cc4e789af135227344de840d057213d420340f9936e03c405780f91332273c4e3837d076503e64e38075096a03c4297852904c614344d888d7134e0bb417789cf135e26a44d98279057213dc48940f184d203c207bc9a705da0bbc17589af136609e4417889081e300341338da3134d03b657689b281d7015c00740e582420c8a06bc54918a900a61a68029069d034e2058c2e81a300e449240c988120392058c17701610316265836701d902be0e4800c815b053c057812a803300642798415018a001413d84b908fe02b200cc03b082a001470b80190a6214b413d80c50972092c25781d9073e158c1374019882a089c18780ab082a089c187810d144a084c00c80050396014a062c4771b81016609c8058810f1f2c4218c15107e211c2fe88408027021c00940c380be06a205dc1d7001902de1eb8184815b15141dd8461034d009e0138aa88157007c1248d5e80c317dc473404d883a061a023c56518c501061728a7f080a2d4a012c00d03b2075c0078041008e26742838509077e30541e7816b02ae056c4ce841304ba28942848505096207242248297000a099c25c8097009a32340de8aed004a02b408f80ab00c2) (ReplayFast.packedGroup 6 0x7640fe4015839e0082002c2af0009001e00380148037104c00d80071339008e02b8022800b0014029406980ae01c2031c05700c5003e02b800e80cb015c04e405f800a038202dc05701f1013600284688097015c025401580ae0052008c0570021012602b80ce8087015c2d24041800a0c3201dc00505e900e60028106806b0014145402d80ae113a011c79701b61e8a010c2790086013200fca8b14ce2a3453f84871275006654d801915290076003848c803714241df8505000a119402b8007012e115c006805500a200740058507004a006c1f48433003e020c2a38065162e2c945988a33165e2c8c05f840301c9007e0288055000a007c011811302ba114a00fc05100aa0014010801f0b1e095c09180d2803f007c09940219b9e022200ec9250196054c234855280370014078400788be00745e6801d126e117c22d80250076006c22f801d005a033401280070bd20724066848500f200e4645810b017100760668485004a003400381c9001600d41998337004200e400e8a37147212fc5204039964e2cc425f8b24803b065c00e84bf16f6093c545401d80822d4c00e8a7e806b0034066845b08ea072400381cb08be1154012854902862f4406b8035050a00e419c81970ab20284024834900b6017c03b815e80bf01a406d879280b7017c4354049969631145414047827e15d2011c4e10611004e0b0815b014a0e6a001c82500ae000c009804900d5000e001805d00b636bc02b87c512860be42e0855f09e2011c43980770045016e4b68dab00b6250a001c00300d730544a1400380d625ac41282e3008e21cc02b807f0b7a17042d5807b00ae1f14023887302de01bc157892101ce01b4001407f808e051c4394047877e25b460a882512d6259c4a182a900ae14f43e281770312011c2de405b92d620941548057104a1f140bb896b00b6277a024c07f10e60124045407f8f8a0a940bb83bf12da14f4115805b8b7a1594631896680930a943e2817700ee01fc29e82df0ae617042dd85b70c5e021c4ac8d6d12d2016c1d384d7062a0122043c2a50ae60b8c04380f281170a94045855d0b7e051c4b5408b8f8a05dc39b80a90162025466f895880ff1f144b6807711e2119403a8df68047250c09880b11ada008a036c06d1b5e250a036c149029e1f1404980a9012a256465f8931199206ac5ff81dd00da21cc168806b01ee37544b5406d80da0efc0bd896d128614f416980f705ed01ee2de85ab0b821f140bb82e3034201bc03d892100fe000c043c0e912cd01fe04980950152029c4ac407b8b7a16ac6d18ce680df03fc080893112d204541cf811d124101b614b8c2702c501ae41282a912d5012602d8853071a3212009c7e51162004c02484cf00da2292024c013112601ac3f288b11bae20dc640889300d622943f288b10966012445e8327116d012603580490f561f940b988b1095603641c4406b8fca22c403588a5002601b62fe88b680d7230c1df8837116231743f288c30026375c26788928093012460a88a4809322c40358893009201b444d8dbf0a4636d2036c01300920efc46184b302960bcc07d817505a6351426088b680d7004c02483bf118612cc0a582f301f605d40e9404980260bcc63f804880d31f1c3ca82a90f79009602b802480cb1e3c207835700dd018604c886480bf1f4c430886f0bfa21b202ec8ff00be24043f988f700ba238c2a68c1717a20e841d888f1010e23f406d835f09660e1202ec8f700ba1fca02fc7f311ee317447f88e300bb17f4478405b992a04bc62f4053848604d468b80ef007a102c2c2827c809303340a588a5106e37744614039800a02f40ac8c8e80370a3c123801a805b17d464584730a4e00fc06680f9000a023c034802d082e0174024829d1b5a12542508111167e2cec51a8b43166e01ec6e98b40805b0334285852d08ee364401f80650596149c07c8485027e0bfc0928a3516862d1c59b81411646133401980b7047d0086061805e8033100c6a6400781d6001c01c8019077e038c06380aa803300b400380eb004a0064010402d800e03ac0128019087a17d40964023812a2562003c02d00da001c0128052800f00b40118025007200340e481d5001e054c6fd80070a8e2672003c007010e038c6fd806b02520182016c023004a00340e4805b03aa003c016807f02a6001a03fc1cb126e17a40e4808709a61edc22e806180c206f202dc00d004a076c13480050046034412f8937039612bc08440239916008a016c09b0d11008e002802301c2016c0128119001a072403f808b03aa01040508007005a32f453f408b83b601b613480148047014400640198046319c00c8de700a7076c0064023801a009401182310032076a011c43d03e20094036852d0a4e14c400682c904be1edc01a4021801a0084291801500a2008c00f8c8b0072038a011c43d0072319c0fa802300a500862488014803b106c0e88d210299004e60a800b0042004c41c801d0fce22cc06d88a7004223042a18c7f18c21eb40ab8357117222bc0748d6d016a22fc14f8101074a367440383c28027008446086d302fa2f441de85270116041405188af06ae004c3d64021991620e4459802107520e944628103117d008645988390fce008407f8101113a22fc1d88c8f182e05644538103118a373414b829f04860a42010c8b31072)) (q (ReplayFast.packedGroup 5 0x3400b808d0102014402081f9012203ac02a801506760cc41418013009a003c0a1806d008a326c059832900dd000e075800b00420054592800d002e02042c7809101d6014402a80030676007418f80051a4604ea001cb25000600760a1806e80070cd41d0809103b62c94046808100ea0c7c0dd8085004a00740328245000a00d4298834d00c60f2c1dd83b100060164062806d04e203f409584b10ada15bc2f7855d070e036c011873700d500960388dac804300f45a9401781d602441114015801a002c00881d903ae02bc012801500ae00842438d1d0c2e184c2c1861d002e0f440188267005e014a00fc0610191005e4b080110336007a008c07b00520044586806703f20034034805100be004400681c9002a005c10481bc802f004453e8029001a005402881c9006e005a014c575002307e4008802b00b60814014850e805700441348006802300e401f8011005604fc59a8a33164a0c642e6862303f22c8c07680070b3e00540168bef09ea046459680d5095a0ee459783ad07160dba01cc02b002204fc00385988023004401581f9082e04fc13080770b32167c01f802d023228cc58b80bf164a037468a8250805701ec00a803b005600fc057800d00a2005e005820303f2005c034803900e5005e0868aff16162c040198016807707e451a8b391686106c59b82c1006610a402384be8057005401d8015008607e4015820d0602106c03c807d0016121c25f84290392046c6fe402b83f228345a1802b083601f4160842b0852011e0e484cd02362d1a021ca35041a27da01dca11041a2ce2008c07b002215d41dd807b007609a4288403b827e01ec1dd801103f208141a1807b008e0eec1df84e31946047c2cc87b701e900461df81f90022010c1dd807b00760cea023c0470a8d01ee003807783f2006a038c525006901861ea84a8803b00740304023803a008a001c01d0005017600e805c80df0074207406d803a216a035c01d0ff5015e0f58a80807b121c00a402f805e0654057800d004a0054050820b004200bc0ca80af004a005400580c1014100be0ca80af001a00940178015007a06f4005802109ea121c09b402f84ce02ec5c08adb14022d5a00ac015151a015c006401582ce005402d8a1916aa00bc09f8b3315b22dfc0578cbb04d20552027c04f151900f606f803d00b607e40168b0c802b003400a8a8d00af0724027cc4516a900565aa8a4316fe013c5c181d903aa2ccc56c8b61002a161c2e78056802b00541308b20809f0c642e885c90b06154400681c9033a2a340ec81d51666013c56c405796aa290c0198b7f0aaa0c12029ca8d14fa13d454740218392) (q (ReplayFast.packedGroup 3 0x40018c450002002c008802100b90026008803d00b9001e000800700220172003c00b151600f4002c0010007006c003400183f203ac04880030f32002c0278001090e2a2a000c00d00a207e407580170102024400187990016013c4b08001000a2ae419a802700122ab2002c1f90f320244002857706220f542e5861d08620062002c37f06e2289c0208ab4800307e4075809100061e64027801f0066287c0fc80030f32024454080eb0122002c0278d1d17ca005c00681f9000603ac04887990016013c00f8001002a076c04680550836347430d831d0c2610bc1a3861d07a213c4002833514ea012c1e58044800b) (ReplayFast.packedGroup 1 0xaf001600040068003000a002400a801100ba07cc0ea8ad716be050c269804904ee0d5c09c4003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17829 : (runProg 6 (evenMask 217) (s17829,get4 s17829 0) p17829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h68 h88 h90 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4983 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1084,(R Z6906 u94 94),Z1084,Z1084⟩,(R u49 Z2543 49),Z3739⟩,⟨⟨(R u102 Z283 102),(R Z5192 u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1364,(R (R (R Z7206 u24 24) u88 88) u99 99),Z1364,Z1364⟩,(R u127 Z2852 127),(R Z4062 u76 76)⟩,⟨⟨(R u15 Z622 15),Z5416,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z7402 u24 24) u88 88) u99 99),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z3202,Z4366⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z6063 u98 98),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z2155,(R (R (R Z7565 u24 24) u88 88) u116 116),Z2155,Z2155⟩,Z3495,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5034 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R Z7043 u98 98),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u113 Z2633 113),Z3816⟩,⟨⟨(R u79 Z340 79),Z5260,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,(R Z7253 u98 98),Z1403,Z1403⟩,(R u113 Z2946 113),Z4130⟩,⟨⟨Z690,(R Z5635 u106 106),Z690,Z690⟩,⟨Z1871,(R (R Z7499 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3247 63),(R Z4486 u106 106)⟩,⟨⟨(R u90 Z901 90),Z6211,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2348,(R Z7747 u98 98),Z2348,Z2348⟩,Z3543,(R Z4761 u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5081 u106 106),Z88,Z88⟩,⟨(R Z1260 u26 26),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2743 113),Z3866⟩,⟨⟨(R u1 Z415 1),(R Z5310 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R Z7296 u94 94),Z1471,Z1471⟩,(R u63 Z3024 63),(R Z4184 u124 124)⟩,⟨⟨(R Z722 u94 94),(R Z5733 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R (R Z7518 u24 24) u88 88) u94 94),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u63 Z3271 63),Z4534⟩,⟨⟨Z965,(R (R (R Z6374 u24 24) u88 88) u104 104),Z965,Z965⟩,(R u102 Z2394 102),Z3618,Z4858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1323 90),Z7159,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u102 Z2796 102),Z3986⟩,⟨⟨(R u90 Z502 90),Z5368,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1520,(R Z7345 u94 94),Z1520,Z1520⟩,(R u127 Z3153 127),(R Z4286 u106 106)⟩,⟨⟨(R u79 Z748 79),(R (R Z5826 u107 107) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2104,(R (R (R Z7537 u24 24) u88 88) u99 99),Z2104,Z2104⟩,Z3418,(R (R Z4652 u106 106) u107 107)⟩,⟨⟨Z1048,(R Z6571 u99 99),Z1048,Z1048⟩,(R u113 Z2527 113),Z3686,(R Z4929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4990 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1094,(R Z6935 u94 94),Z1094,Z1094⟩,(R u49 Z2547 49),Z3763⟩,⟨⟨(R u102 Z289 102),(R Z5202 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1375,(R (R Z7211 u24 24) u88 88),Z1375,Z1375⟩,Z2876,(R Z4080 u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z5481 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7407 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3220,Z4438⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6087,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2212 u44 44),(R Z7646 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3506,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5042 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R (R Z7054 u24 24) u88 88),Z1142,Z1142⟩,(R Z2668 u36 36),Z3831⟩,⟨⟨(R u79 Z346 79),Z5267,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R (R Z7262 u99 99) u116 116),Z1413,Z1413⟩,(R u113 Z2955 113),Z4142⟩,⟨⟨Z694,(R Z5656 u106 106),Z694,Z694⟩,⟨Z1897,(R (R Z7504 u24 24) u88 88),Z1897,Z1897⟩,(R u127 Z3252 127),Z4494⟩,⟨⟨Z913,(R (R Z6294 u24 24) u88 88),Z913,Z913⟩,⟨Z2367,(R Z7755 u98 98),Z2367,Z2367⟩,Z3561,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5087,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z1267 90),Z7112,(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2753,Z3875⟩,⟨⟨(R u65 Z440 65),(R Z5320 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R (R Z7308 u24 24) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z3062 127),Z4202⟩,⟨⟨(R u15 Z728 15),(R Z5738 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1978,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z1978,Z1978⟩,(R u127 (R u112 Z3298 112) 127),(R Z4546 u124 124)⟩,⟨⟨Z970,(R (R (R Z6390 u24 24) u88 88) u116 116),Z970,Z970⟩,(R u112 (R u108 Z2492 108) 112),Z3633,(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5147,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1334 90),(R Z7177 u94 94),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2806,Z4008⟩,⟨⟨(R u15 Z519 15),(R Z5390 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7356 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3164 127),Z4302⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5844 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z7544 u24 24) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3437,(R Z4672 u106 106)⟩,⟨⟨Z1058,Z6615,Z1058,Z1058⟩,(R u113 Z2531 113),Z3697,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5004 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R (R Z6950 u24 24) u88 88) u99 99),Z1108,Z1108⟩,(R u49 Z2551 49),Z3794⟩,⟨⟨Z300,Z5236,Z300,Z300⟩,⟨Z1390,(R Z7220 u104 104),Z1390,Z1390⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z658 79),Z5587,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7440 u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z3228 u94 94),Z4452⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6135 u99 99),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2318,(R (R Z7703 u94 94) u99 99),Z2318,Z2318⟩,Z3522,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5061,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1168,(R (R Z7068 u24 24) u88 88),Z1168,Z1168⟩,(R u49 Z2706 49),Z3848⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z5295 u106 106),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1425,(R Z7277 u104 104),Z1425,Z1425⟩,Z2965,(R Z4162 u106 106)⟩,⟨⟨Z702,(R Z5690 u106 106),Z702,Z702⟩,⟨Z1923,(R (R (R Z7509 u24 24) u88 88) u116 116),Z1923,Z1923⟩,(R u127 Z3257 127),Z4510⟩,⟨⟨Z941,(R (R Z6354 u24 24) u88 88),Z941,Z941⟩,⟨(R u112 (R u102 Z2376 102) 112),Z7804,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3591,(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),(R Z5120 u106 106),(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨Z1274,(R Z7133 u98 98),Z1274,Z1274⟩,(R Z2778 u38 38),Z3881⟩,⟨⟨(R u65 Z449 65),Z5352,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1503,Z1503⟩,(R Z3094 u44 44),Z4236⟩,⟨⟨(R u15 Z734 15),Z5751,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z7527 u24 24) u88 88) u98 98),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3320,(R Z4622 u106 106)⟩,⟨⟨Z985,(R (R Z6399 u24 24) u88 88),Z985,Z985⟩,(R u49 Z2510 49),Z3641,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5172 u106 106) u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1338 90),(R (R Z7188 u24 24) u88 88),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u127 Z2834 127),Z4030⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5400 u106 106),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7371,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3177,Z4312⟩,⟨⟨(R u15 Z761 15),(R (R Z5855 u107 107) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2141,(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),Z2141,Z2141⟩,Z3456,(R Z4690 u107 107)⟩,⟨⟨Z1071,(R Z6691 u116 116),Z1071,Z1071⟩,(R u113 Z2535 113),Z3716,(R Z4944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5010 u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z6957 u24 24) u88 88),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R (R Z2593 u98 98) u116 116),Z3810⟩,⟨⟨(R u79 Z328 79),(R Z5251 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1399,(R Z7244 u94 94),Z1399,Z1399⟩,(R u49 Z2921 49),(R Z4120 u76 76)⟩,⟨⟨Z671,Z5605,Z671,Z671⟩,⟨(R Z1737 u38 38),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z3234 63),Z4470⟩,⟨⟨(R Z886 u26 26),(R (R Z6178 u24 24) u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2343 u111 111),(R (R Z7740 u98 98) u99 99),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3536,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5071 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1179 u88 88),(R (R (R Z7086 u24 24) u88 88) u99 99),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2731 113),Z3861⟩,⟨⟨(R u68 Z390 68),(R (R Z5301 u107 107) u124 124),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1452,(R Z7287 u116 116),Z1452,Z1452⟩,(R u90 Z2998 90),Z4170⟩,⟨⟨Z715,Z5706,Z715,Z715⟩,⟨(R u102 Z1970 102),(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3265 63),(R Z4526 u106 106)⟩,⟨⟨Z951,(R (R (R Z6363 u24 24) u88 88) u98 98),Z951,Z951⟩,⟨(R u102 Z2383 102),(R Z7822 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3614,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z5131 u106 106),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R u90 Z1316 90),Z7146,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u102 Z2789 102),(R Z3974 u76 76)⟩,⟨⟨Z459,Z5362,Z459,Z459⟩,⟨Z1510,(R (R Z7318 u24 24) u88 88),Z1510,Z1510⟩,(R u63 Z3128 63),Z4262⟩,⟨⟨(R u79 Z743 79),(R Z5820 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,Z3378,Z4632⟩,⟨⟨(R u68 Z1010 68),(R Z6539 u98 98),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u49 Z2518 49),Z3649,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5178 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1343,(R (R Z7202 u24 24) u88 88),Z1343,Z1343⟩,(R u127 Z2846 127),(R Z4050 u76 76)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z5406 u107 107) u124 124),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1630 u24 24),(R (R Z7398 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3197,(R Z4342 u106 106)⟩,⟨⟨(R u79 Z786 79),Z6042,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2145,(R (R Z7556 u24 24) u88 88),Z2145,Z2145⟩,Z3467,(R Z4704 u124 124)⟩,⟨⟨Z1076,(R Z6891 u98 98),Z1076,Z1076⟩,(R u113 Z2539 113),Z3724,(R (R Z4959 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4986 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1085,(R Z6907 u98 98),Z1085,Z1085⟩,(R u49 Z2544 49),Z3745⟩,⟨⟨(R u102 Z286 102),Z5195,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1366,(R (R Z7207 u24 24) u88 88),Z1366,Z1366⟩,Z2855,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z634 15),(R Z5417 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R (R Z7403 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z3203,Z4368⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z6067 u99 99),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2156,(R (R Z7566 u24 24) u88 88),Z2156,Z2156⟩,Z3496,Z4728⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5035 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z7047,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u113 Z2635 113),Z3823⟩,⟨⟨(R u79 Z341 79),(R Z5261 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R (R Z7254 u98 98) u116 116),Z1404,Z1404⟩,(R u113 Z2947 113),Z4132⟩,⟨⟨Z691,(R Z5638 u107 107),Z691,Z691⟩,⟨(R Z1892 u38 38),(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3248 127),(R Z4488 u106 106)⟩,⟨⟨(R u90 Z904 90),Z6219,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2354,(R (R Z7748 u98 98) u104 104),Z2354,Z2354⟩,Z3553,Z4765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5082 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1262 90),(R (R Z7093 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2744 113),Z3868⟩,⟨⟨(R u1 Z426 1),Z5311,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z7299,Z1491,Z1491⟩,(R u63 Z3025 63),Z4186⟩,⟨⟨(R Z723 u94 94),(R Z5735 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R u63 Z3273 63),Z4536⟩,⟨⟨Z966,(R (R (R Z6375 u24 24) u88 88) u104 104),Z966,Z966⟩,(R u63 (R u15 Z2417 15) 63),Z3619,(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5141 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1328 90),Z7162,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u102 Z2798 102),Z3998⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5370,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7349 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3154 127),(R Z4288 u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z5827 u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2108,(R (R (R Z7538 u24 24) u88 88) u99 99),Z2108,Z2108⟩,Z3420,(R Z4656 u106 106)⟩,⟨⟨Z1051,(R Z6579 u99 99),Z1051,Z1051⟩,(R u113 Z2528 113),Z3689,(R (R Z4930 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4991 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z6947 u24 24) u88 88),Z1095,Z1095⟩,(R u49 Z2548 49),Z3773⟩,⟨⟨(R u102 Z291 102),(R Z5206 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1376,(R (R (R Z7212 u24 24) u88 88) u116 116),Z1376,Z1376⟩,(R Z2883 u24 24),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u79 Z648 79),(R (R Z5488 u106 106) u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3225 u94 94),(R Z4446 u107 107)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6094,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2295,(R Z7651 u98 98),Z2295,Z2295⟩,Z3512,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5054 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z7058 u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2670 u36 36),Z3832⟩,⟨⟨Z349,(R Z5285 u106 106),Z349,Z349⟩,⟨Z1414,(R Z7265 u104 104),Z1414,Z1414⟩,(R u113 Z2956 113),Z4146⟩,⟨⟨Z695,Z5660,Z695,Z695⟩,⟨(R u102 Z1899 102),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3253 127),Z4496⟩,⟨⟨Z917,(R (R Z6295 u24 24) u88 88),Z917,Z917⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7758 u98 98),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3575,Z4781⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5095 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1268 90),Z7117,(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2768,Z3878⟩,⟨⟨(R u65 Z441 65),Z5340,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1497 u94 94),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R (R Z3068 u107 107) u124 124),Z4206⟩,⟨⟨(R u15 Z730 15),(R Z5742 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2001,(R (R (R Z7523 u24 24) u88 88) u98 98),Z2001,Z2001⟩,(R u127 Z3299 127),(R Z4548 u124 124)⟩,⟨⟨Z972,(R (R (R Z6391 u24 24) u88 88) u116 116),Z972,Z972⟩,(R u112 (R u108 Z2493 108) 112),Z3635,(R Z4905 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5165 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1335 90) u94 94),Z7180,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,(R u63 Z2814 63),(R Z4022 u106 106)⟩,⟨⟨(R u15 Z531 15),(R Z5395 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7360 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3165 127),(R Z4306 u124 124)⟩,⟨⟨Z758,(R (R Z5850 u106 106) u124 124),Z758,Z758⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z7545 u24 24) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3451,(R Z4676 u107 107)⟩,⟨⟨Z1063,Z6623,Z1063,Z1063⟩,(R u113 Z2532 113),Z3703,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5005 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1109,Z1109⟩,(R u113 Z2572 113),Z3795⟩,⟨⟨(R u15 Z308 15),Z5244,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R Z7227 u94 94),Z1392,Z1392⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z4110 u76 76)⟩,⟨⟨(R u79 Z659 79),Z5597,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7442 u94 94),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z3229 u94 94),Z4458⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6139,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2319,(R Z7710 u94 94),Z2319,Z2319⟩,Z3527,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1171,(R (R Z7083 u24 24) u88 88),Z1171,Z1171⟩,(R u49 Z2707 49),Z3854⟩,⟨⟨(R Z377 u24 24),(R (R Z5296 u106 106) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1431 90),Z7279,(R u90 Z1431 90),(R u90 Z1431 90)⟩,Z2977,(R Z4164 u106 106)⟩,⟨⟨Z706,(R (R Z5691 u106 106) u124 124),Z706,Z706⟩,⟨(R u102 Z1958 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u127 Z3261 127),Z4512⟩,⟨⟨Z948,(R (R (R Z6358 u24 24) u88 88) u94 94),Z948,Z948⟩,⟨(R u112 Z2377 112),Z7807,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3594,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R Z5125 u124 124),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1277,(R Z7136 u98 98),Z1277,Z1277⟩,(R Z2779 u38 38),Z3882⟩,⟨⟨(R u65 Z450 65),(R Z5356 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R (R Z7314 u24 24) u88 88),Z1504,Z1504⟩,(R Z3096 u44 44),(R Z4246 u124 124)⟩,⟨⟨(R u15 Z737 15),(R Z5752 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R (R (R Z2028 u99 99) u104 104) u111 111),(R (R (R Z2028 u99 99) u104 104) u111 111)⟩,Z3324,(R Z4624 u106 106)⟩,⟨⟨(R (R Z991 u4 4) u24 24),Z6487,(R (R Z991 u4 4) u24 24),(R (R Z991 u4 4) u24 24)⟩,(R u49 Z2511 49),Z3642,(R Z4913 u76 76)⟩⟩,⟨⟨⟨Z244,(R Z5175 u106 106),Z244,Z244⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z7191 u94 94),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,(R u127 Z2837 127),(R Z4044 u124 124)⟩,⟨⟨(R Z586 u4 4),(R (R Z5401 u106 106) u124 124),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1606,Z7375,Z1606,Z1606⟩,Z3194,Z4322⟩,⟨⟨(R u15 Z763 15),(R Z5856 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2142,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2142,Z2142⟩,Z3458,(R Z4692 u107 107)⟩,⟨⟨Z1072,Z6695,Z1072,Z1072⟩,(R u113 Z2536 113),Z3718,(R Z4949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5011 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z6958 u24 24) u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u49 Z2597 49),Z3811⟩,⟨⟨(R u79 Z331 79),Z5255,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1400,(R (R Z7245 u94 94) u116 116),Z1400,Z1400⟩,(R u49 Z2932 49),Z4122⟩,⟨⟨Z676,(R Z5606 u124 124),Z676,Z676⟩,⟨(R Z1786 u36 36),(R (R (R Z7491 u24 24) u88 88) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3235 63),Z4472⟩,⟨⟨Z887,(R (R Z6179 u24 24) u88 88),Z887,Z887⟩,⟨(R Z2344 u111 111),(R (R Z7741 u98 98) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3538,Z4751⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5072,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1180 u88 88),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2732 113),Z3862⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5302 u107 107),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1464,Z7289,Z1464,Z1464⟩,(R u90 Z3009 90),Z4172⟩,⟨⟨(R Z718 u94 94),(R Z5707 u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R (R Z7514 u24 24) u88 88) u94 94),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,(R u63 Z3266 63),(R Z4528 u106 106)⟩,⟨⟨Z952,(R (R (R Z6367 u24 24) u88 88) u99 99),Z952,Z952⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z7829 u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3615,(R Z4842 u106 106)⟩⟩,⟨⟨⟨Z194,Z5135,Z194,Z194⟩,⟨(R u90 Z1317 90),Z7151,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u102 Z2791 102),Z3978⟩,⟨⟨Z472,Z5365,Z472,Z472⟩,⟨Z1514,(R (R Z7319 u24 24) u88 88),Z1514,Z1514⟩,(R u63 Z3140 63),Z4266⟩,⟨⟨(R u79 Z744 79),(R (R Z5821 u106 106) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7533 u24 24) u88 88) u99 99),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3380,(R Z4644 u124 124)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),(R (R Z6558 u98 98) u116 116),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,(R u49 Z2524 49),Z3661,(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5182 u107 107),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1355,(R (R Z7203 u24 24) u88 88),Z1355,Z1355⟩,(R u127 Z2847 127),(R Z4052 u76 76)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z5407 u107 107),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1631 u24 24),(R (R Z7399 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3199,(R Z4344 u106 106)⟩,⟨⟨(R u79 Z787 79),(R (R Z6046 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2146,(R (R (R Z7561 u24 24) u88 88) u116 116),Z2146,Z2146⟩,Z3488,Z4706⟩,⟨⟨Z1081,Z6902,Z1081,Z1081⟩,(R u113 Z2540 113),Z3733,(R Z4963 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4988 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,(R (R Z6918 u24 24) u88 88),Z1086,Z1086⟩,(R u49 Z2545 49),Z3746⟩,⟨⟨Z287,Z5197,Z287,Z287⟩,⟨Z1369,(R (R (R Z7208 u24 24) u88 88) u104 104),Z1369,Z1369⟩,Z2859,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z645 79),(R Z5436 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3208,Z4422⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6071,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2159 u44 44),(R (R Z7590 u98 98) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3498,(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5039 u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z7049,Z1129,Z1129⟩,(R (R Z2645 u99 99) u116 116),Z3829⟩,⟨⟨(R u79 Z343 79),Z5265,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,(R Z7255 u98 98),Z1411,Z1411⟩,(R u113 Z2952 113),Z4138⟩,⟨⟨Z692,(R Z5650 u124 124),Z692,Z692⟩,⟨(R Z1893 u38 38),(R (R (R Z7502 u24 24) u88 88) u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3249 127),(R Z4490 u107 107)⟩,⟨⟨(R u90 Z905 90),(R Z6222 u116 116),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2355,(R (R (R Z7751 u98 98) u104 104) u116 116),Z2355,Z2355⟩,Z3557,Z4767⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5085,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u90 Z1264 90),(R (R Z7094 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2745 113),Z3873⟩,⟨⟨(R u65 Z434 65),(R Z5312 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1494 u94 94),Z7305,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u63 Z3037 63),Z4188⟩,⟨⟨(R u15 Z726 15),(R (R Z5736 u106 106) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R u127 (R u112 Z3293 112) 127),Z4542⟩,⟨⟨Z967,(R (R Z6378 u24 24) u88 88),Z967,Z967⟩,(R u63 (R u15 Z2420 15) 63),Z3620,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5145,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1329 90),Z7169,(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u102 Z2799 102),Z4002⟩,⟨⟨Z512,(R Z5371 u124 124),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7351 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3162 127),(R Z4290 u107 107)⟩,⟨⟨(R u79 Z751 79),(R (R Z5838 u106 106) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2128,(R (R Z7542 u24 24) u88 88),Z2128,Z2128⟩,Z3434,(R Z4664 u106 106)⟩,⟨⟨Z1052,(R Z6587 u99 99),Z1052,Z1052⟩,(R u113 Z2529 113),Z3690,(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4995 u76 76) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1096,Z1096⟩,(R u49 Z2549 49),Z3774⟩,⟨⟨(R u102 Z293 102),(R Z5215 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1388,(R (R Z7213 u24 24) u88 88),Z1388,Z1388⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u79 Z656 79),(R Z5491 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7409 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3226 u94 94),(R Z4448 u107 107)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6095,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2300,Z7677,Z2300,Z2300⟩,Z3517,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5057,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),Z7062,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2671 u36 36),Z3842⟩,⟨⟨Z353,(R Z5286 u107 107),Z353,Z353⟩,⟨(R u90 Z1421 90),(R Z7269 u116 116),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u113 Z2958 113),Z4148⟩,⟨⟨Z696,(R Z5661 u124 124),Z696,Z696⟩,⟨(R u102 Z1901 102),(R (R Z7506 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3254 127),Z4502⟩,⟨⟨Z922,Z6335,Z922,Z922⟩,⟨(R Z2373 u38 38),(R Z7765 u98 98),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3577,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5115,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1271 90),(R (R Z7130 u98 98) u104 104),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R Z2776 u38 38),Z3879⟩,⟨⟨(R u65 Z446 65),Z5341,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,(R (R (R Z7310 u24 24) u88 88) u98 98),Z1499,Z1499⟩,Z3086,Z4210⟩,⟨⟨(R u15 Z731 15),Z5746,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,(R u127 (R u112 Z3300 112) 127),Z4550⟩,⟨⟨Z974,(R (R Z6394 u24 24) u88 88),Z974,Z974⟩,(R u112 (R u108 Z2499 108) 112),Z3637,(R Z4908 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5166 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z7181 u104 104),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,(R u63 Z2815 63),(R Z4024 u106 106)⟩,⟨⟨(R u79 Z550 79),(R (R Z5397 u106 106) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7361 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3166 127),(R Z4308 u124 124)⟩,⟨⟨(R u15 Z759 15),(R Z5851 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2134 u106 106),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3454,(R Z4682 u107 107)⟩,⟨⟨Z1069,Z6659,Z1069,Z1069⟩,(R u113 Z2533 113),Z3708,(R Z4940 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5007 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R (R Z6955 u24 24) u88 88),Z1112,Z1112⟩,(R u113 Z2574 113),Z3799⟩,⟨⟨(R u15 Z309 15),(R Z5245 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R (R Z7238 u94 94) u98 98),Z1393,Z1393⟩,Z2912,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z660 79),Z5600,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7446 u98 98) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z3232 63),(R Z4462 u124 124)⟩,⟨⟨Z864,Z6155,Z864,Z864⟩,⟨Z2326,(R (R Z7716 u94 94) u104 104),Z2326,Z2326⟩,Z3528,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5066 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2719 49),Z3858⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z5297 u106 106),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z7280 u116 116),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R Z2989 u26 26),(R Z4166 u107 107)⟩,⟨⟨Z708,(R Z5692 u106 106),Z708,Z708⟩,⟨(R u102 Z1959 102),(R (R Z7511 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u127 (R Z3263 u111 111) 127),Z4522⟩,⟨⟨Z949,(R (R (R Z6359 u24 24) u88 88) u94 94),Z949,Z949⟩,⟨(R u112 Z2378 112),Z7814,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3595,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z5126,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1280,(R Z7139 u99 99),Z1280,Z1280⟩,(R u102 Z2782 102),Z3885⟩,⟨⟨(R u65 Z452 65),Z5360,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1508,(R (R Z7316 u24 24) u88 88),Z1508,Z1508⟩,Z3124,Z4250⟩,⟨⟨(R u15 Z741 15),(R (R Z5817 u106 106) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z2029 u99 99) u111 111),(R (R (R Z7529 u24 24) u88 88) u98 98),(R (R Z2029 u99 99) u111 111),(R (R Z2029 u99 99) u111 111)⟩,Z3328,(R Z4626 u107 107)⟩,⟨⟨(R u68 Z999 68),(R (R Z6507 u94 94) u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u49 Z2514 49),Z3644,(R Z4918 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5176 u106 106) u124 124),Z247,Z247⟩,⟨(R (R u90 Z1340 90) u94 94),Z7194,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,(R u127 Z2840 127),Z4046⟩,⟨⟨(R Z588 u44 44),(R Z5402 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1628 u24 24),Z7387,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3195,Z4326⟩,⟨⟨(R u15 Z764 15),Z6031,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2143,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2143,Z2143⟩,Z3460,Z4698⟩,⟨⟨Z1074,Z6884,Z1074,Z1074⟩,(R u113 Z2537 113),Z3719,(R (R Z4950 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5029 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u88 88),(R (R Z6994 u98 98) u104 104),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u49 Z2598 49),Z3813⟩,⟨⟨(R u79 Z334 79),(R Z5256 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R (R Z7250 u98 98) u104 104),Z1401,Z1401⟩,(R u113 Z2940 113),Z4124⟩,⟨⟨Z688,Z5607,Z688,Z688⟩,⟨(R Z1788 u36 36),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3237 63),Z4482⟩,⟨⟨(R Z888 u26 26),(R Z6194 u98 98),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2345 u111 111),(R Z7742 u98 98),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3540,Z4752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5076,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R (R Z7089 u24 24) u88 88),Z1235,Z1235⟩,(R u113 Z2733 113),Z3863⟩,⟨⟨Z406,Z5304,Z406,Z406⟩,⟨Z1465,(R Z7290 u116 116),Z1465,Z1465⟩,(R (R Z3012 u106 106) u124 124),Z4178⟩,⟨⟨(R Z720 u94 94),(R Z5726 u107 107),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,(R u63 Z3268 63),(R Z4530 u107 107)⟩,⟨⟨Z960,(R (R Z6370 u24 24) u88 88),Z960,Z960⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z7831 u104 104) u116 116),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3616,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5136 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1318 90),(R Z7152 u104 104),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u102 Z2793 102),Z3980⟩,⟨⟨(R Z484 u26 26),(R Z5366 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1515,Z7324,Z1515,Z1515⟩,(R u127 Z3151 127),Z4270⟩,⟨⟨(R u79 Z745 79),(R Z5822 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z7535 u24 24) u88 88) u99 99),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,Z3395,Z4646⟩,⟨⟨Z1023,(R Z6563 u98 98),Z1023,Z1023⟩,(R u113 Z2525 113),Z3663,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z5190 u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1356,(R (R (R Z7204 u24 24) u88 88) u94 94),Z1356,Z1356⟩,(R u127 Z2849 127),(R Z4058 u76 76)⟩,⟨⟨Z618,Z5409,Z618,Z618⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z3200,Z4350⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z6047 u24 24) u88 88),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2153,(R (R Z7563 u24 24) u88 88),Z2153,Z2153⟩,Z3489,Z4708⟩,⟨⟨Z1082,(R (R Z6903 u24 24) u88 88),Z1082,Z1082⟩,Z2541,Z3735,(R Z4979 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4989 u76 76) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1093,(R (R Z6932 u24 24) u88 88),Z1093,Z1093⟩,(R u49 Z2546 49),Z3756⟩,⟨⟨(R u102 Z288 102),(R Z5201 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1371,(R (R Z7209 u24 24) u88 88),Z1371,Z1371⟩,Z2871,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z646 79),(R Z5457 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7405 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3214,Z4426⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6079,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2162 u44 44),(R (R Z7633 u94 94) u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3505,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5041 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R Z7050 u116 116),Z1141,Z1141⟩,Z2665,Z3830⟩,⟨⟨(R u79 Z344 79),(R Z5266 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,(R Z7256 u98 98),Z1412,Z1412⟩,(R u113 Z2953 113),Z4140⟩,⟨⟨Z693,(R Z5652 u124 124),Z693,Z693⟩,⟨(R Z1894 u38 38),(R (R (R Z7503 u24 24) u88 88) u99 99),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3250 127),(R Z4492 u107 107)⟩,⟨⟨(R u90 Z908 90),(R (R Z6238 u24 24) u88 88),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2358,(R (R Z7753 u98 98) u104 104),Z2358,Z2358⟩,Z3559,Z4773⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5086 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z1265 90),(R Z7108 u98 98),(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2750,Z3874⟩,⟨⟨(R u65 Z437 65),Z5316,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1495 u94 94),(R (R Z7307 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z3057 127),Z4190⟩,⟨⟨(R u15 Z727 15),(R Z5737 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1977,(R (R (R Z7521 u24 24) u88 88) u94 94),Z1977,Z1977⟩,(R u127 Z3294 127),Z4544⟩,⟨⟨Z969,(R (R Z6386 u24 24) u88 88),Z969,Z969⟩,(R u63 (R u15 Z2421 15) 63),Z3632,(R (R Z4887 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5146 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1330 90),(R (R Z7174 u24 24) u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,Z2801,Z4006⟩,⟨⟨(R u15 Z518 15),Z5372,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7355 u98 98) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3163 127),Z4294⟩,⟨⟨(R u79 Z754 79),(R (R Z5840 u106 106) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R (R Z7543 u24 24) u88 88) u116 116),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3436,(R (R Z4668 u106 106) u124 124)⟩,⟨⟨Z1057,Z6607,Z1057,Z1057⟩,(R u113 Z2530 113),Z3691,(R (R Z4935 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5001 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z6949 u24 24) u88 88) u98 98),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u49 Z2550 49),Z3793⟩,⟨⟨Z294,Z5235,Z294,Z294⟩,⟨Z1389,(R (R Z7214 u24 24) u88 88),Z1389,Z1389⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u79 Z657 79),(R (R Z5492 u106 106) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7410 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3227 u94 94),Z4450⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6114 u24 24) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2314,(R (R (R Z7690 u94 94) u98 98) u104 104),Z2314,Z2314⟩,Z3521,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5060,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z7067,Z1167,Z1167⟩,Z2700,Z3847⟩,⟨⟨Z357,(R Z5290 u124 124),Z357,Z357⟩,⟨(R u90 Z1422 90),(R Z7272 u104 104),(R u90 Z1422 90),(R u90 Z1422 90)⟩,Z2961,Z4158⟩,⟨⟨Z697,Z5662,Z697,Z697⟩,⟨(R u102 Z1906 102),(R (R Z7508 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3256 127),(R Z4506 u124 124)⟩,⟨⟨Z940,(R (R Z6350 u24 24) u88 88),Z940,Z940⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z7766 u98 98) u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3589,Z4788⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z5116,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1273,(R Z7131 u98 98),Z1273,Z1273⟩,(R Z2777 u38 38),Z3880⟩,⟨⟨(R u65 Z447 65),(R Z5350 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,(R (R Z7312 u24 24) u88 88),Z1502,Z1502⟩,Z3093,Z4234⟩,⟨⟨(R u15 Z732 15),(R Z5750 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z7525 u24 24) u88 88) u98 98),(R (R (R Z2025 u99 99) u104 104) u111 111),(R (R (R Z2025 u99 99) u104 104) u111 111)⟩,Z3318,Z4552⟩,⟨⟨Z979,(R (R Z6398 u24 24) u88 88),Z979,Z979⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3639,(R Z4909 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5170 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z7186,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u63 Z2826 63),(R Z4026 u107 107)⟩,⟨⟨(R u79 Z555 79),(R Z5398 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7363 u99 99) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3175,Z4310⟩,⟨⟨(R u15 Z760 15),(R Z5854 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2135 u107 107),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3455,(R (R Z4688 u107 107) u124 124)⟩,⟨⟨Z1070,Z6667,Z1070,Z1070⟩,(R u113 Z2534 113),Z3710,(R Z4941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5009 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R (R (R Z6956 u24 24) u88 88) u116 116),Z1121,Z1121⟩,(R u113 Z2576 113),Z3800⟩,⟨⟨(R u15 Z320 15),Z5247,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R Z7241 u94 94) u104 104),Z1394,Z1394⟩,(R u49 Z2920 49),(R Z4118 u76 76)⟩,⟨⟨Z669,Z5603,Z669,Z669⟩,⟨(R Z1736 u36 36),(R (R Z7489 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z3233 63),Z4466⟩,⟨⟨(R Z885 u26 26),Z6163,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2342 u111 111),(R (R (R Z7734 u98 98) u99 99) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3531,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5070,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1177 u88 88),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2727 113),Z3860⟩,⟨⟨(R u68 Z380 68),(R Z5300 u107 107),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1447,Z7282,Z1447,Z1447⟩,(R Z2990 u26 26),(R Z4168 u107 107)⟩,⟨⟨Z712,(R Z5693 u107 107),Z712,Z712⟩,⟨(R u102 Z1960 102),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3264,Z4524⟩,⟨⟨Z950,(R (R (R Z6362 u24 24) u88 88) u98 98),Z950,Z950⟩,⟨(R u102 Z2382 102),(R (R Z7820 u104 104) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3613,Z4827⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z5127,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1287,(R Z7144 u99 99),Z1287,Z1287⟩,(R u102 Z2787 102),Z3886⟩,⟨⟨Z455,(R Z5361 u124 124),Z455,Z455⟩,⟨Z1509,(R (R (R Z7317 u24 24) u88 88) u116 116),Z1509,Z1509⟩,(R u63 Z3127 63),Z4254⟩,⟨⟨(R u79 Z742 79),(R Z5818 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,(R (R (R Z7530 u24 24) u88 88) u98 98),Z2040,Z2040⟩,Z3375,Z4630⟩,⟨⟨(R u68 Z1004 68),(R (R Z6535 u98 98) u99 99),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u49 Z2515 49),Z3645,(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨Z261,(R Z5177 u106 106),Z261,Z261⟩,⟨Z1341,(R Z7195 u104 104),Z1341,Z1341⟩,(R u127 Z2841 127),Z4048⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z5405 u107 107),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1629,Z7393,Z1629,Z1629⟩,Z3196,Z4328⟩,⟨⟨(R u15 Z766 15),Z6035,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2144,(R (R Z7553 u24 24) u88 88),Z2144,Z2144⟩,Z3465,(R Z4702 u124 124)⟩,⟨⟨Z1075,(R (R Z6887 u24 24) u88 88),Z1075,Z1075⟩,(R u113 Z2538 113),Z3722,(R Z4951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5030 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z7039 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2610 49),Z3814⟩,⟨⟨(R u79 Z335 79),Z5257,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,(R Z7251 u98 98),Z1402,Z1402⟩,(R u113 Z2943 113),Z4126⟩,⟨⟨Z689,(R Z5630 u124 124),Z689,Z689⟩,⟨(R Z1789 u36 36),(R (R (R Z7498 u24 24) u88 88) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3242 63),Z4484⟩,⟨⟨(R Z889 u26 26),Z6203,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2347 u111 111),(R Z7744 u98 98),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3542,Z4757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5077,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1259 u26 26),(R (R Z7091 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2739 113),Z3864⟩,⟨⟨(R u1 Z414 1),(R Z5305 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R (R Z7293 u24 24) u88 88),Z1470,Z1470⟩,Z3018,(R Z4182 u124 124)⟩,⟨⟨(R Z721 u94 94),(R Z5730 u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R (R Z7516 u24 24) u88 88) u94 94),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,(R u63 Z3269 63),(R Z4532 u107 107)⟩,⟨⟨Z964,(R (R Z6371 u24 24) u88 88),Z964,Z964⟩,⟨(R u112 Z2390 112),Z7839,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3617,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5137,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1322 90),(R Z7157 u104 104),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u102 Z2795 102),Z3982⟩,⟨⟨(R u90 Z491 90),(R Z5367 u107 107),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1516,(R (R Z7343 u94 94) u98 98),Z1516,Z1516⟩,(R u127 Z3152 127),Z4272⟩,⟨⟨(R u79 Z747 79),(R Z5823 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2084,(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),Z2084,Z2084⟩,Z3397,Z4648⟩,⟨⟨Z1025,(R Z6566 u98 98),Z1025,Z1025⟩,(R u113 Z2526 113),Z3665,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z5191,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1357,(R (R (R Z7205 u24 24) u88 88) u98 98),Z1357,Z1357⟩,(R u127 Z2850 127),(R Z4060 u76 76)⟩,⟨⟨(R u15 Z621 15),(R Z5415 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z7401 u24 24) u88 88) u98 98),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z3201,Z4358⟩,⟨⟨(R u79 Z792 79),(R Z6062 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2154,(R (R (R Z7564 u24 24) u88 88) u116 116),Z2154,Z2154⟩,Z3491,(R Z4722 u124 124)⟩,⟨⟨Z1083,Z6905,Z1083,Z1083⟩,(R u49 Z2542 49),Z3737,(R Z4980 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17829 ok17829)
